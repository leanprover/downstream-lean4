/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

import assert from "node:assert/strict";
import { interfaceEffectRuntimeTag } from "../../web/src/runtime/interface-effects.js";
import { IR_PACKAGE_SECTION as SECTION, readIrPackageInfo } from "../../scripts/packages/irpkg-format.mjs";

const encoder = new TextEncoder();
const decoder = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true });

export function uleb(value) {
  assert.ok(Number.isInteger(value) && value >= 0 && value <= 0xffffffff);
  const bytes = [];
  while (value >= 128) {
    bytes.push((value & 127) | 128);
    value >>>= 7;
  }
  bytes.push(value);
  return bytes;
}

export function readUleb(bytes, offset = 0) {
  let value = 0;
  for (let shift = 0; shift < 32; shift += 7) {
    assert.ok(offset < bytes.length, "truncated fixture varint");
    const byte = bytes[offset++];
    value += (byte & 127) * 2 ** shift;
    if ((byte & 128) === 0 && value <= 0xffffffff) return { value, offset };
  }
  throw new Error("overflowing fixture varint");
}

export function sectionBytes(input, kind) {
  const section = readIrPackageInfo(input).package.sections.find(s => s.kind === kind);
  assert.ok(section);
  return input.subarray(section.offset, section.offset + section.byteLength);
}

// Append a replacement section so other payload offsets stay stable.
export function replaceSection(input, kind, contents) {
  const sections = readIrPackageInfo(input).package.sections;
  const index = sections.findIndex(s => s.kind === kind);
  assert.notEqual(index, -1);
  const bytes = new Uint8Array(input.length + contents.length);
  bytes.set(input);
  bytes.set(contents, input.length);
  const view = new DataView(bytes.buffer);
  const declarationCount = 8 + view.getUint32(0, true);
  const entry = declarationCount + 8 + 12 * index;
  view.setUint32(entry + 4, input.length, true);
  view.setUint32(entry + 8, contents.length, true);
  if (kind === SECTION.DECLARATIONS && contents.length === 0) {
    view.setUint32(declarationCount, 0, true);
  }
  return bytes;
}

/**
 * Encode test metadata records using a member's tables, adding any new string
 * components while preserving every existing index. These fixtures spell
 * additions with ordinary dotted string-component names.
 */
export function editPackageTables(input) {
  const strings = sectionBytes(input, SECTION.STRINGS);
  const names = sectionBytes(input, SECTION.NAMES);
  const stringsHeader = readUleb(strings);
  const namesHeader = readUleb(names);
  const stringIds = new Map(), nameIds = new Map();
  const addedStrings = [], addedNames = [];
  let pos = stringsHeader.offset;
  for (let i = 0; i < stringsHeader.value; i++) {
    const length = readUleb(strings, pos);
    pos = length.offset + length.value;
    stringIds.set(decoder.decode(strings.subarray(length.offset, pos)), i);
  }
  assert.equal(pos, strings.length);
  pos = namesHeader.offset;
  for (let i = 1; i <= namesHeader.value; i++) {
    const tag = names[pos++];
    const parent = readUleb(names, pos);
    pos = parent.offset;
    if (tag === 1) {
      const component = readUleb(names, pos);
      pos = component.offset;
      nameIds.set(`${parent.value}:${component.value}`, i);
    } else {
      assert.equal(tag, 2);
      if (names[pos] === 0) {
        pos = readUleb(names, pos + 1).offset;
      } else {
        // Skip a bounded u64 literal without rounding it to a JS Number.
        const start = pos;
        while (pos < names.length && names[pos++] & 128) {
          assert.ok(pos - start < 10);
        }
      }
    }
  }
  assert.equal(pos, names.length);

  function internString(value) {
    let index = stringIds.get(value);
    if (index === undefined) {
      index = stringsHeader.value + addedStrings.length;
      const bytes = encoder.encode(value);
      addedStrings.push([...uleb(bytes.length), ...bytes]);
      stringIds.set(value, index);
    }
    return index;
  }

  return {
    string: value => uleb(internString(value)),
    name(value) {
      let parent = 0;
      for (const part of value.split(".")) {
        const component = internString(part);
        const key = `${parent}:${component}`;
        let index = nameIds.get(key);
        if (index === undefined) {
          index = namesHeader.value + addedNames.length + 1;
          addedNames.push([1, ...uleb(parent), ...uleb(component)]);
          nameIds.set(key, index);
        }
        parent = index;
      }
      return uleb(parent);
    },
    finish(bytes = input) {
      for (const [kind, original, header, added] of [
        [SECTION.STRINGS, strings, stringsHeader, addedStrings],
        [SECTION.NAMES, names, namesHeader, addedNames],
      ]) {
        if (added.length === 0) continue;
        bytes = replaceSection(bytes, kind, Uint8Array.from([
          ...uleb(header.value + added.length),
          ...original.subarray(header.offset),
          ...added.flat(),
        ]));
      }
      return bytes;
    },
  };
}

export function replaceHostRecords(bytes, entries) {
  const table = editPackageTables(bytes);
  const contents = Uint8Array.from([...uleb(entries.length), ...entries.flatMap(entry => [
    ...table.name(entry.name), ...table.string(entry.target),
    ...uleb(entry.arity), ...uleb(entry.erasedPrefixArgs), interfaceEffectRuntimeTag(entry.effect),
  ])]);
  return table.finish(replaceSection(bytes, SECTION.HOST_IMPORTS, contents));
}

export function appendInitializerRecords(bytes, entries) {
  const table = editPackageTables(bytes);
  const old = sectionBytes(bytes, SECTION.INIT_GLOBALS);
  const count = readUleb(old);
  const contents = Uint8Array.from([
    ...uleb(count.value + entries.length), ...old.subarray(count.offset),
    ...entries.flatMap(([global, init]) => [...table.name(global), ...table.name(init)]),
  ]);
  return table.finish(replaceSection(bytes, SECTION.INIT_GLOBALS, contents));
}

// Return the payload framing for surgical fixture mutations, leaving IR opaque.
export function declarationRecords(input) {
  const decls = sectionBytes(input, SECTION.DECLARATIONS);
  const entries = [];
  let pos = 0;
  while (pos < decls.length) {
    const name = readUleb(decls, pos);
    pos = name.offset;
    const boxed = decls[pos++] === 1 ? readUleb(decls, pos) : null;
    if (boxed !== null) pos = boxed.offset;
    const tag = decls[pos++];
    const length = readUleb(decls, pos);
    entries.push({name: name.value, boxed, tag, lengthOffset: pos, payloadOffset: length.offset,
      payloadLength: length.value});
    pos = length.offset + length.value;
  }
  assert.equal(pos, decls.length);
  return entries;
}
