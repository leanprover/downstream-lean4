/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import { interfaceEffectRuntimeTag } from "./interface-effects.js";
import { BinaryWriter } from "./vir-codec.js";
import { objectTypeNeedsBoxedBoundary } from "./object-boundary.js";

/**
 * Project a validated manifest onto the fields independently stored in the
 * provider's binary call tables. This is a transient validation message, not
 * another package format. Keep its order aligned with validate_package_contract.
 */
export function encodePackageContract(manifest) {
  const writer = new BinaryWriter();
  const calls = [...manifest.exports, ...(manifest.codecOperations ?? [])];
  writer.u32(calls.length);
  for (const entry of calls) {
    writer.string(entry.nameKey);
    writer.u32(entry.args.length);
    writer.u8(interfaceEffectRuntimeTag(entry.effect));
    writer.u8(
      entry.args.some((arg) => objectTypeNeedsBoxedBoundary(arg.type)) ||
        objectTypeNeedsBoxedBoundary(entry.result)
        ? 1
        : 0,
    );
  }
  const imports = manifest.hostImports ?? [];
  writer.u32(imports.length);
  for (const entry of imports) {
    writer.string(entry.nameKey);
    writer.string(entry.target);
    writer.u32(entry.arity);
    writer.u32(entry.erasedPrefixArgs);
    writer.u8(interfaceEffectRuntimeTag(entry.effect));
  }
  return writer.take();
}
