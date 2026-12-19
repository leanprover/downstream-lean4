/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

import { realpathSync } from "node:fs";
import { readFile } from "node:fs/promises";
import { pathToFileURL } from "node:url";
import { writeTextIfChanged } from "../file-utils.mjs";

const legacyLookups = [
  ["lean_ir_find_env_decl", 2],
  ["lean_ir_find_env_decl_boxed", 2],
  ["lean_get_regular_init_fn_name_for", 2],
  ["lean_decl_get_sorry_dep", 2],
  ["lean_get_export_name_for", 2],
  ["lean_get_imported_decl_module", 2],
  ["lean_get_symbol_stem", 2],
];

const moduleLookups = [
  ["lean_ir_find_env_decl", 2],
  ["lean_ir_find_env_decl_in", 3],
  ["lean_ir_find_env_decl_boxed_at", 3],
  ["lean_ir_get_symbol_stem_at", 3],
  ["lean_ir_get_regular_init_fn_name_at", 3],
  ["lean_ir_get_init_fn_name_at", 3],
  ["lean_ir_get_export_name_at", 3],
  ["lean_ir_get_module_name_at", 2],
  ["lean_decl_get_sorry_dep", 2],
];

const moduleOnly = new Set(moduleLookups.map(([name]) => name)
  .filter(name => !legacyLookups.some(([legacy]) => legacy === name)));
const legacyOnly = new Set(legacyLookups.map(([name]) => name)
  .filter(name => !moduleLookups.some(([current]) => current === name)));
const floatConversions = ["lean_float_of_nat", "lean_float32_of_nat"];
const fixedOwnedHooks = [
  ["lean_mk_mangled_boxed_name", 1],
  ["lean_ir_format_fn_body_head", 1],
];

function stripComments(source) {
  return source.replace(/\/\*[\s\S]*?\*\/|\/\/[^\n]*/g, " ");
}

function parseDeclarations(source) {
  const code = stripComments(source);
  return [...code.matchAll(
    /^\s*extern\s+"C"\s+(?:object\s*\*\s*|\w+\s+)(?<name>lean_\w+)\s*\((?<params>[^()]*)\)\s*;/gm,
  )].map(({ groups }) => ({
    name: groups.name,
    params: groups.params.split(",").map(param => param.trim()),
  }));
}

function exactHook(declarations, [name, arity]) {
  const matches = declarations.filter(declaration => declaration.name === name);
  if (matches.length !== 1) {
    throw new Error(`expected one interpreter declaration for ${name}, found ${matches.length}`);
  }
  if (matches[0].params.length !== arity) {
    throw new Error(`expected ${arity} arguments for ${name}, found ${matches[0].params.length}`);
  }
  return matches[0];
}

function ownedArgument(parameter, hook) {
  const match = /^(object\s*\*\s*|(?:b_)?(?:lean_)?obj_arg\s+)\w+$/.exec(parameter);
  if (!match) throw new Error(`unknown interpreter argument for ${hook}: ${parameter}`);
  return !match[1].startsWith("b_");
}

function ownershipFlag(declarations, hooks, group) {
  let owned;
  for (const hook of hooks) {
    const declaration = exactHook(declarations, hook);
    for (const parameter of declaration.params) {
      const current = ownedArgument(parameter, declaration.name);
      if (owned !== undefined && owned !== current) {
        throw new Error(`mixed argument ownership in ${group} group at ${declaration.name}: ${parameter}`);
      }
      owned = current;
    }
  }
  return Number(!owned);
}

function requireOwnedArguments(declarations, hooks) {
  for (const hook of hooks) {
    const declaration = exactHook(declarations, hook);
    for (const parameter of declaration.params) {
      if (!ownedArgument(parameter, declaration.name)) {
        throw new Error(`expected owned interpreter argument for ${declaration.name}: ${parameter}`);
      }
    }
  }
}

function runtimeExitFlag(runtimeHeader) {
  const code = stripComments(runtimeHeader);
  const exitWithoutName = [...code.matchAll(/\bexit_without_finalization\s*\(/g)];
  const ioExitName = [...code.matchAll(/\blean_io_exit\s*\(/g)];

  if (exitWithoutName.length === 0 && ioExitName.length === 0) return 0;
  const hasExpectedExitWithoutFinalization = exitWithoutName.length === 1 &&
    /\bvoid\s+exit_without_finalization\s*\(\s*int\s+\w+\s*\)\s*;/.test(code);
  const hasExpectedIoExit = ioExitName.length === 1 &&
    /\blean_obj_res\s+lean_io_exit\s*\(\s*uint8_t\s+\w+\s*,\s*uint32_t\s+\w+\s*\)\s*;/.test(code);
  if (hasExpectedExitWithoutFinalization && hasExpectedIoExit) {
    return 1;
  }
  throw new Error("unsupported runtime exit hook declarations");
}

export function interpreterAbiHeader(interpreterSource, runtimeHeader = "") {
  const declarations = parseDeclarations(interpreterSource);
  const hasModuleLookup = declarations.some(({ name }) => moduleOnly.has(name));
  const hasLegacyLookup = declarations.some(({ name }) => legacyOnly.has(name));
  if (hasModuleLookup && hasLegacyLookup) {
    throw new Error("interpreter source mixes legacy and module-index lookup APIs");
  }

  const lookups = hasModuleLookup ? moduleLookups : legacyLookups;
  const lookupOwnership = ownershipFlag(declarations, lookups, "lookup");
  const floatOwnership = ownershipFlag(declarations,
    floatConversions.map(name => [name, 1]), "Float conversion");
  requireOwnedArguments(declarations, fixedOwnedHooks);
  const appModuleLookups = Number(hasModuleLookup);
  const runtimeExitHooks = runtimeExitFlag(runtimeHeader);

  return [
    "#pragma once",
    `#define VIR_IR_BORROWS_LOOKUPS ${lookupOwnership}`,
    `#define VIR_IR_BORROWS_FLOAT_NAT ${floatOwnership}`,
    `#define VIR_IR_APP_MOD_LOOKUPS ${appModuleLookups}`,
    `#define VIR_RUNTIME_EXIT_HOOKS ${runtimeExitHooks}`,
    "",
  ].join("\n");
}

if (process.argv[1] && import.meta.url === pathToFileURL(realpathSync(process.argv[1])).href) {
  const [, , interpreterPath, runtimeHeaderPath, outputPath] = process.argv;
  if (!interpreterPath || !runtimeHeaderPath || !outputPath) {
    throw new Error("usage: interpreter-abi.mjs <ir_interpreter.cpp> <runtime/io.h> <header>");
  }
  const [interpreterSource, runtimeHeader] = await Promise.all([
    readFile(interpreterPath, "utf8"),
    readFile(runtimeHeaderPath, "utf8"),
  ]);
  await writeTextIfChanged(outputPath, interpreterAbiHeader(interpreterSource, runtimeHeader));
}
