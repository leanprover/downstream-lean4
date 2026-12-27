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
    /^\s*extern\s+"C"\s+(?<returnType>object\s*\*|\w+)\s*(?<name>lean_\w+)\s*\((?<params>[^()]*)\)\s*;/gm,
  )].map(({ groups }) => ({
    returnType: groups.returnType.replace(/\s+/g, " ").trim(),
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

function initModArgFlag(source, declarations, hasModuleLookup, lookupOwnership) {
  const code = stripComments(source);
  const sorryAt = declarations.filter(({ name }) => name === "lean_ir_get_sorry_dep_at");
  if (sorryAt.length === 0 && /\blean_ir_get_sorry_dep_at\s*\(/.test(code)) {
    throw new Error("unsupported lean_ir_get_sorry_dep_at declaration");
  }
  const runInit = [...code.matchAll(/\bobject\s*\*\s*run_init\s*\((?<params>[^()]*)\)\s*\{/g)];
  if (runInit.length > 1) {
    throw new Error(`expected at most one interpreter::run_init definition, found ${runInit.length}`);
  }
  const checkSorryAt = () => {
    if (!hasModuleLookup) {
      throw new Error("interpreter source mixes module-scoped init hooks with legacy lookups");
    }
    const hook = exactHook(declarations, ["lean_ir_get_sorry_dep_at", 3]);
    if (!/^(?:object\s*\*|(?:lean_)?obj_res)$/.test(hook.returnType)) {
      throw new Error(`unexpected return type for ${hook.name}: ${hook.returnType}`);
    }
    if (ownershipFlag(declarations, [["lean_ir_get_sorry_dep_at", 3]], "lookup") !== lookupOwnership) {
      throw new Error("mixed argument ownership in lookup group at lean_ir_get_sorry_dep_at");
    }
  };
  if (runInit.length === 0) {
    if (/\brun_init\s*\(/.test(code)) {
      throw new Error("unsupported interpreter::run_init declaration");
    }
    if (sorryAt.length === 0) return 0;
    checkSorryAt();
    return 1;
  }
  const params = runInit[0].groups.params.split(",").map(param => param.trim()).filter(Boolean);
  if (params.length === 2) {
    if (sorryAt.length !== 0) {
      throw new Error("interpreter source mixes 2-arg run_init with lean_ir_get_sorry_dep_at");
    }
    return 0;
  }
  if (params.length === 3) {
    if (ownedArgument(params[2], "run_init")) {
      throw new Error(`expected borrowed module argument for run_init: ${params[2]}`);
    }
    checkSorryAt();
    return 1;
  }
  throw new Error(`unsupported interpreter::run_init arity: ${params.length}`);
}

function reusableCachesFlag(source, declarations) {
  const code = stripComments(source);
  const matches = declarations.filter(({ name }) => name === "lean_environment_imports_permanent");
  if (matches.length === 0) {
    if (/\blean_environment_imports_permanent\s*\(/.test(code)) {
      throw new Error("unsupported lean_environment_imports_permanent declaration");
    }
    return 0;
  }
  const hook = exactHook(declarations, ["lean_environment_imports_permanent", 1]);
  if (!/^uint8(?:_t)?$/.test(hook.returnType)) {
    throw new Error(`unexpected return type for ${hook.name}: ${hook.returnType}`);
  }
  if (ownedArgument(hook.params[0], hook.name)) {
    throw new Error(`expected borrowed interpreter argument for ${hook.name}: ${hook.params[0]}`);
  }
  return 1;
}

function floatLiteralsFlag(source) {
  const code = stripComments(source);
  const enumMatches = [...code.matchAll(/\benum\s+class\s+lit_val_kind\s*\{(?<body>[^}]*)\}\s*;/g)];
  const hasFloatGetter = /\blit_val_float_bits\s*\(/.test(code);
  const hasFloat32Getter = /\blit_val_float32_bits\s*\(/.test(code);
  if (enumMatches.length === 0) {
    if (hasFloatGetter || hasFloat32Getter) {
      throw new Error("interpreter source defines float literal getters without enum class lit_val_kind");
    }
    return 0;
  }
  if (enumMatches.length !== 1) {
    throw new Error(`expected one lit_val_kind enum, found ${enumMatches.length}`);
  }
  const members = enumMatches[0].groups.body
    .split(",")
    .map(member => member.trim())
    .filter(Boolean);
  const legacyMembers = members.length === 2 &&
    members[0] === "Num" && members[1] === "Str";
  const byteArrayMembers = members.length === 3 &&
    members[0] === "Num" && members[1] === "Str" && members[2] === "ByteArray";
  const floatMembers = members.length === 5 &&
    members[0] === "Num" && members[1] === "Str" && members[2] === "ByteArray" &&
    members[3] === "Float" && members[4] === "Float32";
  if (legacyMembers || byteArrayMembers) {
    if (hasFloatGetter || hasFloat32Getter) {
      throw new Error("interpreter source defines float literal getters without Float/Float32 lit_val_kind tags");
    }
    return 0;
  }
  if (!floatMembers) {
    throw new Error(`unsupported lit_val_kind layout: ${members.join(", ")}`);
  }
  const floatGetterOk =
    /\buint64_t\s+lit_val_float_bits\s*\(\s*lit_val\s+const\s*&\s*(?<arg>\w+)\s*\)\s*\{[^}]*\bcnstr_get_uint64\s*\(\s*\k<arg>\.raw\s*\(\s*\)\s*,\s*0\s*\)/.test(code);
  const float32GetterOk =
    /\buint32_t\s+lit_val_float32_bits\s*\(\s*lit_val\s+const\s*&\s*(?<arg>\w+)\s*\)\s*\{[^}]*\bcnstr_get_uint32\s*\(\s*\k<arg>\.raw\s*\(\s*\)\s*,\s*0\s*\)/.test(code);
  if (!floatGetterOk || !float32GetterOk) {
    throw new Error("unsupported lit_val float literal accessor declarations");
  }
  return 1;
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
  const initModArg = initModArgFlag(interpreterSource, declarations, hasModuleLookup, lookupOwnership);
  const reusableCaches = reusableCachesFlag(interpreterSource, declarations);
  const floatLiterals = floatLiteralsFlag(interpreterSource);
  const runtimeExitHooks = runtimeExitFlag(runtimeHeader);

  return [
    "#pragma once",
    `#define VIR_IR_BORROWS_LOOKUPS ${lookupOwnership}`,
    `#define VIR_IR_BORROWS_FLOAT_NAT ${floatOwnership}`,
    `#define VIR_IR_APP_MOD_LOOKUPS ${appModuleLookups}`,
    `#define VIR_IR_INIT_MOD_ARG ${initModArg}`,
    `#define VIR_IR_REUSABLE_CACHES ${reusableCaches}`,
    `#define VIR_IR_FLOAT_LITERALS ${floatLiterals}`,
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
