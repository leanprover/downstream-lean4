/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

import assert from "node:assert/strict";
import test from "node:test";
import { interpreterAbiHeader } from "../../scripts/native/interpreter-abi.mjs";

const legacyOwned = `
extern "C" object * lean_ir_find_env_decl(object * env, object * n);
extern "C" object * lean_ir_find_env_decl_boxed(object * env, object * n);
extern "C" object * lean_get_regular_init_fn_name_for(object * env, object * fn);
extern "C" object * lean_decl_get_sorry_dep(object * env, object * n);
extern "C" object * lean_get_export_name_for(object * env, object * fn);
extern "C" obj_res lean_get_imported_decl_module(obj_arg env, obj_arg fn);
extern "C" obj_res lean_get_symbol_stem(obj_arg env, obj_arg fn);
extern "C" obj_res lean_mk_mangled_boxed_name(obj_arg str);
extern "C" object * lean_ir_format_fn_body_head(object * b);
extern "C" double lean_float_of_nat(lean_obj_arg a);
extern "C" float lean_float32_of_nat(lean_obj_arg a);
`;

const moduleBorrowed = `
extern "C" object * lean_ir_find_env_decl(b_obj_arg env, b_obj_arg n);
extern "C" object * lean_ir_find_env_decl_in(b_obj_arg env, b_obj_arg mod, b_obj_arg n);
extern "C" object * lean_ir_find_env_decl_boxed_at(b_obj_arg env, b_obj_arg mod, b_obj_arg n);
extern "C" obj_res lean_ir_get_symbol_stem_at(b_obj_arg env, b_obj_arg mod, b_obj_arg fn);
extern "C" object * lean_ir_get_regular_init_fn_name_at(b_obj_arg env, b_obj_arg mod, b_obj_arg fn);
extern "C" object * lean_ir_get_init_fn_name_at(b_obj_arg env, b_obj_arg mod, b_obj_arg fn);
extern "C" object * lean_ir_get_export_name_at(b_obj_arg env, b_obj_arg mod, b_obj_arg fn);
extern "C" obj_res lean_ir_get_module_name_at(b_obj_arg env, b_obj_arg mod);
extern "C" object * lean_decl_get_sorry_dep(b_obj_arg env, b_obj_arg n);
extern "C" obj_res lean_mk_mangled_boxed_name(obj_arg str);
extern "C" object * lean_ir_format_fn_body_head(object * b);
extern "C" double lean_float_of_nat(b_lean_obj_arg a);
extern "C" float lean_float32_of_nat(b_lean_obj_arg a);
`;

const header = (lookups, floats, modules, exit, initMod = 0, reusableCaches = 0, floatLiterals = 0, inlineStRef = 0) => [
  "#pragma once",
  `#define VIR_IR_BORROWS_LOOKUPS ${lookups}`,
  `#define VIR_IR_BORROWS_FLOAT_NAT ${floats}`,
  `#define VIR_IR_APP_MOD_LOOKUPS ${modules}`,
  `#define VIR_IR_INIT_MOD_ARG ${initMod}`,
  `#define VIR_IR_REUSABLE_CACHES ${reusableCaches}`,
  `#define VIR_IR_FLOAT_LITERALS ${floatLiterals}`,
  `#define VIR_RUNTIME_EXIT_HOOKS ${exit}`,
  `#define VIR_RUNTIME_INLINE_ST_REF ${inlineStRef}`,
  "",
].join("\n");

test("rejects borrowed lookup results and swapped scalar returns", () => {
  for (const source of [legacyOwned, moduleBorrowed]) {
    for (const [before, after] of [
      ["object * lean_ir_find_env_decl(", "b_lean_obj_res lean_ir_find_env_decl("],
      ["obj_res lean_mk_mangled_boxed_name(", "b_obj_res lean_mk_mangled_boxed_name("],
      ["double lean_float_of_nat(", "float lean_float_of_nat("],
      ["float lean_float32_of_nat(", "double lean_float32_of_nat("],
    ]) {
      assert.throws(() => interpreterAbiHeader(source.replace(before, after)), /unexpected return type/);
    }
  }
});

test("recognizes the pinned legacy hooks and owning arguments", () => {
  assert.equal(interpreterAbiHeader(legacyOwned), header(0, 0, 0, 0));
});

test("recognizes module-index hooks and borrowed arguments", () => {
  assert.equal(interpreterAbiHeader(moduleBorrowed), header(1, 1, 1, 0));
});

test("derives Float and lookup ownership independently", () => {
  const ownedFloats = moduleBorrowed
    .replaceAll("b_lean_obj_arg", "lean_obj_arg");
  assert.equal(interpreterAbiHeader(ownedFloats), header(1, 0, 1, 0));
  const borrowedFloats = legacyOwned
    .replaceAll("lean_obj_arg", "b_lean_obj_arg");
  assert.equal(interpreterAbiHeader(borrowedFloats), header(0, 1, 0, 0));
});

test("comments, whitespace and the runtime exit signatures are handled", () => {
  const source = moduleBorrowed.replace("b_obj_arg mod,", "\n  b_obj_arg /* borrowed */ mod,");
  const runtime = `
    [[noreturn]] void exit_without_finalization(int code);
    extern "C" lean_obj_res lean_io_exit(uint8_t code, uint32_t grace_period_ms);
  `;
  assert.equal(interpreterAbiHeader(`/* ${legacyOwned} */\n${source}`, runtime), header(1, 1, 1, 1));
  assert.equal(interpreterAbiHeader(moduleBorrowed, "// void exit_without_finalization(int);"), header(1, 1, 1, 0));
  assert.throws(() => interpreterAbiHeader(moduleBorrowed,
    "void exit_without_finalization(int code); lean_obj_res lean_io_exit(uint8_t code);"),
  /unsupported runtime exit hook declarations/);
  assert.throws(() => interpreterAbiHeader(moduleBorrowed,
    "void exit_without_finalization(long code);"),
  /unsupported runtime exit hook declarations/);
});

test("requires every hook exactly once", () => {
  for (const source of [legacyOwned, moduleBorrowed]) {
    for (const line of source.trim().split("\n")) {
      const name = line.match(/(lean_\w+)\(/)[1];
      assert.throws(() => interpreterAbiHeader(source.replace(line, `// ${line}`)),
        new RegExp(`for ${name}, found 0`));
      assert.throws(() => interpreterAbiHeader(source + line),
        new RegExp(`for ${name}, found 2`));
    }
  }
});

test("rejects mixed ownership within hook groups", () => {
  assert.throws(() => interpreterAbiHeader(
    moduleBorrowed.replace("b_obj_arg n);\nextern", "obj_arg n);\nextern")), /mixed argument ownership.*lookup/);
  assert.throws(() => interpreterAbiHeader(
    moduleBorrowed.replace("b_lean_obj_arg a", "lean_obj_arg a")), /mixed argument ownership.*Float/);
});

test("rejects unknown argument types, arity drift and mixed API variants", () => {
  assert.throws(() => interpreterAbiHeader(legacyOwned.replace("lean_obj_arg a", "new_arg a")), /unknown interpreter argument/);
  assert.throws(() => interpreterAbiHeader(
    legacyOwned.replace("object * env, object * n", "object * n")), /expected 2 arguments/);
  assert.throws(() => interpreterAbiHeader(
    moduleBorrowed + "\nextern \"C\" object * lean_ir_find_env_decl_boxed(object * env, object * n);\n"),
  /mixes legacy and module-index lookup APIs/);
});

test("requires fixed-owned interpreter hooks", () => {
  for (const source of [legacyOwned, moduleBorrowed]) {
    assert.throws(() => interpreterAbiHeader(source.replace(
      "lean_mk_mangled_boxed_name(obj_arg str)",
      "lean_mk_mangled_boxed_name(b_obj_arg str)",
    )), /expected owned interpreter argument for lean_mk_mangled_boxed_name/);
    assert.throws(() => interpreterAbiHeader(source.replace(
      "lean_ir_format_fn_body_head(object * b)",
      "lean_ir_format_fn_body_head(b_obj_arg b)",
    )), /expected owned interpreter argument for lean_ir_format_fn_body_head/);
  }
});

test("validates the optional nullary meta restriction hook independently of cache support", () => {
  const withHook = declaration => interpreterAbiHeader(`${moduleBorrowed}\n${declaration}`);
  const hook = 'extern "C" uint8 lean_is_meta_restricted();';
  const expected = interpreterAbiHeader(moduleBorrowed);
  assert.equal(withHook(hook), expected);
  assert.equal(withHook('extern "C" uint8_t lean_is_meta_restricted( /* no args */ );'), expected);
  assert.throws(() => withHook(hook.replace("uint8", "uint32_t")),
    /unexpected return type for lean_is_meta_restricted: uint32_t/);
  assert.throws(() => withHook(hook.replace("()", "(b_obj_arg env)")),
    /expected 0 arguments for lean_is_meta_restricted, found 1/);
  assert.throws(() => withHook(`${hook}\n${hook}`), /for lean_is_meta_restricted, found 2/);
  assert.throws(() => withHook("if (lean_is_meta_restricted()) return;"),
    /unsupported lean_is_meta_restricted declaration/);
});

test("detects module-scoped run_init and reusable interpreter caches", () => {
  const twoArgInit = `${moduleBorrowed}
object * run_init(name const & decl, name const & init_decl) { return nullptr; }
`;
  assert.equal(interpreterAbiHeader(twoArgInit), header(1, 1, 1, 0, 0, 0));

  const nightlySource = `${moduleBorrowed}
extern "C" uint8 lean_environment_imports_permanent(
  /* borrowed */ b_obj_arg env);
extern "C" object* lean_ir_get_sorry_dep_at(b_obj_arg env, b_obj_arg mod, b_obj_arg fn);
object * run_init(name const & decl, /* init */ name const & init_decl, b_obj_arg mod) { return nullptr; }
`;
  assert.equal(interpreterAbiHeader(nightlySource), header(1, 1, 1, 0, 1, 1));

  assert.throws(() => interpreterAbiHeader(`${moduleBorrowed}
extern "C" object* lean_ir_get_sorry_dep_at(b_obj_arg env, b_obj_arg mod, b_obj_arg fn);
object * run_init(name const & decl, name const & init_decl, b_obj_arg mod = box(0)) { return nullptr; }
`), /unsupported interpreter::run_init declaration/);

  assert.throws(() => interpreterAbiHeader(`${moduleBorrowed}
obj_res run_init(name const & decl, name const & init_decl, b_obj_arg mod) { return nullptr; }
`), /unsupported interpreter::run_init declaration/);

  assert.throws(() => interpreterAbiHeader(`${moduleBorrowed}
extern "C" bool lean_environment_imports_permanent(b_obj_arg env) { return false; }
`), /unsupported lean_environment_imports_permanent declaration/);

  assert.throws(() => interpreterAbiHeader(`${moduleBorrowed}
static object* lean_ir_get_sorry_dep_at(b_obj_arg env, b_obj_arg mod, b_obj_arg fn);
`), /unsupported lean_ir_get_sorry_dep_at declaration/);

  assert.throws(() => interpreterAbiHeader(`${moduleBorrowed}
extern "C" object* lean_ir_get_sorry_dep_at(b_obj_arg env, b_obj_arg mod, b_obj_arg fn);
object * run_init(name const & decl, name const & init_decl, obj_arg mod) { return nullptr; }
`), /expected borrowed module argument for run_init/);

  assert.throws(() => interpreterAbiHeader(`${moduleBorrowed}
extern "C" object* lean_ir_get_sorry_dep_at(b_obj_arg env, b_obj_arg mod, b_obj_arg fn);
object * run_init(name const & decl, name const & init_decl) { return nullptr; }
`), /mixes 2-arg run_init with lean_ir_get_sorry_dep_at/);

  assert.throws(() => interpreterAbiHeader(`${moduleBorrowed}
object * run_init(name const & decl, name const & init_decl, b_obj_arg mod) { return nullptr; }
`), /for lean_ir_get_sorry_dep_at, found 0/);

  assert.throws(() => interpreterAbiHeader(`${moduleBorrowed}
extern "C" object* lean_ir_get_sorry_dep_at(obj_arg env, obj_arg mod, obj_arg fn);
object * run_init(name const & decl, name const & init_decl, b_obj_arg mod) { return nullptr; }
`), /mixed argument ownership in lookup group at lean_ir_get_sorry_dep_at/);

  assert.throws(() => interpreterAbiHeader(`${moduleBorrowed}
extern "C" uint8 lean_environment_imports_permanent(obj_arg env);
`), /expected borrowed interpreter argument for lean_environment_imports_permanent/);

  assert.throws(() => interpreterAbiHeader(`${moduleBorrowed}
extern "C" int lean_environment_imports_permanent(b_obj_arg env);
`), /unexpected return type for lean_environment_imports_permanent: int/);

  assert.throws(() => interpreterAbiHeader(`${moduleBorrowed}
extern "C" uint8 lean_ir_get_sorry_dep_at(b_obj_arg env, b_obj_arg mod, b_obj_arg fn);
object * run_init(name const & decl, name const & init_decl, b_obj_arg mod) { return nullptr; }
`), /unexpected return type for lean_ir_get_sorry_dep_at: uint8/);

  assert.throws(() => interpreterAbiHeader(`${legacyOwned}
extern "C" object* lean_ir_get_sorry_dep_at(obj_arg env, obj_arg mod, obj_arg fn);
`), /mixes module-scoped init hooks with legacy lookups/);
});

test("detects Float and Float32 IR literal layout", () => {
  assert.equal(interpreterAbiHeader(`${legacyOwned}
enum class lit_val_kind { Num, Str };
`), header(0, 0, 0, 0, 0, 0, 0));

  assert.equal(interpreterAbiHeader(`${moduleBorrowed}
enum class lit_val_kind { Num, Str, ByteArray };
`), header(1, 1, 1, 0, 0, 0, 0));

  const withFloats = `${moduleBorrowed}
enum class lit_val_kind { Num, Str, ByteArray, Float, Float32 };
uint64_t lit_val_float_bits(lit_val const & l) { lean_assert(lit_val_tag(l) == lit_val_kind::Float); return cnstr_get_uint64(l.raw(), 0); }
uint32_t lit_val_float32_bits(lit_val const & l) { lean_assert(lit_val_tag(l) == lit_val_kind::Float32); return cnstr_get_uint32(l.raw(), 0); }
`;
  assert.equal(interpreterAbiHeader(withFloats), header(1, 1, 1, 0, 0, 0, 1));

  assert.throws(() => interpreterAbiHeader(`${moduleBorrowed}
enum class lit_val_kind { Num, Str, Float, Float32 };
uint64_t lit_val_float_bits(lit_val const & l) { return cnstr_get_uint64(l.raw(), 0); }
uint32_t lit_val_float32_bits(lit_val const & l) { return cnstr_get_uint32(l.raw(), 0); }
`), /unsupported lit_val_kind layout/);

  assert.throws(() => interpreterAbiHeader(`${moduleBorrowed}
enum class lit_val_kind { Num, Str, ByteArray, Float, Float32 };
uint64_t lit_val_float_bits(lit_val const & l) { return cnstr_get_uint64(l.raw(), 8); }
uint32_t lit_val_float32_bits(lit_val const & l) { return cnstr_get_uint32(l.raw(), 0); }
`), /unsupported lit_val float literal accessor declarations/);

  assert.throws(() => interpreterAbiHeader(`${moduleBorrowed}
enum class lit_val_kind { Num, Str, ByteArray };
uint64_t lit_val_float_bits(lit_val const & l) { return cnstr_get_uint64(l.raw(), 0); }
`), /defines float literal getters without Float\/Float32/);
});

test("detects inline ST.Ref primitives and *_mt slow-path hooks in lean.h", () => {
  const pinnedLeanHeader = `
LEAN_EXPORT lean_obj_res lean_st_mk_ref(lean_obj_arg);
LEAN_EXPORT lean_obj_res lean_st_ref_get(b_lean_obj_arg);
LEAN_EXPORT lean_obj_res lean_st_ref_put(b_lean_obj_arg, lean_obj_arg);
LEAN_EXPORT lean_obj_res lean_st_ref_take(b_lean_obj_arg);
LEAN_EXPORT lean_obj_res lean_st_ref_swap(b_lean_obj_arg, lean_obj_arg);
`;
  assert.equal(interpreterAbiHeader(legacyOwned, "", pinnedLeanHeader), header(0, 0, 0, 0, 0, 0, 0, 0));
  assert.throws(
    () => interpreterAbiHeader(legacyOwned, "", pinnedLeanHeader.replace("lean_st_ref_put", "other")),
    /unsupported ST\.Ref header declarations for lean_st_ref_put/,
  );

  const nightlyLeanHeader = `
LEAN_EXPORT lean_obj_res lean_st_mk_ref(lean_obj_arg);
LEAN_EXPORT lean_obj_res lean_st_ref_get_mt(b_lean_obj_arg);
LEAN_EXPORT lean_obj_res lean_st_ref_get_field_mt(b_lean_obj_arg, uint32_t);
LEAN_EXPORT lean_obj_res lean_st_ref_put_mt(b_lean_obj_arg, lean_obj_arg);
LEAN_EXPORT lean_obj_res lean_st_ref_take_mt(b_lean_obj_arg);
LEAN_EXPORT lean_obj_res lean_st_ref_swap_mt(b_lean_obj_arg, lean_obj_arg);
static inline lean_obj_res lean_st_ref_get(b_lean_obj_arg ref) { return lean_st_ref_get_mt(ref); }
static inline lean_obj_res lean_st_ref_get_field(b_lean_obj_arg ref, uint32_t idx) { return lean_st_ref_get_field_mt(ref, idx); }
static inline lean_obj_res lean_st_ref_put(b_lean_obj_arg ref, lean_obj_arg a) { return lean_st_ref_put_mt(ref, a); }
static inline lean_obj_res lean_st_ref_take(b_lean_obj_arg ref) { return lean_st_ref_take_mt(ref); }
static inline lean_obj_res lean_st_ref_swap(b_lean_obj_arg ref, lean_obj_arg a) { return lean_st_ref_swap_mt(ref, a); }
`;
  assert.equal(interpreterAbiHeader(moduleBorrowed, "", nightlyLeanHeader), header(1, 1, 1, 0, 0, 0, 0, 1));

  for (const source of [pinnedLeanHeader, nightlyLeanHeader]) {
    assert.throws(
      () => interpreterAbiHeader(moduleBorrowed, "", source.replace("b_lean_obj_arg", "lean_obj_arg")),
      /unsupported ST\.Ref header declarations for lean_st_ref_get/,
    );
  }

  assert.throws(
    () => interpreterAbiHeader(moduleBorrowed, "", nightlyLeanHeader.replace("lean_st_ref_get_field_mt", "lean_st_ref_other")),
    /unsupported ST\.Ref header declarations/,
  );
  assert.throws(
    () => interpreterAbiHeader(moduleBorrowed, "", "static inline lean_obj_res lean_st_ref_put(b_lean_obj_arg r, lean_obj_arg a) { return a; }"),
    /unsupported ST\.Ref header declarations/,
  );
});
