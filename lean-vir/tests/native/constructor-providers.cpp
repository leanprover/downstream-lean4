/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

// Shared cases compare pinned native Lean with the actual Wasm link inputs.
// Printed metadata is pointer-size independent; ownership checks run in both.
// The Wasm build additionally checks rejection of a foreign external class.
#include <lean/lean.h>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <initializer_list>

using O = lean_object;
extern "C" {
O * lean_name_mk_string(O *, O *);
O * lean_name_mk_numeral(O *, O *);
O * lean_level_mk_succ(O *);
O * lean_level_mk_param(O *);
O * l_Lean_mkLevelMVar(O *);
O * lean_level_mk_max(O *, O *);
O * lean_level_mk_imax(O *, O *);
unsigned lean_level_hash(O *);
unsigned lean_level_depth(O *);
uint8_t lean_level_has_mvar(O *);
uint8_t lean_level_has_param(O *);
O * lean_expr_mk_bvar(O *);
O * lean_expr_mk_fvar(O *);
O * l_Lean_mkMVar(O *);
O * lean_expr_mk_sort(O *);
O * lean_expr_mk_const(O *, O *);
O * lean_expr_mk_app(O *, O *);
O * lean_expr_mk_lambda(O *, O *, O *, uint8_t);
O * lean_expr_mk_forall(O *, O *, O *, uint8_t);
O * lean_expr_mk_let(O *, O *, O *, O *, uint8_t);
O * lean_expr_mk_lit(O *);
O * lean_expr_mk_proj(O *, O *, O *);
uint64_t lean_expr_hash(O *);
uint8_t lean_expr_binder_info(O *);
uint8_t lean_expr_has_fvar(O *);
uint8_t lean_expr_has_expr_mvar(O *);
uint8_t lean_expr_has_level_mvar(O *);
uint8_t lean_expr_has_level_param(O *);
}

static void check(bool ok, char const * label) {
    if (!ok) { fprintf(stderr, "constructor ownership failure: %s\n", label); exit(1); }
}
static O * copy(O * o) { lean_inc(o); return o; }
static void rc(O * o, int expected) { check(lean_internal_get_rc(o) == expected, "reference count"); }
static O * name(char const * s) { return lean_name_mk_string(lean_box(0), lean_mk_string(s)); }
static void report(char const * label, O * o) {
    printf("%s %u %u %016llx\n", label, lean_obj_tag(o), lean_ctor_num_objs(o),
        static_cast<unsigned long long>(lean_ctor_get_uint64(o, lean_ctor_num_objs(o) * sizeof(void *))));
}
template <class F> static void accessor(F f, O * o) {
    f(copy(o));
    rc(o, 1);
}
static void expr(char const * label, O * o) {
    report(label, o);
    accessor(lean_expr_hash, o);
    accessor(lean_expr_has_fvar, o);
    accessor(lean_expr_has_expr_mvar, o);
    accessor(lean_expr_has_level_mvar, o);
    accessor(lean_expr_has_level_param, o);
    if (lean_obj_tag(o) == 6 || lean_obj_tag(o) == 7) {
        printf("binder %u\n", lean_expr_binder_info(copy(o)));
        rc(o, 1);
    }
    if (lean_obj_tag(o) >= 6 && lean_obj_tag(o) <= 8)
        printf("scalar %u\n", lean_ctor_get_uint8(o, lean_ctor_num_objs(o) * sizeof(void *) + 8));
    lean_dec(o);
}
static void level(char const * label, O * o) {
    report(label, o);
    accessor(lean_level_hash, o);
    accessor(lean_level_depth, o);
    accessor(lean_level_has_mvar, o);
    accessor(lean_level_has_param, o);
    lean_dec(o);
}
static O * bvar(unsigned n = 0) { return lean_expr_mk_bvar(lean_box(n)); }
static O * nat_lit(char const * n) {
    O * lit = lean_alloc_ctor(0, 1, 0);
    lean_ctor_set(lit, 0, lean_cstr_to_nat(n));
    return lean_expr_mk_lit(lit);
}

template <class T> static int init_count = 0;
template <class T> static T init_scalar() { ++init_count<T>; return T(37); }
static int object_init_count = 0;
static O * init_object() { ++object_init_count; return lean_mk_string("once"); }

static lean_once_cell_t * nested_inner_tok = nullptr;
static uint32_t * nested_inner_loc = nullptr;
static int nested_inner_init_count = 0;
static int nested_outer_init_count = 0;

static uint32_t init_nested_inner() {
    ++nested_inner_init_count;
    return 41;
}

static uint32_t init_nested_outer() {
    ++nested_outer_init_count;
    return lean_uint32_once_cold(nested_inner_loc, nested_inner_tok, init_nested_inner) + 1;
}

static void nested_once_providers() {
    lean_once_cell_t inner_tok = LEAN_ONCE_CELL_INITIALIZER;
    lean_once_cell_t outer_tok = LEAN_ONCE_CELL_INITIALIZER;
    uint32_t inner_loc = 0;
    uint32_t outer_loc = 0;
    nested_inner_tok = &inner_tok;
    nested_inner_loc = &inner_loc;

    check(lean_uint32_once_cold(&outer_loc, &outer_tok, init_nested_outer) == 42,
        "once nested initial value");
    check(outer_tok.state == 1 && outer_tok.lock == 0, "once nested outer initialized");
    check(inner_tok.state == 1 && inner_tok.lock == 0, "once nested inner initialized");
    check(nested_outer_init_count == 1 && nested_inner_init_count == 1,
        "once nested cells initialized once");
    check(lean_uint32_once_cold(&outer_loc, &outer_tok, init_nested_outer) == 42,
        "once nested repeated outer value");
    check(lean_uint32_once(&inner_loc, &inner_tok, init_nested_inner) == 41,
        "once nested repeated inner value");
    check(nested_outer_init_count == 1 && nested_inner_init_count == 1,
        "once nested repeated cells initialized once");
    nested_inner_tok = nullptr;
    nested_inner_loc = nullptr;
    puts("nested once providers: distinct cells initialized once");
}

// This mode is invoked only by the Wasm test in an isolated instance. Calling
// the pinned native cold provider recursively would wait forever, so native
// execution deliberately never exercises this path.
static uint32_t * recursive_loc = nullptr;
static lean_once_cell_t * recursive_tok = nullptr;
static int recursive_init_count = 0;

static uint32_t init_same_cell_recursively() {
    check(++recursive_init_count == 1, "same-cell initializer must not be re-entered");
    return lean_uint32_once_cold(recursive_loc, recursive_tok, init_same_cell_recursively);
}

static void same_cell_recursion() {
    lean_once_cell_t tok = LEAN_ONCE_CELL_INITIALIZER;
    uint32_t loc = 0;
    recursive_tok = &tok;
    recursive_loc = &loc;
    (void)lean_uint32_once_cold(&loc, &tok, init_same_cell_recursively);
    check(false, "same-cell recursion must trap");
}

template <class T, class F> static void scalar_once(F cold) {
    lean_once_cell_t tok = LEAN_ONCE_CELL_INITIALIZER;
    T loc = 0;
    int before = init_count<T>;
    check(cold(&loc, &tok, init_scalar<T>) == T(37), "once initial value");
    check(cold(&loc, &tok, init_scalar<T>) == T(37), "once repeated value");
    check(init_count<T> == before + 1 && tok.state == 1, "once scalar initialized once");
}

static void once_providers() {
    scalar_once<uint8_t>(lean_uint8_once_cold);
    scalar_once<uint16_t>(lean_uint16_once_cold);
    scalar_once<uint32_t>(lean_uint32_once_cold);
    scalar_once<uint64_t>(lean_uint64_once_cold);
    scalar_once<size_t>(lean_usize_once_cold);
    scalar_once<float>(lean_float32_once_cold);
    scalar_once<double>(lean_float_once_cold);
    lean_once_cell_t tok = LEAN_ONCE_CELL_INITIALIZER;
    O * loc = nullptr;
    O * value = lean_obj_once(&loc, &tok, init_object);
    check(lean_obj_once(&loc, &tok, init_object) == value, "once object fast path");
    check(lean_obj_once_cold(&loc, &tok, init_object) == value, "once object cold path");
    check(object_init_count == 1 && tok.state == 1, "once object initialized once");
    check(lean_is_persistent(value), "once object persistent");
    puts("once providers: 8 initialized once, object persistent");
    nested_once_providers();
}

#if defined(__wasm32__)
#include "vir_interpreter_abi.h"
extern "C" {
O * lean_ir_find_env_decl(O *, O *);
O * lean_decl_get_sorry_dep(O *, O *);
#if VIR_IR_APP_MOD_LOOKUPS
O * lean_ir_find_env_decl_in(O *, O *, O *);
O * lean_ir_find_env_decl_boxed_at(O *, O *, O *);
O * lean_ir_get_regular_init_fn_name_at(O *, O *, O *);
O * lean_ir_get_init_fn_name_at(O *, O *, O *);
O * lean_ir_get_export_name_at(O *, O *, O *);
O * lean_ir_get_symbol_stem_at(O *, O *, O *);
O * lean_ir_get_module_name_at(O *, O *);
#if VIR_IR_INIT_MOD_ARG
O * lean_ir_get_sorry_dep_at(O *, O *, O *);
#endif
#else
O * lean_ir_find_env_decl_boxed(O *, O *);
O * lean_get_regular_init_fn_name_for(O *, O *);
O * lean_get_export_name_for(O *, O *);
O * lean_get_imported_decl_module(O *, O *);
O * lean_get_symbol_stem(O *, O *);
#endif
double lean_float_of_nat(O *);
float lean_float32_of_nat(O *);
O * lean_float_of_nat___boxed(O *);
// Exercise the actual generated call sites, including their consuming ref argument.
O * l_ST_Prim_Ref_get___boxed(O *, O *, O *, O *);
O * l_ST_Prim_Ref_take___boxed(O *, O *, O *, O *);
O * l_ST_Prim_Ref_put___boxed(O *, O *, O *, O *, O *);
O * l_ST_Prim_Ref_swap___boxed(O *, O *, O *, O *, O *);
#if VIR_RUNTIME_INLINE_ST_REF
O * l_ST_Prim_Ref_getField___boxed(O *, O *, O *, O *, O *);
#endif
#if VIR_IR_REUSABLE_CACHES
uint8_t lean_environment_imports_permanent(O *);
#endif
O * vir_obj_resource(__externref_t);
uint8_t vir_obj_resource_is_valid(O *);
}

// The complete Wasm object set contains host-call adapters. Interpreter
// ownership probes must never invoke JavaScript in this standalone check.
extern "C" void vir_js_uncaught(O *) { std::abort(); }
extern "C" O * vir_js_call_objects(uint32_t, O **, uint32_t, O **) {
    std::abort();
}

static unsigned foreign_finalizations = 0;
static void finalize_foreign(void * data) {
    check(data == &foreign_finalizations, "foreign external payload unchanged");
    ++foreign_finalizations;
}

static void wasm_shim_safety_checks() {
    // Lean's object runtime must already be initialized before main(); do not
    // call lean::initialize_object() manually here.
    lean_external_class * cls = lean_register_external_class(finalize_foreign, nullptr);
    O * foreign = lean_alloc_external(cls, &foreign_finalizations);
    O * scalar = lean_box(42);
    check(vir_obj_resource_is_valid(nullptr) == 0, "null is not a JS resource before registration");
    check(vir_obj_resource_is_valid(scalar) == 0, "scalar is not a JS resource before registration");
    check(vir_obj_resource_is_valid(foreign) == 0, "foreign external class is not a JS resource before registration");

    // Marking a JS resource persistent invokes m_foreach unconditionally.
    O * resource = vir_obj_resource(__builtin_wasm_ref_null_extern());
    check(resource != nullptr && vir_obj_resource_is_valid(resource) == 1, "resource allocated");
    // Re-check non-resource inputs after the VIR external class is registered.
    check(vir_obj_resource_is_valid(nullptr) == 0, "null is not a JS resource after registration");
    check(vir_obj_resource_is_valid(scalar) == 0, "scalar is not a JS resource after registration");
    check(vir_obj_resource_is_valid(foreign) == 0, "foreign external class is not a JS resource after registration");
    lean_dec(foreign);
    check(foreign_finalizations == 1, "foreign external finalizes once");
    lean_mark_persistent(resource);
    check(lean_is_persistent(resource), "resource marked persistent");

    // Keep a guard reference beside the caller and argument references. The
    // object stays live while checking that each hook consumed exactly its
    // owned argument, including when a regression decrements it twice.
    O * env = lean_mk_string("env");
    O * sym = name("Example.decl");
    O * env_guard = copy(env);
    O * sym_guard = copy(sym);
    auto check_lookup_rc = [&](char const * label, O * (*hook)(O *, O *)) {
        O * res = hook(copy(env), copy(sym));
        lean_dec(res);
        check(lean_internal_get_rc(env) == 2 + VIR_IR_BORROWS_LOOKUPS, label);
        check(lean_internal_get_rc(sym) == 2 + VIR_IR_BORROWS_LOOKUPS, label);
        if (VIR_IR_BORROWS_LOOKUPS) { lean_dec(env); lean_dec(sym); }
    };
    check_lookup_rc("lean_ir_find_env_decl rc", lean_ir_find_env_decl);
    check_lookup_rc("lean_decl_get_sorry_dep rc", lean_decl_get_sorry_dep);
#if VIR_IR_APP_MOD_LOOKUPS
    O * mod = name("Example.Mod");
    O * mod_guard = copy(mod);
    auto check_lookup_rc3 = [&](char const * label, O * (*hook)(O *, O *, O *)) {
        O * res = hook(copy(env), copy(mod), copy(sym));
        lean_dec(res);
        check(lean_internal_get_rc(env) == 2 + VIR_IR_BORROWS_LOOKUPS, label);
        check(lean_internal_get_rc(mod) == 2 + VIR_IR_BORROWS_LOOKUPS, label);
        check(lean_internal_get_rc(sym) == 2 + VIR_IR_BORROWS_LOOKUPS, label);
        if (VIR_IR_BORROWS_LOOKUPS) { lean_dec(env); lean_dec(mod); lean_dec(sym); }
    };
    check_lookup_rc3("lean_ir_find_env_decl_in rc", lean_ir_find_env_decl_in);
    check_lookup_rc3("lean_ir_find_env_decl_boxed_at rc", lean_ir_find_env_decl_boxed_at);
    check_lookup_rc3("lean_ir_get_regular_init_fn_name_at rc", lean_ir_get_regular_init_fn_name_at);
    check_lookup_rc3("lean_ir_get_init_fn_name_at rc", lean_ir_get_init_fn_name_at);
    check_lookup_rc3("lean_ir_get_export_name_at rc", lean_ir_get_export_name_at);
    check_lookup_rc3("lean_ir_get_symbol_stem_at rc", lean_ir_get_symbol_stem_at);
#if VIR_IR_INIT_MOD_ARG
    check_lookup_rc3("lean_ir_get_sorry_dep_at rc", lean_ir_get_sorry_dep_at);
#endif
    lean_dec(lean_ir_get_module_name_at(lean_box(0), copy(mod)));
    rc(mod, 2 + VIR_IR_BORROWS_LOOKUPS);
    if (VIR_IR_BORROWS_LOOKUPS) lean_dec(mod);
    lean_dec(mod_guard);
    lean_dec(mod);
#else
    check_lookup_rc("lean_ir_find_env_decl_boxed rc", lean_ir_find_env_decl_boxed);
    check_lookup_rc("lean_get_regular_init_fn_name_for rc", lean_get_regular_init_fn_name_for);
    check_lookup_rc("lean_get_export_name_for rc", lean_get_export_name_for);
    check_lookup_rc("lean_get_symbol_stem rc", lean_get_symbol_stem);
    lean_dec(lean_get_imported_decl_module(lean_box(0), copy(sym)));
    rc(sym, 2 + VIR_IR_BORROWS_LOOKUPS);
    if (VIR_IR_BORROWS_LOOKUPS) lean_dec(sym);
#endif
#if VIR_IR_REUSABLE_CACHES
    check(lean_environment_imports_permanent(copy(env)) == 0,
        "lean_environment_imports_permanent disables cross-session cache retention");
    rc(env, 3);
    lean_dec(env);
#endif
    lean_dec(env_guard);
    lean_dec(sym_guard);
    lean_dec(sym);
    lean_dec(env);

    O * large = lean_uint64_to_nat(1ULL << 48);
    O * float_guard = copy(large);
    check(lean_float_of_nat(copy(large)) == 0x1p48, "Float.ofNat value");
    rc(large, 2 + VIR_IR_BORROWS_FLOAT_NAT);
    if (VIR_IR_BORROWS_FLOAT_NAT) lean_dec(large);
    check(lean_float32_of_nat(copy(large)) == 0x1p48f, "Float32.ofNat value");
    rc(large, 2 + VIR_IR_BORROWS_FLOAT_NAT);
    if (VIR_IR_BORROWS_FLOAT_NAT) lean_dec(large);
    lean_dec(lean_float_of_nat___boxed(copy(large)));
    rc(large, 2);
    lean_dec(float_guard);
    lean_dec(large);
}

// Mark the ref before storing the payload. Freezing the payload would make its
// reference counts insensitive to a missing retain in get or getField.
static void ref_ownership(bool persistent) {
    O * unit = lean_box(0);
    O * ref = lean_st_mk_ref(unit);
    if (persistent) lean_mark_persistent(ref);
    O * payload = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(payload, 0, unit);
    lean_ctor_set(payload, 1, lean_mk_string("field"));
    check(l_ST_Prim_Ref_swap___boxed(unit, unit, copy(ref), payload, unit) == unit, "initial swap");
    O * got = l_ST_Prim_Ref_get___boxed(unit, unit, copy(ref), unit);
    check(got == payload, "get retains payload");
    rc(got, 2);
    lean_dec(got);
    O * taken = l_ST_Prim_Ref_take___boxed(unit, unit, copy(ref), unit);
    check(taken == payload, "take transfers payload");
    rc(taken, 1);
    lean_dec(l_ST_Prim_Ref_put___boxed(unit, unit, copy(ref), taken, unit));
#if VIR_RUNTIME_INLINE_ST_REF
    O * field = l_ST_Prim_Ref_getField___boxed(unit, unit, copy(ref), lean_box_uint32(1), unit);
    check(field == lean_ctor_get(payload, 1), "getField projects the requested field");
    rc(field, 2);
#endif
    O * previous = l_ST_Prim_Ref_swap___boxed(unit, unit, ref, unit, unit);
    check(previous == payload, "swap transfers payload");
    rc(previous, 1);
    lean_dec(previous);
#if VIR_RUNTIME_INLINE_ST_REF
    rc(field, 1);
    check(std::strcmp(lean_string_cstr(field), "field") == 0, "projected field outlives parent");
    lean_dec(field);
#endif
}

static void taken_ref_read(char const * operation, bool persistent) {
    O * unit = lean_box(0);
    O * ref = lean_st_mk_ref(unit);
    if (persistent) lean_mark_persistent(ref);
    lean_dec(l_ST_Prim_Ref_take___boxed(unit, unit, copy(ref), unit));
    if (std::strcmp(operation, "--taken-ref-take") == 0)
        (void)l_ST_Prim_Ref_take___boxed(unit, unit, ref, unit);
    else if (std::strcmp(operation, "--taken-ref-get") == 0)
        (void)l_ST_Prim_Ref_get___boxed(unit, unit, ref, unit);
    else if (std::strcmp(operation, "--taken-ref-swap") == 0)
        (void)l_ST_Prim_Ref_swap___boxed(unit, unit, ref, unit, unit);
#if VIR_RUNTIME_INLINE_ST_REF
    else if (std::strcmp(operation, "--taken-ref-get-field") == 0)
        (void)l_ST_Prim_Ref_getField___boxed(unit, unit, ref, lean_box_uint32(0), unit);
#endif
    else
        check(false, "unknown taken-ref operation");
}
#endif

int main(int argc, char ** argv) {
    if (argc > 1 && std::strcmp(argv[1], "--same-cell-recursion") == 0) {
#if defined(__wasm__)
        same_cell_recursion();
#else
        check(false, "same-cell recursion is a Wasm-only test");
#endif
        return 0;
    }
    if (argc > 1 && std::strncmp(argv[1], "--taken-ref-", 12) == 0) {
#if defined(__wasm32__)
        taken_ref_read(argv[1], argc > 2 && std::strcmp(argv[2], "--persistent") == 0);
#else
        check(false, "taken-ref checks are Wasm-only tests");
#endif
        return 0;
    }
#if defined(__wasm32__)
    wasm_shim_safety_checks();
    ref_ownership(false);
    ref_ownership(true);
#endif
    once_providers();
    O * prefix = name("αβ₁");
    O * suffix = lean_mk_string("child");
    O * child = lean_name_mk_string(copy(prefix), copy(suffix));
    rc(prefix, 2); rc(suffix, 2);
    report("name.string", child);
    lean_dec(child);
    rc(prefix, 1); rc(suffix, 1);
    lean_dec(suffix);
    for (char const * digits : {"0", "18446744073709551615", "18446744073709551616",
            "10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"}) {
        O * n = lean_cstr_to_nat(digits);
        O * named = lean_name_mk_numeral(copy(prefix), copy(n));
        rc(prefix, 2);
        if (!lean_is_scalar(n)) rc(n, 2);
        report("name.numeral", named);
        lean_dec(named);
        rc(prefix, 1);
        if (!lean_is_scalar(n)) rc(n, 1);
        lean_dec(n);
        expr("expr.nat", nat_lit(digits));
    }
    lean_dec(prefix);
    for (char const * id : {"x", "αβ₁"}) {
        expr("fvar", lean_expr_mk_fvar(name(id)));
        expr("mvar", l_Lean_mkMVar(name(id)));
        level("level.mvar", l_Lean_mkLevelMVar(name(id)));
        level("level.param", lean_level_mk_param(name(id)));
    }
    expr("fvar.anon", lean_expr_mk_fvar(lean_box(0)));
    level("succ", lean_level_mk_succ(lean_box(0)));
    level("max", lean_level_mk_max(lean_level_mk_param(name("u")), l_Lean_mkLevelMVar(name("v"))));
    level("imax", lean_level_mk_imax(l_Lean_mkLevelMVar(name("u")), lean_level_mk_succ(lean_box(0))));
    expr("bvar", bvar()); expr("bvar.max", bvar(1048574));
    expr("sort", lean_expr_mk_sort(l_Lean_mkLevelMVar(name("u"))));
    O * levels = lean_alloc_ctor(1, 2, 0);
    lean_ctor_set(levels, 0, lean_level_mk_param(name("u")));
    lean_ctor_set(levels, 1, lean_box(0));
    expr("const", lean_expr_mk_const(name("C"), levels));
    O * shared = lean_expr_mk_fvar(name("x"));
    O * app = lean_expr_mk_app(copy(shared), bvar(4));
    rc(shared, 2);
    expr("app", app);
    rc(shared, 1); lean_dec(shared);
    for (uint8_t binder = 0; binder < 5; ++binder) {
        expr("lam", lean_expr_mk_lambda(name("x"), bvar(), bvar(4), binder));
        expr("forall", lean_expr_mk_forall(name("x"), bvar(), bvar(4), binder));
    }
    for (uint8_t nondep = 0; nondep < 2; ++nondep)
        expr("let", lean_expr_mk_let(name("x"), bvar(), nat_lit("2"), bvar(4), nondep));
    O * str = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(str, 0, lean_mk_string("héllo"));
    expr("string", lean_expr_mk_lit(str));
    expr("proj", lean_expr_mk_proj(name("Prod"), lean_cstr_to_nat("18446744073709551616"), bvar(4)));
    puts("constructor metadata and ownership ok");
}
