/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

#include <stdint.h>

#include <string>

#include "interpreter/lookup_args.h"
#include "kernel/trace.h"
#include "library/elab_environment.h"
#include "library/init_attribute.h"
#include "library/time_task.h"
#include "runtime/alloc.h"
#include "runtime/exception.h"
#include "runtime/interrupt.h"
#include "runtime/object.h"
#include "runtime/thread.h"
#include "util/name.h"
#include "util/option_declarations.h"
#include "util/options.h"

// wasm-ld bounds of the linear-memory shadow stack, which grows down.
extern "C" unsigned char __stack_low;
extern "C" unsigned char __stack_high;

namespace lean {

// Exhausting the shadow stack would otherwise surface as an anonymous
// out-of-bounds trap. Keep enough headroom below each checkpoint for the
// callees that run until the next one, and for raising the exception itself.
void check_system(char const * component_name, bool) {
    uintptr_t low = reinterpret_cast<uintptr_t>(&__stack_low);
    uintptr_t high = reinterpret_cast<uintptr_t>(&__stack_high);
    uintptr_t reserve = (high - low) / 4;
    if (reserve > 64 * 1024) reserve = 64 * 1024;
    uintptr_t current = reinterpret_cast<uintptr_t>(__builtin_frame_address(0));
    if (current < low + reserve) {
        // Not stack_space_exception: its text recommends native `lean` flags.
        throw throwable(std::string("deep recursion was detected at '") +
                        (component_name != nullptr ? component_name : "lean") + "': the " +
                        std::to_string((high - low) / 1024) + " KiB Wasm stack is nearly exhausted");
    }
}

// Heartbeat, cancellation and tracing hooks are intentionally inert in this
// single threaded build. They should become real WASI/runtime integrations
// before exposing cancellation, heartbeat, or trace-sensitive workloads.
void reset_heartbeat() {}

void save_stack_info(bool) {}

// Single-threaded WASI has no worker threads (`runtime/thread.cpp` is not linked).
// Referenced by interpreter::leave_caches (unreachable when m_can_retain is false)
// and task_manager::spawn_dedicated_worker (unreachable when g_task_manager is null).
void register_thread_finalizer(thread_finalizer, void *) {}
void run_thread_finalizers() {}

#if VIR_IR_REUSABLE_CACHES
// Matches upstream runtime/interrupt.cpp using alloc.cpp's heartbeat counter.
scope_restore_num_heartbeats::scope_restore_num_heartbeats() : m_old(get_num_heartbeats()) {}

scope_restore_num_heartbeats::~scope_restore_num_heartbeats() {
    set_heartbeats(m_old);
}
#endif

void notify_assertion_violation(char const *, int, char const *) {
    __builtin_trap();
}

bool options::get_bool(name const &, bool default_value) const {
    return default_value;
}

time_task::time_task(std::string const & category, options const &, name):
    m_category(category),
    m_timeit(),
    m_parent_task(nullptr) {
}

time_task::~time_task() {}

scope_trace_env::scope_trace_env(elab_environment const &, options const &):
    m_old_opts(nullptr) {
}

scope_trace_env::~scope_trace_env() {}

environment elab_environment::to_kernel_env() const {
    lean_inc(raw());
    return environment(raw());
}

// Option registration is side-effect-only metadata for this build: package
// execution uses default option values and does not expose option declaration
// discovery.
void register_option(name const &, name const &, data_value_kind, char const *, char const *) {}

} // namespace lean

// Lean's meta.restrict hook (lean4#16772). VIR executes precompiled IR without
// an elaborator, so the option keeps its upstream default.
extern "C" uint8_t lean_is_meta_restricted() {
    return 0;
}

#if VIR_IR_REUSABLE_CACHES
// Every VIR package session uses m_env = lean_box(0) and resets on failure or
// reload. Returning 0 keeps m_can_retain = false so ~interpreter() destroys its
// caches instead of leaving stale package declarations in thread-local storage
// for a later session to adopt.
extern "C" uint8_t lean_environment_imports_permanent(b_lean_obj_arg) {
    return 0;
}
#endif

extern "C" lean_obj_res lean_decl_get_sorry_dep(lean_obj_arg env, lean_obj_arg n) {
    lean::vir::release_lookup_arg(env);
    lean::vir::release_lookup_arg(n);
    return lean_box(0);
}

#if VIR_IR_INIT_MOD_ARG
extern "C" lean_obj_res lean_ir_get_sorry_dep_at(lean_obj_arg env, lean_obj_arg mod, lean_obj_arg fn) {
    lean::vir::release_lookup_arg(env);
    lean::vir::release_lookup_arg(mod);
    lean::vir::release_lookup_arg(fn);
    return lean_box(0);
}
#endif

#if VIR_IR_APP_MOD_LOOKUPS
extern "C" lean_obj_res lean_ir_get_export_name_at(lean_obj_arg env, lean_obj_arg mod, lean_obj_arg n) {
    lean::vir::release_lookup_arg(env);
    lean::vir::release_lookup_arg(mod);
    lean::vir::release_lookup_arg(n);
    return lean_box(0);
}

extern "C" lean::obj_res lean_ir_get_module_name_at(lean::obj_arg env, lean::obj_arg mod) {
    // Package sessions have no Lean environment or imported-module provenance.
    lean::elab_environment environment(lean::vir::own_lookup_arg(env));
    lean::object_ref module_idx(lean::vir::own_lookup_arg(mod));
    if (environment.raw() != lean_box(0)) {
        throw lean::exception("package runtime requires an empty Lean environment");
    }
    return lean_box(0);
}
#else
extern "C" lean_obj_res lean_get_export_name_for(lean_obj_arg env, lean_obj_arg n) {
    lean::vir::release_lookup_arg(env);
    lean::vir::release_lookup_arg(n);
    return lean_box(0);
}

extern "C" lean::obj_res lean_get_imported_decl_module(lean::obj_arg env, lean::obj_arg decl) {
    // Package sessions have no Lean environment or imported-module provenance.
    lean::elab_environment environment(lean::vir::own_lookup_arg(env));
    lean::name declaration(lean::vir::own_lookup_arg(decl));
    if (environment.raw() != lean_box(0)) {
        throw lean::exception("package runtime requires an empty Lean environment");
    }
    return lean_box(0);
}
#endif

