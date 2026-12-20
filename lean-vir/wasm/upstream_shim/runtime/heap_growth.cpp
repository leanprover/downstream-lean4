/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

#include <cerrno>
#include <cstdint>
#include <cstdlib>
#include <unistd.h>

namespace {

constexpr uint32_t page_size = 65536;
// Keep the logical break representable as a wasm32 address.
constexpr uint32_t max_pages = UINT32_MAX / page_size;
uint32_t break_pages = 0;

} // namespace

// WASI libc's dlmalloc asks for page-aligned increments. Keep its logical
// break separate from reserved pages so a sequence of small requests does
// not need a memory.grow for every page. This reactor is single-threaded.
extern "C" void *sbrk(intptr_t increment) {
    if (increment < 0 || increment % page_size != 0) std::abort();
    const uint32_t capacity = __builtin_wasm_memory_size(0);
    if (break_pages == 0) break_pages = capacity;

    const uint32_t pages = static_cast<uint32_t>(increment) / page_size;
    if (break_pages > max_pages || pages > max_pages - break_pages) {
        errno = ENOMEM;
        return reinterpret_cast<void *>(-1);
    }

    const uint32_t next = break_pages + pages;
    if (next > capacity) {
        const uint32_t needed = next - capacity;
        // Grow geometrically and keep speculative capacity at most 1/8
        // of the current heap. A bounded instance can still grow exactly.
        const uint32_t spare = capacity / 8;
        const uint32_t growth = spare > needed && spare <= max_pages - capacity ? spare : needed;
        if (__builtin_wasm_memory_grow(0, growth) == SIZE_MAX &&
            (growth == needed || __builtin_wasm_memory_grow(0, needed) == SIZE_MAX)) {
            errno = ENOMEM;
            return reinterpret_cast<void *>(-1);
        }
    }
    auto *previous = reinterpret_cast<void *>(break_pages * page_size);
    break_pages = next;
    return previous;
}
