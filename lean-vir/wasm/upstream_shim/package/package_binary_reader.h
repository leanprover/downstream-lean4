/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

#pragma once

#include "runtime/call_effect.h"

#include <stddef.h>
#include <stdint.h>

#include <string>
#include <string_view>
#include <type_traits>

namespace lean::vir {

inline constexpr uint32_t supported_package_format_version = 14;

class package_binary_reader {
    uint8_t const * m_data;
    size_t m_size;
    size_t m_pos = 0;
    std::string m_error;

public:
    bool ok = true;

    package_binary_reader(uint8_t const * data, size_t size):
        m_data(data),
        m_size(size) {
    }

    std::string const & error() const {
        return m_error;
    }

    bool at_end() const {
        return m_pos == m_size;
    }

    size_t pos() const {
        return m_pos;
    }

    size_t remaining() const {
        return m_size - m_pos;
    }

    bool count_fits(uint32_t count, char const * label, size_t min_item_bytes) {
        if (!ok) {
            return false;
        }
        if (min_item_bytes == 0) {
            fail(std::string(label) + " minimum item size must be positive");
            return false;
        }
        if (count > remaining() / min_item_bytes) {
            fail(
                std::string(label) + " count " + std::to_string(count) +
                " exceeds remaining section bytes " + std::to_string(remaining()));
            return false;
        }
        return true;
    }

    uint32_t bounded_count(char const * label, size_t min_item_bytes) {
        uint32_t count = u32();
        if (!count_fits(count, label, min_item_bytes)) {
            return 0;
        }
        return count;
    }

    void fail(std::string const & message) {
        if (ok) {
            ok = false;
            m_error = "byte " + std::to_string(m_pos) + ": " + message;
        }
    }

    uint8_t u8() {
        if (!ok) {
            return 0;
        }
        if (m_pos >= m_size) {
            fail("unexpected end of IR package");
            return 0;
        }
        return m_data[m_pos++];
    }

    call_effect effect() {
        auto tag = u8();
        if (!valid_call_effect(tag)) {
            fail("invalid call effect tag " + std::to_string(tag));
            return call_effect::pure;
        }
        return static_cast<call_effect>(tag);
    }

    bool boolean() {
        uint8_t value = u8();
        if (value == 0) {
            return false;
        }
        if (value == 1) {
            return true;
        }
        fail("invalid boolean tag " + std::to_string(value));
        return false;
    }

    uint32_t u32() {
        uint32_t b0 = u8();
        uint32_t b1 = u8();
        uint32_t b2 = u8();
        uint32_t b3 = u8();
        return b0 | (b1 << 8) | (b2 << 16) | (b3 << 24);
    }

    uint64_t u64() {
        uint64_t lo = u32();
        uint64_t hi = u32();
        return lo | (hi << 32);
    }

    template <typename T>
    T uleb() {
        static_assert(std::is_unsigned_v<T>);
        constexpr unsigned bits = sizeof(T) * 8;
        T value = 0;
        for (unsigned shift = 0; shift < bits; shift += 7) {
            uint8_t byte = u8();
            if (!ok) return 0;
            T payload = byte & 0x7f;
            if (payload > (static_cast<T>(-1) >> shift)) {
                fail("ULEB128 integer overflow");
                return 0;
            }
            value |= payload << shift;
            if ((byte & 0x80) == 0) {
                if (shift != 0 && payload == 0) {
                    fail("non-canonical ULEB128 integer");
                    return 0;
                }
                return value;
            }
        }
        fail("ULEB128 integer overflow");
        return 0;
    }

    uint32_t uleb32() { return uleb<uint32_t>(); }

    std::string_view take(size_t len) {
        if (!ok) return {};
        if (len > m_size - m_pos) {
            fail("length " + std::to_string(len) + " exceeds remaining section bytes");
            return {};
        }
        std::string_view out(reinterpret_cast<char const *>(m_data + m_pos), len);
        m_pos += len;
        return out;
    }

    std::string string() { return std::string(take(u32())); }
};

}
