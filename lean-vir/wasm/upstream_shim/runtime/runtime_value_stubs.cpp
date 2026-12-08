/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

#include <cstdlib>
#include <limits>
#include <string>
#include <utility>

#include "runtime/object.h"

namespace {

constexpr double infinity = std::numeric_limits<double>::infinity();
constexpr unsigned max_positive_scale = 308;
constexpr unsigned midpoint_scale = 1075;
// 2^4608 > 10^(309 + 1075). A larger coefficient already overflows
// binary64 even after applying the largest retained negative scale.
constexpr size_t max_coefficient_bytes = 576;

double parse_decimal(std::string digits, int exponent) {
    digits.push_back('e');
    digits += std::to_string(exponent);
    return std::strtod(digits.c_str(), nullptr);
}

bool bounded_exponent(b_lean_obj_arg exponent, uint64_t limit, uint64_t & value) {
    if (lean_is_scalar(exponent)) {
        value = lean_unbox(exponent);
        return value <= limit;
    }
    const lean::mpz & n = lean::mpz_value(exponent);
    if (n > lean::mpz(static_cast<lean::uint64>(limit))) return false;
    value = n.mod64();
    return true;
}

lean::mpz power_of_ten(uint64_t exponent) {
    // The bound is derived from the mantissa's allocated size. It can
    // exceed the unsigned exponent accepted by lean::mpz::pow on wasm32.
    lean::mpz result(1);
    lean::mpz base(10);
    while (exponent != 0) {
        if (exponent & 1) result *= base;
        exponent >>= 1;
        if (exponent != 0) base *= base;
    }
    return result;
}

double nat_to_double(b_lean_obj_arg value) {
    if (lean_is_scalar(value)) return static_cast<double>(lean_unbox(value));
    const lean::mpz & n = lean::mpz_value(value);
    // The limb sizes of both Lean mpz backends divide 128 bytes.
    if (n.size_in_bytes() > 128) return infinity;
    return std::strtod(n.to_string().c_str(), nullptr);
}

double scientific_to_double(b_lean_obj_arg mantissa, bool negative_exponent, b_lean_obj_arg exponent) {
    if (lean_is_scalar(mantissa) && lean_unbox(mantissa) == 0) return 0.0;
    if (lean_is_scalar(exponent) && lean_unbox(exponent) == 0) return nat_to_double(mantissa);

    uint64_t scale;
    if (!negative_exponent) {
        if (!bounded_exponent(exponent, max_positive_scale, scale)) return infinity;
        if (lean_is_scalar(mantissa))
            return parse_decimal(std::to_string(lean_unbox(mantissa)), static_cast<int>(scale));
        const lean::mpz & n = lean::mpz_value(mantissa);
        if (n.size_in_bytes() > 128) return infinity;
        return parse_decimal(n.to_string(), static_cast<int>(scale));
    }

    // The limb allocation bounds the binary length. 2.40824 bounds
    // log10(256) from above. Widen before multiplication on wasm32.
    static_assert(sizeof(size_t) <= sizeof(uint32_t));
    const bool small = lean_is_scalar(mantissa);
    const uint64_t bytes = small ? sizeof(size_t) : lean::mpz_value(mantissa).size_in_bytes();
    const uint64_t decimal_digits = bytes * 240824 / 100000 + 1;
    // Values below 1e-324 round to zero even at the subnormal boundary.
    if (!bounded_exponent(exponent, decimal_digits + 323, scale)) return 0.0;
    if (small)
        return parse_decimal(std::to_string(lean_unbox(mantissa)), -static_cast<int>(scale));

    const lean::mpz & n = lean::mpz_value(mantissa);
    if (scale <= midpoint_scale) {
        if (n.size_in_bytes() > max_coefficient_bytes) return infinity;
        return parse_decimal(n.to_string(), -static_cast<int>(scale));
    }

    // Every binary64 rounding midpoint is on the 10^-1075 grid. Keep
    // the exact coefficient on that grid, plus one sticky decimal digit
    // for a nonzero remainder. Both values are in the same rounding
    // interval, including ties and the overflow threshold.
    const lean::mpz divisor = power_of_ten(scale - midpoint_scale);
    const lean::mpz leading = n / divisor;
    if (leading.size_in_bytes() > max_coefficient_bytes) return infinity;
    const bool sticky = leading * divisor != n;
    std::string digits = leading.to_string();
    if (sticky) digits.push_back('1');
    return parse_decimal(std::move(digits), -static_cast<int>(midpoint_scale + sticky));
}

} // namespace

extern "C" double lean_float_of_nat(lean_obj_arg a) {
    double result = nat_to_double(a);
    lean_dec(a);
    return result;
}

extern "C" double vir_float_of_scientific(
        b_lean_obj_arg mantissa, bool negative_exponent, b_lean_obj_arg exponent) {
    return scientific_to_double(mantissa, negative_exponent, exponent);
}

extern "C" float lean_float32_of_nat(lean_obj_arg a) {
    float result = lean_is_scalar(a) ?
        static_cast<float>(lean_unbox(a)) :
        std::strtof(lean::mpz_value(a).to_string().c_str(), nullptr);
    lean_dec(a);
    return result;
}

