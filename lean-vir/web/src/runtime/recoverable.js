/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

// A provider and the runtime can come from independent bundles. Use a
// shared key but bind the opt-in to this function alone. Wrappers and
// replacement providers must make their own decision about recovery.
const marker = Symbol.for("lean-vir.recoverable");

export function recoverable(binding) {
  return Object.defineProperty(binding, marker, { value: binding });
}

export function canRecover(binding) {
  try {
    return Object.getOwnPropertyDescriptor(binding, marker)?.value === binding;
  } catch {
    // A revoked proxy cannot establish eligibility. Preserve its throw.
    return false;
  }
}
