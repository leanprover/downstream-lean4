/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import { isImmediateHostScalar } from "./value-interfaces.js";

export function directJsArgumentSupported(pair) {
  if (directJsValueSupported(pair)) return true;
  if (pair.value.tag !== "function") return false;
  const { args, result } = pair.native.metadata.signature;
  return pair.value.args.every((value, i) => directJsValueSupported({ native: args[i], value })) &&
    directJsValueSupported({ native: result, value: pair.value.result });
}

export function directJsResultSupported(pair) { return directJsValueSupported(pair); }

function directJsValueSupported(pair) {
  return pair.value.tag === "unit" || pair.value.tag === "jsReference" || isImmediateHostScalar(pair);
}
