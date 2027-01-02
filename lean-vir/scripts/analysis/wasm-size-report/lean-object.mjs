/*
Copyright (c) 2027 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

const areas = {
  runtime: "Lean C runtime",
  kernel: "Lean kernel support",
  util: "Lean utility support",
  library: "Lean library support",
};

// object_for_source flattens the checkout path together with the source path.
// Match the source suffix so a relocated checkout keeps the same ownership.
export function leanObject(name) {
  if (name === "ir_interpreter.o") {
    return { area: "Lean upstream IR interpreter", label: name, source: "src/library/ir_interpreter.cpp" };
  }
  if (name.startsWith("wasm_upstream_shim_")) return null;
  const native = /_src_(runtime|kernel|util|library)_(.+\.cpp)\.o$/.exec(name);
  if (native) {
    const [, group, file] = native;
    return { area: areas[group], label: `Lean/${group}/${file}`, source: `src/${group}/${file}` };
  }
  const generated = /_stage0_stdlib_(.+\.c)\.o$/.exec(name);
  if (generated) {
    return { area: "Lean generated library support", label: `Lean stage0/${generated[1]}` };
  }
  return null;
}
