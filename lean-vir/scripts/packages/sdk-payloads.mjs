/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import { join, relative } from "node:path";
import { resolveLeanSource } from "../wasm-build-identity.mjs";
import { leanNoticeNames } from "./lean-notices.mjs";

const SDK_PAYLOADS = [
  ["wasm/vir-upstream.wasm", "web/public/vir-upstream.wasm"],
  ["wasm/vir-upstream.dev.wasm", "web/public/vir-upstream.dev.wasm"],
  ["js/vir-runtime.js", "web/src/vir-runtime.js"],
  ["js/vir-runtime-node.js", "web/src/vir-runtime-node.js"],
  ["js/vir-host-bindings.js", "web/src/vir-host-bindings.js"],
  ["js/vir-react-host-bindings.js", "web/src/vir-react-host-bindings.js"],
  ["js/vir-react-dom-client.js", "web/src/vir-react-dom-client.js"],
  // Type declarations for strict TypeScript hosts. They need no installed types.
  ["js/vir-runtime.d.ts", "web/src/vir-runtime.d.ts"],
  ["js/vir-runtime-node.d.ts", "web/src/vir-runtime-node.d.ts"],
  ["js/vir-host-bindings.d.ts", "web/src/vir-host-bindings.d.ts"],
  ["js/vir-react-host-bindings.d.ts", "web/src/vir-react-host-bindings.d.ts"],
  ["js/native-value-interfaces.d.ts", "web/src/native-value-interfaces.d.ts"],
  // Describes a resource bundle's runtime.js, which this archive does not ship.
  ["js/resource-program.d.ts", "web/src/resource-program.d.ts"],
  ["js/host-boundary.js", "web/src/host-boundary.js"],
  ["js/runtime/call-timing.js", "web/src/runtime/call-timing.js"],
  ["js/runtime/cleanup.js", "web/src/runtime/cleanup.js"],
  ["js/runtime/core.js", "web/src/runtime/core.js"],
  ["js/runtime/errors.js", "web/src/runtime/errors.js"],
  ["js/runtime/instance.js", "web/src/runtime/instance.js"],
  ["js/runtime/factory.js", "web/src/runtime/factory.js"],
  ["js/runtime/factory-core.js", "web/src/runtime/factory-core.js"],
  ["js/resources/owned-program.js", "web/src/resources/owned-program.js"],
  ["js/resources/prepared-runtime.js", "web/src/resources/prepared-runtime.js"],
  ["js/resources/descriptor.js", "web/src/resources/descriptor.js"],
  ["js/resources/compatibility.js", "web/src/resources/compatibility.js"],
  ["js/resources/program-exports.js", "web/src/resources/program-exports.js"],
  ["js/runtime/versions.js", "web/src/runtime/versions.js"],
  ["js/runtime/object-core.js", "web/src/runtime/object-core.js"],
  ["js/runtime/primitive-values.js", "web/src/runtime/primitive-values.js"],
  [
    "js/runtime/primitive-value-normalizers.js",
    "web/src/runtime/primitive-value-normalizers.js",
  ],
  ["js/runtime/object-boundary.js", "web/src/runtime/object-boundary.js"],
  ["js/runtime/js-value-support.js", "web/src/runtime/js-value-support.js"],
  ["js/runtime/package-contract.js", "web/src/runtime/package-contract.js"],
  ["js/runtime/object-values.js", "web/src/runtime/object-values.js"],
  ["js/runtime/expr-values.js", "web/src/runtime/expr-values.js"],
  ["js/runtime/native-value-codecs.js", "web/src/runtime/native-value-codecs.js"],
  ["js/runtime/constructor-scratch.js", "web/src/runtime/constructor-scratch.js"],
  ["js/runtime/vir-codec.js", "web/src/runtime/vir-codec.js"],
  ["js/runtime/host-state.js", "web/src/runtime/host-state.js"],
  ["js/runtime/object-abi.js", "web/src/runtime/object-abi.js"],
  ["js/runtime/object-abi-exports.js", "web/src/runtime/object-abi-exports.js"],
  ["js/runtime/interface-effects.js", "web/src/runtime/interface-effects.js"],
  ["js/runtime/interface-manifest.js", "web/src/runtime/interface-manifest.js"],
  ["js/runtime/ir-package.js", "web/src/runtime/ir-package.js"],
  ["js/runtime/module-name.js", "web/src/runtime/module-name.js"],
  ["js/runtime/value-interfaces.js", "web/src/runtime/value-interfaces.js"],
  ["js/runtime/constructor-value-interface.js", "web/src/runtime/constructor-value-interface.js"],
  ["js/runtime/package-targets.js", "web/src/runtime/package-targets.js"],
  [
    "js/host/vir-active-host-bindings.js",
    "web/src/host/vir-active-host-bindings.js",
  ],
  ["js/host/vir-dom-host-bindings.js", "web/src/host/vir-dom-host-bindings.js"],
  [
    "js/host/generated/browser-forwards.js",
    "web/src/host/generated/browser-forwards.js",
  ],
  ["js/host/vir-common-host-bindings.js", "web/src/host/vir-common-host-bindings.js"],
  [
    "js/host/vir-infoview-host-bindings.js",
    "web/src/host/vir-infoview-host-bindings.js",
  ],
  [
    "js/host/vir-infoview-panel-bindings.js",
    "web/src/host/vir-infoview-panel-bindings.js",
  ],
  [
    "js/host/vir-js-collection-bindings.js",
    "web/src/host/vir-js-collection-bindings.js",
  ],
  ["js/host/vir-js-value-bindings.js", "web/src/host/vir-js-value-bindings.js"],
  ["js/react/vir-committed-effect.js", "web/src/react/vir-committed-effect.js"],
  ["js/react/vir-react-root.js", "web/src/react/vir-react-root.js"],
  ["js/react/vir-error-boundary.js", "web/src/react/vir-error-boundary.js"],
];

const SDK_METADATA_ENTRIES = [
  "README.txt",
  "LICENSE",
  "NOTICE",
  "lean-vir-artifact.json",
];

export function sdkPayloads(repositoryRoot, env = process.env) {
  const { leanSourcePath } = resolveLeanSource(repositoryRoot, env);
  return [
    ...leanNoticeNames.map((name) => [
      `lean-${name}`, relative(repositoryRoot, join(leanSourcePath, name)),
    ]),
    ...SDK_PAYLOADS,
  ];
}

export const SDK_JS_MODULES = SDK_PAYLOADS.map(([dest]) => dest)
  .filter((dest) => dest.startsWith("js/") && dest.endsWith(".js"))
  .map((dest) => dest.slice("js/".length));

export function sdkArchiveEntries(root = "lean-vir-sdk") {
  return [
    ...SDK_METADATA_ENTRIES.map((entry) => `${root}/${entry}`),
    ...leanNoticeNames.map((name) => `${root}/lean-${name}`),
    ...SDK_PAYLOADS.map(([dest]) => `${root}/${dest}`),
  ];
}
