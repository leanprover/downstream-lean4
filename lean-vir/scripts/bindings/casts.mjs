/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

// Derive a Boolean predicate per branded view. Js.Cast.ofPredicate reuses
// the input handle so the candidate never crosses the host result boundary.

function leanViewName(generation, view) {
  const mapping = generation.resources?.[view];
  return typeof mapping === "object" ? mapping.lean : view;
}

// The group whose upstream roots declare the view, and the one target pattern
// of that group named after the view, such as `browser.svgSvgElement.*`.
function castTarget(config, view) {
  const roots = config.roots.filter((root) => root.upstream?.roots?.includes(view));
  if (roots.length !== 1) {
    throw new Error(`brand ${view} must belong to exactly one API group, found ${roots.length}`);
  }
  const [root] = roots;
  const prefixes = (root.targets ?? [])
    .filter((pattern) => pattern.endsWith(".*"))
    .map((pattern) => pattern.slice(0, -2))
    .filter((prefix) => prefix.slice(prefix.lastIndexOf(".") + 1).toLowerCase() === view.toLowerCase());
  if (prefixes.length !== 1) {
    throw new Error(`brand ${view} needs exactly one target pattern named after it in group ${root.id}`);
  }
  return { group: root.id, target: `${prefixes[0]}.hasBrand` };
}

export function castProtocols(config, generation) {
  const brands = generation.views?.brands ?? {};
  return Object.entries(brands).map(([view, brand]) => {
    const { group, target } = castTarget(config, view);
    const lean = leanViewName(generation, view);
    const owners = brand.anyOf ?? [view];
    const where = brand.anyOf === undefined
      ? `the native \`${view}.${brand.getter}\` getter`
      : `the native \`${brand.getter}\` getter of ${owners.map((owner) => `\`${owner}\``).join(", ")}`;
    return {
      id: target,
      group,
      target,
      lean: `${generation.namespace}.${lean}.hasBrand`,
      visibility: "private",
      marker: "vir_js",
      reason: `Checks whether ${where} accepts the value, including values from other realms.`,
      upstreamRelation: { kind: "vir-owned" },
      effect: structuredClone(generation.abiProfile.effect),
      arguments: [{ name: "value", type: { lean: "Lean.Vir.Js.Any", representation: "js-resource" } }],
      result: { type: { lean: "Bool", representation: "immediate" } },
      access: { kind: "brand", brands: owners.map((owner) => ({ owner, getter: brand.getter })) },
      cast: { view: lean, expected: view },
    };
  });
}
