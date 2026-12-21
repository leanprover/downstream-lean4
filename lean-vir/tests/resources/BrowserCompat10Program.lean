/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Vir.Browser
public meta import Vir.Attributes

public section

namespace Vir.Resources.Test.Compat10

open Lean.Vir Lean.Vir.Browser

-- Keep this import in the test fixture so the compatibility-10 bundle exercises
-- the provider contract that existed before containment moved to DOMNode.
@[vir_js "browser.element.contains"]
private opaque containsOld (parent : @& Js.Object) (child : @& Js.Nullable Js.Object) :
    DomM Bool

@[vir_export]
def contains (parent : @& Js.Object) (child : @& Js.Nullable Js.Object) : DomM Bool :=
  containsOld parent child

end Vir.Resources.Test.Compat10
