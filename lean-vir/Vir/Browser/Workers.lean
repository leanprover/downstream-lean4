/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Vir.Browser.Generated

public section

namespace Lean.Vir.Browser

open scoped Lean.Vir.Js

/-- Native transfer-list elements. The browser validates each value and keeps
its ordinary structured-clone and `DataCloneError` behavior. -/
abbrev TransferList := Lean.Vir.Js.Array Lean.Vir.Js.Any

namespace Worker

/-- Creates a module worker with native default options. -/
@[inline] def createModule (url : @& Lean.Vir.Js.String) : DomM Worker := do
  let options ← js%{ "type" := js#"module" }
  Worker.create url (options := options)

end Worker

end Lean.Vir.Browser
