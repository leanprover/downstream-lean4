/- Copyright (c) 2026 Lean FRO LLC. Released under Apache 2.0 license. -/
module

import Vir

-- Private compiler dependencies may still supply IR for attribute handlers.
-- Their declarations should stay out of the application's environment.
run_cmd do
  let env ← Lean.getEnv
  for name in [`Lean, `Vir.Compiler.HostValidation] do
    if env.header.modules.any (fun m => m.module == name && m.hasData) then
      throwError "importing Vir loads declarations from {name}"

-- Importing the binding umbrella alone must leave the UI helpers opt-in.
open Lean.Vir in
example : True := by
  fail_if_success have _ := @UI.addDismissLayer
  fail_if_success have _ := @UI.React.useDismiss
  fail_if_success have _ := @UI.React.useLeanRef
  trivial
