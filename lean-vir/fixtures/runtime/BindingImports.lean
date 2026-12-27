/- Copyright (c) 2026 Lean FRO LLC. Released under Apache 2.0 license. -/
module

import Vir

-- Importing the binding umbrella alone must leave the UI helpers opt-in.
open Lean.Vir in
example : True := by
  fail_if_success have _ := @UI.addDismissLayer
  fail_if_success have _ := @UI.React.useDismiss
  fail_if_success have _ := @UI.React.useLeanRef
  trivial
