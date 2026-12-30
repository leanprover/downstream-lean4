/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

namespace WidgetBodyHelper

@[noinline] private def valueImpl : String := "initial widget text"

@[noinline] public def value : String := valueImpl

end WidgetBodyHelper
