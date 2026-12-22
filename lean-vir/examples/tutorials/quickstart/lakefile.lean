import Lake
open Lake DSL

require lean_vir from git "https://github.com/leanprover/lean-vir.git" @
  "18e93e5d9e06be19e9d2632783af710c03754dc7"

package quickstart

input_dir webSources where
  path := "web"
  text := true

lean_lib QuickstartProgram where
  roots := #[`QuickstartApp.Program]

lean_lib QuickstartResources where
  roots := #[`QuickstartApp.Resources]
  needs := #[`+QuickstartApp.Program:virResourcePack]

@[default_target]
lean_exe publish where
  root := `Main
  needs := #[webSources]
