import Lake
open Lake DSL

require lean_vir from git "https://github.com/leanprover/lean-vir.git" @
  "48ac7937c67276bb4df53a3800ab7cfb1ec170a9"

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
