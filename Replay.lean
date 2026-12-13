import Lean
import Lean.Replay

/-!
# Kernel replay of the built project

Run with `lake env lean --run Replay.lean` after `lake build`. The source
directory selects the files to check. Only external dependencies are loaded
into the initial environment. The replay excludes unsafe code and partial
definitions, including compiler specializations.
-/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let dir : System.FilePath := "SingFoli"
  let build : System.FilePath := ".lake/build/lib/lean"
  let mut files := #[build / "SingFoli.olean"]
  for entry in ← dir.readDir do
    if entry.path.extension == some "lean" then
      files := files.push (build / entry.path.withExtension "olean")
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut imports : Array Import := #[]
  let mut roots := 0
  for file in files do
    let (md, _) ← readModuleData file
    for i in md.imports do
      unless (`SingFoli).isPrefixOf i.module || imports.any (fun j => j.module == i.module) do
        imports := imports.push i
    for c in md.constants do
      if c.isUnsafe || c.isPartial then continue
      if c.isAxiom then throw <| IO.userError s!"Unexpected project axiom {c.name}"
      if c.isTheorem then roots := roots + 1
      constants := constants.insert c.name c
  if roots == 0 then throw <| IO.userError "No project theorems found"
  let env ← importModules imports {}
  IO.println s!"Replaying {roots} theorems among {constants.size} declarations in {files.size} modules"
  let verified ← Lean.Environment.replay constants env
  for (n,_) in constants do
    unless verified.contains n do throw <| IO.userError s!"Missing declaration {n}"
  IO.println "All selected declarations present after kernel replay."
