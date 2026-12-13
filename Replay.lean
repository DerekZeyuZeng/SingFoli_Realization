import Lean
import Lean.Replay

/-!
# Kernel replay of the built project

Run with `lake env lean --run Replay.lean` after `lake build`. The source
directory selects the files to check. Only external dependencies are loaded
into the initial environment. The replay excludes unsafe code and partial
definitions, including compiler specializations.

We replay modules in import order and carry their checked kernel environment
forward. Each module gets a fresh elaborator name index. This matters when
different modules generate private equation lemmas with the same short name.
Lean also permits identical public theorem signatures to occur in more than
one module. We check their signatures as the importer does and submit each
additional proof to the kernel under a fresh name.
-/

open Lean

private def forReplay (env : Environment) (mod : Name) (c : ConstantInfo) :
    IO ConstantInfo := do
  let some prev := env.toKernelEnv.find? c.name | return c
  let .thmInfo a := prev | throw (IO.userError s!"Duplicate declaration {c.name}")
  let .thmInfo b := c | throw (IO.userError s!"Duplicate declaration {c.name}")
  unless a.name == b.name && a.type == b.type && a.levelParams == b.levelParams &&
      a.all == b.all do
    throw <| IO.userError s!"Conflicting signatures for {c.name}"
  let fresh := `ReplayCopy ++ mod ++ b.name
  return .thmInfo { b with name := fresh, all := [fresh] }

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let dir : System.FilePath := "SingFoli"
  let build : System.FilePath := ".lake/build/lib/lean"
  let mut files := #[ (`SingFoli, build / "SingFoli.olean") ]
  for entry in ← dir.readDir do
    if entry.path.extension == some "lean" then
      let some stem := entry.path.fileStem | throw (IO.userError "Invalid module filename")
      files := files.push (Name.str `SingFoli stem, build / entry.path.withExtension "olean")
  let mut pending : Array (Name × ModuleData) := #[]
  let mut imports : Array Import := #[]
  for (name, file) in files do
    let (md, _) ← readModuleData file
    pending := pending.push (name, md)
    for i in md.imports do
      unless (`SingFoli).isPrefixOf i.module || imports.any (fun j => j.module == i.module) do
        imports := imports.push i
  let mut env ← importModules imports {}
  let mut seen : NameSet := {}
  let mut total := 0
  let mut roots := 0
  while !pending.isEmpty do
    let mut next := #[]
    for (name, md) in pending do
      if md.imports.any (fun i => (`SingFoli).isPrefixOf i.module && !seen.contains i.module) then
        next := next.push (name, md)
        continue
      let mut constants : Std.HashMap Name ConstantInfo := {}
      for c in md.constants do
        if c.isUnsafe || c.isPartial then continue
        if c.isAxiom then throw <| IO.userError s!"Unexpected project axiom {c.name}"
        if c.isTheorem then roots := roots + 1
        let item ← forReplay env name c
        if constants.contains item.name then throw <| IO.userError s!"Duplicate in {name}"
        constants := constants.insert item.name item
      let checked ← Lean.Environment.replay constants env
      env := Lean.Environment.ofKernelEnv checked.toKernelEnv
      for (n,_) in constants do
        unless env.toKernelEnv.constants.contains n do throw <| IO.userError s!"Missing declaration {n}"
      seen := seen.insert name
      total := total + constants.size
    if next.size == pending.size then throw <| IO.userError "Missing or cyclic project imports"
    pending := next
  if roots == 0 then throw <| IO.userError "No project theorems found"
  IO.println s!"Replayed {roots} theorems among {total} declarations in {files.size} modules."
