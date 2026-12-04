import AlgDB
/-! Equivalent of `lake exe checkdecls`: every name in blueprint/all_decls.txt must exist in the
environment of `AlgDB.All`. Run from the repository root: `lake env lean --run blueprint/CheckDecls.lean` (prints unresolved names, one per line). -/
open Lean in
def main : IO UInt32 := do
  initSearchPath (← Lean.findSysroot)
  let txt ← IO.FS.readFile "blueprint/all_decls.txt"
  let names := (txt.splitOn "\n").filter (· ≠ "")
  let env ← importModules #[{module := `AlgDB.All}] {} 0
  let mut bad := 0
  for n in names do
    unless env.contains n.toName do
      IO.println n
      bad := bad + 1
  IO.eprintln s!"checked {names.length} names, {bad} unresolved"
  return (if bad == 0 then 0 else 1)
