import Lean

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let names : List Name := [`Pile, `Clock, `Tail, `Energy]
  let mut datas := []
  for name in names do
    let (data, _) ← readModuleData (← findOLean name)
    datas := data :: datas
  let dataList := datas.reverse
  let imports := (dataList.flatMap fun data => data.imports.toList).filter
    fun item => !names.contains item.module
  let base ← importModules imports.toArray {} 0
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for data in dataList do
    for ci in data.constants do
      if ci.isAxiom && !ci.isUnsafe then
        throw <| IO.userError s!"Unexpected axiom {ci.name}"
      decls := decls.insert ci.name ci
  let checked ← base.replay decls
  let targets : List Name := [`Age.valid, `Age.reads, `Age.time_iff,
    `Age.compose, `Age.tail, `Age.Lid, `Age.transfer]
  for name in targets do
    unless !base.contains name && checked.contains name do
      throw <| IO.userError s!"Kernel replay failed for {name}"
  let safe := decls.toList.filter fun (_, ci) => !ci.isUnsafe && !ci.isPartial
  IO.println s!"Kernel replay passed for {safe.length} declarations in Pile, Clock, Tail and Energy."
