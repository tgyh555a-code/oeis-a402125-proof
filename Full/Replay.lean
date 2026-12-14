import Lean

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let names : List Name := [
    `Pile, `Clock, `Tail, `Energy,
    `Profile, `Threshold, `Asymptotic, `Rigidity,
    `Scaling, `Convergence, `AgeDeck]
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
  let targets : List Name := [
    `Age.valid, `Age.reads, `Age.time_iff, `Age.compose,
    `Age.tail, `Age.Lid, `Age.transfer, `Age.mass_limit,
    `Age.b_hasSum, `Age.normalized_unique, `Age.somos_step, `Age.somos_below,
    `Age.somos_critical, `Age.somos_above, `Age.somos_unique, `Age.Curves.identify,
    `Age.scale_curves, `Age.frequency_limit, `Age.distinct_eq, `Age.A402125,
    `Age.empirical_sum, `Age.error_sum, `Age.distribution_limit, `Age.reading_time_limit,
    `Age.rest_asymptotic, `Age.weight_asymptotic]
  for name in targets do
    unless !base.contains name && checked.contains name do
      throw <| IO.userError s!"Kernel replay failed for {name}"
  let safe := decls.toList.filter fun (_, ci) => !ci.isUnsafe && !ci.isPartial
  IO.println s!"Kernel replay passed for {safe.length} declarations in {names.length} local modules ({targets.length} targets)."
