module

/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/

import Solution
import Models
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Fails if any theorem or helper in `Solution`, `Models`, `SequentialRules`, or `EuclideanJordan`
uses an axiom besides Lean's three standard ones (`propext`, `Classical.choice`, `Quot.sound`).
Run with `lake env lean AxiomAudit.lean` after `lake build`. -/

open Lean Elab Command in
run_cmd do
  let imports : Array Import := #[{ module := `Solution }, { module := `Models }]
  let env ← importModules imports {} (loadExts := false)
  for t in [
      `SequentialProducts.block_decomposition,
      `SequentialProducts.matrix_classification,
      `SequentialProducts.spin_factor_classification,
      `SequentialProducts.Models.exists_real_model,
      `SequentialProducts.Models.exists_complex_model,
      `SequentialProducts.Models.exists_quaternion_model,
      `SequentialProducts.Models.exists_albert_model,
      `SequentialProducts.Models.exists_spin_model] do
    unless env.contains t do throwError m!"{t} is missing"
  let mine := env.constants.toList.filterMap fun (d, _) => do
    let m := env.header.moduleNames[(← env.getModuleIdxFor? d).toNat]!
    if m == `Solution || m == `Models || (`SequentialRules).isPrefixOf m || (`EuclideanJordan).isPrefixOf m then
      some d
    else none
  let used ← CollectAxioms.handleRequest
    { imports, searchPath := (← searchPathRef.get).toArray, consts := mine.toArray } {}
  let used := used.foldl (fun s a => a.foldl (fun s x => s.insert x) s) ({} : NameSet)
  for a in used.toList do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
      throwError m!"unpermitted axiom: {a}"
  logInfo m!"{mine.length} declarations use only these axioms: {used.toList}"
