module

/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/

import Solution
import Examples
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Fails if any theorem or helper in `Solution`, `Examples`, `TwoCopies`, or `EuclideanJordan`
uses an axiom besides Lean's three standard ones (`propext`, `Classical.choice`, `Quot.sound`).
Run with `lake env lean AxiomAudit.lean` after `lake build`. -/

open Lean Elab Command in
run_cmd do
  let imports : Array Import := #[{ module := `Solution }, { module := `Examples }]
  let env ← importModules imports {} (loadExts := false)
  for t in [
      `LocalTomography.complex_of_self_composite,
      `LocalTomography.Examples.classical_bit_admits_self_composite,
      `LocalTomography.Examples.qubit_admits_self_composite,
      `LocalTomography.Examples.real_symmetric_two_by_two_dim_count,
      `LocalTomography.Examples.real_symmetric_two_by_two_has_product,
      `LocalTomography.Examples.real_symmetric_two_by_two_no_self_composite] do
    unless env.contains t do throwError m!"{t} is missing"
  let mine := env.constants.toList.filterMap fun (d, _) => do
    let m := env.header.moduleNames[(← env.getModuleIdxFor? d).toNat]!
    if m == `Solution || m == `Examples || (`TwoCopies).isPrefixOf m || (`EuclideanJordan).isPrefixOf m then
      some d
    else none
  let used ← CollectAxioms.handleRequest
    { imports, searchPath := (← searchPathRef.get).toArray, consts := mine.toArray } {}
  let used := used.foldl (fun s a => a.foldl (fun s x => s.insert x) s) ({} : NameSet)
  for a in used.toList do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
      throwError m!"unpermitted axiom: {a}"
  logInfo m!"{mine.length} declarations use only these axioms: {used.toList}"
