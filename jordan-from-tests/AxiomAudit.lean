/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

import Solution
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Fails if anything in the library or in `Solution.lean` uses an axiom besides Lean's three standard
ones. Run it with `lake env lean AxiomAudit.lean` after `lake build`.

It loads the proofs of all imported files itself. In a file with a `module` header `#print axioms`
doesn't always see them, and then lists the private Mathlib theorem `dist_nonneg'` as an axiom. -/

open Lean Elab Command in
run_cmd do
  let imports : Array Import := #[{ module := `Solution }, { module := `SequentialJordan }]
  let env ← importModules imports {} (loadExts := false)
  for t in [`NormalSEA.order_representation, `NormalSEA.representation,
      `NormalSEA.compressible_and_quadratic] do
    unless env.contains t do throwError m!"{t} is missing"
  let mine := env.constants.toList.filterMap fun (d, _) => do
    let m := env.header.moduleNames[(← env.getModuleIdxFor? d).toNat]!
    if m == `Solution || (`SequentialJordan).isPrefixOf m then some d else none
  let used ← CollectAxioms.handleRequest
    { imports, searchPath := (← searchPathRef.get).toArray, consts := mine.toArray } {}
  let used := used.foldl (fun s a => a.foldl (fun s x => s.insert x) s) ({} : NameSet)
  for a in used.toList do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
      throwError m!"unpermitted axiom: {a}"
  logInfo m!"{mine.length} declarations use only these axioms: {used.toList}"
