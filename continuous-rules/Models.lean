module

/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/

public import Solution
import SequentialRules.Selectors.Associative
import SequentialRules.Selectors.Albert
import SequentialRules.Selectors.SpinModel

/-!
# Concrete model inhabitants

Verifies that every matrix and spin model predicate appearing in `Challenge.lean` and
`Solution.lean` is inhabited by a finite-dimensional Euclidean Jordan algebra:
`H_n(ℝ)` (`n ≥ 1`), `H_n(ℂ)` (`n ≥ 1`), `H_n(ℍ)` (`n ≥ 1`), `H_3(𝕆)` (Albert algebra),
and spin factors `V_d = ℝ × ℝ^d` (`d ≥ 2`).
-/

section Helpers
noncomputable section

@[instance_reducible]
private def fromLibEJA {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    (h : EuclideanJordan.EuclideanJordanAlgebra J) :
    SequentialProducts.EuclideanJordanAlgebra J where
  toMul := h.toMul
  toOne := h.toOne
  mul_comm := h.mul_comm
  add_mul := h.add_mul
  smul_mul := h.smul_mul
  one_mul := h.one_mul
  jordan := h.jordan
  inner_assoc := h.inner_assoc

private def fromObject (A : SequentialRules.Object) : SequentialProducts.Block where
  V := A.V
  normed := A.normed
  inner := A.inner
  jordan := fromLibEJA A.jordan
  finite := A.finite

private def fromMatrixModel {A : SequentialRules.Object} {K : Type} [AddCommGroup K] [Module ℝ K]
    {mul : K → K → K} {conj : K → K} {one : K} {n : ℕ}
    (M : SequentialRules.MatrixModel A.V K mul conj one n) :
    @SequentialProducts.MatrixModel (fromObject A).V K _ _ (fromObject A).jordan _ _
      mul conj one n where
  map := M.map
  injective := M.injective
  range := M.range
  unit := M.unit
  product := M.product

private def fromSpinModel {A : SequentialRules.Object} {d : ℕ}
    (M : SequentialRules.SpinModel A.V d) :
    @SequentialProducts.SpinModel (fromObject A).V _ _ (fromObject A).jordan d where
  equiv := M.equiv
  unit := M.unit
  mul := M.mul

end
end Helpers

@[expose] public section

namespace SequentialProducts.Models

theorem exists_real_model {n : ℕ} (hn : 0 < n) :
    ∃ B : Block, Nonempty (RealModel B.V n) := by
  obtain ⟨A, _, ⟨M⟩⟩ := SequentialRules.Selectors.real_model hn
  exact ⟨fromObject A, ⟨fromMatrixModel M⟩⟩

theorem exists_complex_model {n : ℕ} (hn : 0 < n) :
    ∃ B : Block, Nonempty (ComplexModel B.V n) := by
  obtain ⟨A, _, ⟨M⟩⟩ := SequentialRules.Selectors.complex_model hn
  exact ⟨fromObject A, ⟨fromMatrixModel M⟩⟩

theorem exists_quaternion_model {n : ℕ} (hn : 0 < n) :
    ∃ B : Block, Nonempty (QuaternionModel B.V n) := by
  obtain ⟨A, _, ⟨M⟩⟩ := SequentialRules.Selectors.quaternion_model hn
  exact ⟨fromObject A, ⟨fromMatrixModel M⟩⟩

theorem exists_albert_model :
    ∃ B : Block, Nonempty (AlbertModel B.V) := by
  obtain ⟨A, _, ⟨M⟩⟩ := SequentialRules.Selectors.albert_model
  exact ⟨fromObject A, ⟨fromMatrixModel M⟩⟩

theorem exists_spin_model {d : ℕ} (hd : 2 ≤ d) :
    ∃ B : Block, Nonempty (SpinModel B.V d) := by
  obtain ⟨A, _, ⟨M⟩⟩ := SequentialRules.Selectors.spin_model hd
  exact ⟨fromObject A, ⟨fromSpinModel M⟩⟩

end SequentialProducts.Models
