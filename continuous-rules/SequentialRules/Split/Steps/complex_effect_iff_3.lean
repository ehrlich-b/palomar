module

public import SequentialRules.Lib.Established
public import Mathlib.LinearAlgebra.Matrix.PosDef


@[expose] public section

noncomputable section
open EuclideanJordan
open scoped BigOperators

namespace SequentialRules.Split.Steps.Core

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J]

open scoped ComplexOrder

theorem complex_effect_iff_3 {n : ℕ} (M : ComplexModel J n) (x : J) : M.map (1 - x) = 1 - M.map x := by
  have hunit : M.map (1 : J) = (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    simpa [Matrix.one_apply] using M.unit i j
  rw [map_sub, hunit]

end SequentialRules.Split.Steps.Core
