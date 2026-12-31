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

theorem complex_effect_iff_1 {n : ℕ} (M : ComplexModel J n) (x : J) (hx : Positive x) : (M.map x).PosSemidef := by
  have hHerm (x : J) : (M.map x).IsHermitian := by
    ext i j
    exact (M.range (M.map x)).1 ⟨x, rfl⟩ i j
  have hprod (x : J) : M.map (x*x) = M.map x * M.map x := by
    have hm := M.product x x
    change M.map (x*x) = (1/2 : ℝ) •
      (M.map x * M.map x + M.map x * M.map x) at hm
    calc
      M.map (x*x) = (1/2 : ℝ) •
          (M.map x * M.map x + M.map x * M.map x) := hm
      _ = M.map x * M.map x := by
        rw [← two_smul ℝ (M.map x * M.map x), smul_smul]
        norm_num
  rcases hx with ⟨y, rfl⟩
  have hps : (M.map y * M.map y).PosSemidef := by
    have hstar : (M.map y).conjTranspose = M.map y := hHerm y
    simpa only [hstar] using Matrix.posSemidef_conjTranspose_mul_self (M.map y)
  simpa only [hprod y] using hps

end SequentialRules.Split.Steps.Core
