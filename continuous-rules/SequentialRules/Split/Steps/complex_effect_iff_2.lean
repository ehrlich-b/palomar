module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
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

theorem complex_effect_iff_2 {n : ℕ} (M : ComplexModel J n) (x : J) (hx : (M.map x).PosSemidef) : Positive x := by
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
  let A : Matrix (Fin n) (Fin n) ℂ := M.map x
  have hA : A.IsHermitian := hHerm x
  let f := Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
  let D : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (fun i => (Real.sqrt (hA.eigenvalues i) : ℂ))
  let B : Matrix (Fin n) (Fin n) ℂ := f D
  have hD : D.IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [D]
    · simp [D, hij, Ne.symm hij]
  have hB : B.IsHermitian := by
    change star (f D) = f D
    exact (f.map_star' D).symm.trans (congrArg f hD.eq)
  have hDsquare : D * D =
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [D]
      norm_cast
      simpa [pow_two] using Real.sq_sqrt (hx.eigenvalues_nonneg i)
    · simp [D, hij]
  have hBsquare : B * B = A := by
    calc
      B * B = f (D * D) := by
        dsimp [B]
        exact (f.map_mul D D).symm
      _ = f (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))) := by rw [hDsquare]
      _ = A := by
        dsimp [f, A]
        exact hA.spectral_theorem.symm
  obtain ⟨c, hc⟩ := (M.range B).2 (fun i j => hB.apply i j)
  have heq : M.map (c*c) = M.map x := by
    calc
      M.map (c*c) = M.map c * M.map c := hprod c
      _ = B * B := by rw [hc]
      _ = M.map x := hBsquare
  exact ⟨c, M.injective heq⟩

end SequentialRules.Split.Steps.Core
