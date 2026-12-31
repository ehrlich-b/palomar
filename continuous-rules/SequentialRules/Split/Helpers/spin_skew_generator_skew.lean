module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Basic
public import SequentialRules.PhysicsDefinitions


@[expose] public section

noncomputable section
open scoped BigOperators
open EuclideanJordan
namespace SequentialRules.Split.Helpers.Core

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem spin_skew_generator_skew {d : ℕ} (B : Vec d →L[ℝ] Vec d)
    (hisom : ∀ s : ℝ, ∀ x, ‖NormedSpace.exp (s • B) x‖ = ‖x‖) :
    ∀ x y, inner ℝ x (B y) = -inner ℝ (B x) y := by
  have hdiag : ∀ z : Vec d, inner ℝ z (B z) = 0 := by
    intro z
    have hzsmul : (0 : ℝ) • B = 0 := Module.zero_smul (R := ℝ) B
    have hexp0 : NormedSpace.exp ((0 : ℝ) • B) = (1 : Vec d →L[ℝ] Vec d) := by
      rw [hzsmul, NormedSpace.exp_zero]
    have hderiv : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • B) z) (B z) 0 := by
      have h := (hasDerivAt_exp_smul_const B (0 : ℝ)).clm_apply
        (hasDerivAt_const (c := z) (x := (0 : ℝ)))
      simpa [hexp0, ContinuousLinearMap.mul_apply'] using h
    have hconst : HasDerivAt (fun s : ℝ => ‖NormedSpace.exp (s • B) z‖ ^ 2) 0 0 := by
      have heq : (fun s : ℝ => ‖NormedSpace.exp (s • B) z‖ ^ 2) = fun _ => ‖z‖ ^ 2 := by
        funext s
        rw [hisom s z]
      rw [heq]
      exact hasDerivAt_const (0 : ℝ) (‖z‖ ^ 2)
    have hzero := (hderiv.norm_sq).unique hconst
    have h : 2 * inner ℝ z (B z) = 0 := by simpa [hexp0] using hzero
    nlinarith
  intro x y
  have hxy := hdiag (x + y)
  have hx := hdiag x
  have hy := hdiag y
  simp only [map_add, inner_add_left, inner_add_right] at hxy
  rw [hx, hy] at hxy
  rw [real_inner_comm (B x) y] at hxy
  nlinarith [hxy]

end SequentialRules.Split.Helpers.Core
