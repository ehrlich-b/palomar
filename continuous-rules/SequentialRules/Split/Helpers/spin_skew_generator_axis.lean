module

public import SequentialRules.PhysicsDefinitions


@[expose] public section

noncomputable section
open scoped BigOperators
open EuclideanJordan
namespace SequentialRules.Split.Helpers.Core

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem spin_skew_generator_axis {d : ℕ} (B : Vec d →L[ℝ] Vec d) (v : Vec d)
    (hfix : ∀ s : ℝ, NormedSpace.exp (s • B) v = v) : B v = 0 := by
  have hExp : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • B)) B 0 := by
    convert hasDerivAt_exp_smul_const B (0 : ℝ) using 1 <;> try rfl
    rw [show (0 : ℝ) • B = (0 : Vec d →L[ℝ] Vec d) from zero_smul ℝ B,
      NormedSpace.exp_zero, one_mul]
  have hApply := hExp.clm_apply (hasDerivAt_const (c := v) (x := (0 : ℝ)))
  have hConstant : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • B) v) 0 0 := by
    simpa [hfix] using (hasDerivAt_const (c := v) (x := (0 : ℝ)))
  simpa using
    (hExp.clm_apply (hasDerivAt_const (c := v) (x := (0 : ℝ)))).unique hConstant

end SequentialRules.Split.Helpers.Core
