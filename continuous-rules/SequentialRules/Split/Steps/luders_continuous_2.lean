module

public import SequentialRules.Lib.Established

@[expose] public section


noncomputable section
open EuclideanJordan
open scoped BigOperators

namespace SequentialRules.Split.Steps.Core

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem luders_continuous_2 (b : J) : Continuous (fun x : J => Q x b) := by
  have hm : Continuous (fun p : J × J => p.1 * p.2) := by
    have htop : IsModuleTopology ℝ J := isModuleTopologyOfFiniteDimensional
    exact @IsModuleTopology.continuous_bilinear_of_finite_left ℝ _ _ _
      J _ _ _ htop J _ _ _ htop J _ _ _ htop _ (jmulₗ J)
  unfold Q
  fun_prop

end SequentialRules.Split.Steps.Core
