module

public import SequentialRules.Lib.Established

@[expose] public section


noncomputable section
open EuclideanJordan
open scoped BigOperators

namespace SequentialRules.Split.Steps.Core

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem rank_one_1 (M : RealModel J 1) (b : J) : b = (M.map b 0 0) • (1 : J) := by
  apply M.injective
  rw [map_smul]
  ext i j
  fin_cases i
  fin_cases j
  simp [M.unit, Matrix.smul_apply]

end SequentialRules.Split.Steps.Core
