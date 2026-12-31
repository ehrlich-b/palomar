module

public import SequentialRules.Lib.Established

@[expose] public section


noncomputable section
open EuclideanJordan
open scoped BigOperators

namespace SequentialRules.Split.Steps.Core

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem rank_one_3 (a b : J) (ha : Positive a) (r : ℝ) (h : b = r • (1 : J))
       (hunit : Q (sqrt a) 1 = a) : luders a b = r • a := by
  rw [h]
  change Q (sqrt a) (r • 1) = r • a
  calc
    Q (sqrt a) (r • 1) = r • Q (sqrt a) 1 := by
      simp only [Q, mul_smul_comm, smul_sub]
      rw [smul_comm (2 : ℝ) r]
    _ = r • a := congrArg (fun x : J => r • x) hunit

end SequentialRules.Split.Steps.Core
