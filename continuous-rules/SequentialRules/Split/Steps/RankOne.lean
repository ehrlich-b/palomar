module

public import SequentialRules.Split.Steps.rank_one_1
public import SequentialRules.Split.Steps.rank_one_2
public import SequentialRules.Split.Steps.rank_one_3
public import SequentialRules.Split.Steps.luders_closed_2

@[expose] public section


noncomputable section
open EuclideanJordan
open scoped BigOperators

namespace SequentialRules.Split.Steps.Core

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem _root_.SequentialRules.Split.Steps.rank_one (P : SequentialProduct J) (M : RealModel J 1) : Rigid P := by
  intro a b ha hb
  have h := rank_one_1 M b
  exact (rank_one_2 P a b ha hb _ h).trans
    (rank_one_3 a b ha.1 _ h (luders_closed_2 a ha.1).2).symm

end SequentialRules.Split.Steps.Core

end
