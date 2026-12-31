module

public import SequentialRules.Lib.Established

@[expose] public section


noncomputable section
open EuclideanJordan
open scoped BigOperators

namespace SequentialRules.Split.Steps.Core

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem rank_one_2 (P : SequentialProduct J) (a b : J) (ha : IsEffect a) (hb : IsEffect b)
       (r : ℝ) (h : b = r • (1 : J)) : P.sp a b = r • a := by
  obtain ⟨hext, _, _⟩ := linear_extension P a ha
  have h1 : IsEffect (1 : J) :=
    ⟨⟨1, EuclideanJordanAlgebra.one_mul (1 : J)⟩, ⟨0, by simp⟩⟩
  rw [← hext b hb, h, map_smul, hext 1 h1, (zero_unit P a b ha hb).2.2.1]

end SequentialRules.Split.Steps.Core
