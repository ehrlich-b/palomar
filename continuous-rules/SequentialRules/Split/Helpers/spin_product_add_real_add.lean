module

public import SequentialRules.PhysicsDefinitions


@[expose] public section

noncomputable section
open scoped BigOperators
open EuclideanJordan
namespace SequentialRules.Split.Helpers.Core

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem spin_product_add_real_add {d : ℕ} (A : AxisField d) (a b c : Spin d) :
    (spinProduct A a (b + c)).1 = (spinProduct A a b).1 + (spinProduct A a c).1 := by
  by_cases h : a.2 = 0
  · simp [spinProduct, h]
  · simp only [spinProduct, if_neg h, Prod.fst_add, Prod.snd_add, inner_add_right]
    ring

end SequentialRules.Split.Helpers.Core
