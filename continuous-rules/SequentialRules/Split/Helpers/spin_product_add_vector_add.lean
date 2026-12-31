module

public import SequentialRules.PhysicsDefinitions


@[expose] public section

noncomputable section
open scoped BigOperators
open EuclideanJordan
namespace SequentialRules.Split.Helpers.Core

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem spin_product_add_vector_add {d : ℕ} (A : AxisField d) (a b c : Spin d) :
    (spinProduct A a (b + c)).2 = (spinProduct A a b).2 + (spinProduct A a c).2 := by
  by_cases hx : a.2 = 0
  · simp [spinProduct, hx]
  · simp [spinProduct, hx, inner_add_right, mul_add, add_smul, smul_add, smul_sub]
    abel

end SequentialRules.Split.Helpers.Core
