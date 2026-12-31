module

public import SequentialRules.PhysicsDefinitions


@[expose] public section

noncomputable section
open scoped BigOperators
open EuclideanJordan
open scoped ContinuousMap
namespace SequentialRules.Split.Helpers.Core

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem qubit_classification_transport (M : SpinModel J 3) (A B : AxisField 3) (h : FieldEq A B) :
    ∀ a b : J, spinOn M A a b = spinOn M B a b := by
  intro a b
  -- Bound the distance in `J` by the distance in spin coordinates.
  let T := M.equiv.toContinuousLinearEquiv.symm.toContinuousLinearMap
  refine dist_le_zero.mp ((T.dist_le_opNorm (spinProduct A (M.equiv a) (M.equiv b))
    (spinProduct B (M.equiv a) (M.equiv b))).trans_eq ?_)
  by_cases ha : (M.equiv a).2 = 0
  · simp only [spinProduct, if_pos ha, dist_self, mul_zero]
  · have hu : ‖‖(M.equiv a).2‖⁻¹ • (M.equiv a).2‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
    simp only [spinProduct, spinRotation, h _ hu, dist_self, mul_zero]

end SequentialRules.Split.Helpers.Core
