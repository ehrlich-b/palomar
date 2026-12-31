module

public import SequentialRules.Split.Helpers.spin_product_add_real_add
public import SequentialRules.Split.Helpers.spin_product_add_vector_add
public import SequentialRules.Split.Helpers.spin_skew_generator_exponential
public import SequentialRules.Split.Helpers.spin_skew_generator_skew
public import SequentialRules.Split.Helpers.spin_skew_generator_axis
public import SequentialRules.Split.Helpers.spin_generator_reversal_reversed_exp
public import SequentialRules.Split.Helpers.spin_generator_reversal_unique
public import SequentialRules.Spec.SpinNecessityTypes


@[expose] public section

noncomputable section Assembly1
open scoped BigOperators
open EuclideanJordan
namespace SequentialRules.ProofSupply

open SequentialRules.Split.Helpers.Core

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem _root_.SequentialRules.Split.Helpers.spin_product_add {d : ℕ} (A : AxisField d) (a b c : Spin d) :
    spinProduct A a (b + c) = spinProduct A a b + spinProduct A a c := by
  exact Prod.ext (spin_product_add_real_add A a b c) (spin_product_add_vector_add A a b c)

end SequentialRules.ProofSupply

end Assembly1

noncomputable section Assembly2
open scoped BigOperators
open EuclideanJordan
namespace SequentialRules.ProofSupply

open SequentialRules.Split.Helpers.Core

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem _root_.SequentialRules.Split.Helpers.spin_skew_generator {d : ℕ} (v : sphere d) (O : ℝ → (Vec d →L[ℝ] Vec d))
    (hcont : Continuous O) (hzero : O 0 = ContinuousLinearMap.id ℝ (Vec d))
    (hmul : ∀ s t, O (s + t) = (O s).comp (O t))
    (hisom : ∀ s x, ‖O s x‖ = ‖x‖) (hfix : ∀ s, O s v.val = v.val) :
    ∃ B : Vec d →L[ℝ] Vec d, (∀ x y, inner ℝ x (B y) = -inner ℝ (B x) y) ∧
      B v.val = 0 ∧ ∀ s, O s = NormedSpace.exp (s • B) := by
  obtain ⟨B, hB⟩ := spin_skew_generator_exponential O hcont hzero hmul
  refine ⟨B, spin_skew_generator_skew B ?_, spin_skew_generator_axis B v.val ?_, hB⟩
  · intro s x
    rw [← hB s]
    exact hisom s x
  · intro s
    rw [← hB s]
    exact hfix s

end SequentialRules.ProofSupply

end Assembly2

noncomputable section Assembly3
open scoped BigOperators
open EuclideanJordan
open SequentialRules.Spec.SpinNecessity (normalization coneLeft coneTheta frameElement framePath IsGenerator)
namespace SequentialRules.ProofSupply

open SequentialRules.Split.Helpers.Core

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem _root_.SequentialRules.Split.Helpers.spin_generator_reversal (P : SequentialProduct J) {d : ℕ} (M : SpinModel J d)
    (v : sphere d) (B C : Vec d →L[ℝ] Vec d)
    (hB : IsGenerator P M v.val B) (hC : IsGenerator P M (-v.val) C) :
    C = -B := by
  exact spin_generator_reversal_unique B C (spin_generator_reversal_reversed_exp P M v B C hB hC)

end SequentialRules.ProofSupply

end Assembly3
