module

public import SequentialRules.PhysicsDefinitions


@[expose] public section

noncomputable section
open scoped BigOperators
open EuclideanJordan
namespace SequentialRules.Split.Helpers.Core

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem spin_generator_sample_time (K : ℝ) (hK : 0 ≤ K) : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ s * K < Real.pi := by
  have hp : 0 < Real.pi := Real.pi_pos
  have hd : 0 < 2 * (Real.pi + K + 1) := by positivity
  refine ⟨Real.pi / (2 * (Real.pi + K + 1)), ?_, ?_, ?_⟩
  · positivity
  · have hnum : Real.pi < 2 * (Real.pi + K + 1) := by nlinarith
    calc
      Real.pi / (2 * (Real.pi + K + 1)) <
          (2 * (Real.pi + K + 1)) / (2 * (Real.pi + K + 1)) :=
        div_lt_div_of_pos_right hnum hd
      _ = 1 := by field_simp
  · have hKd : K < 2 * (Real.pi + K + 1) := by nlinarith
    have hnum : Real.pi * K < Real.pi * (2 * (Real.pi + K + 1)) :=
      mul_lt_mul_of_pos_left hKd hp
    calc
      (Real.pi / (2 * (Real.pi + K + 1))) * K =
          (Real.pi * K) / (2 * (Real.pi + K + 1)) := by ring
      _ < (Real.pi * (2 * (Real.pi + K + 1))) /
          (2 * (Real.pi + K + 1)) := div_lt_div_of_pos_right hnum hd
      _ = Real.pi := by field_simp

end SequentialRules.Split.Helpers.Core
