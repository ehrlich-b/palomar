module

public import SequentialRules.Split.Steps.complex_effect_iff_1
public import SequentialRules.Split.Steps.complex_effect_iff_2
public import SequentialRules.Split.Steps.complex_effect_iff_3


@[expose] public section

noncomputable section
open EuclideanJordan
open scoped BigOperators

namespace SequentialRules.Split.Steps.Core

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J]

open scoped ComplexOrder

theorem _root_.SequentialRules.Split.Steps.complex_effect_iff {n : ℕ} (M : ComplexModel J n) (a : J) :
    IsEffect a ↔ (M.map a).PosSemidef ∧ (1 - M.map a).PosSemidef := by
  change (Positive a ∧ Positive (1 - a)) ↔ _
  constructor
  · rintro ⟨ha, hc⟩
    refine ⟨complex_effect_iff_1 M a ha, ?_⟩
    rw [← complex_effect_iff_3 M a]
    exact complex_effect_iff_1 M _ hc
  · rintro ⟨ha, hc⟩
    refine ⟨complex_effect_iff_2 M a ha, complex_effect_iff_2 M (1 - a) ?_⟩
    rwa [complex_effect_iff_3 M a]

end SequentialRules.Split.Steps.Core
