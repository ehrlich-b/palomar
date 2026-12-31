module

public import SequentialRules.Lib.Established

@[expose] public section


noncomputable section
open EuclideanJordan
namespace SequentialRules.ProofSupply

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]


-- prop:singular.
-- Choose a sequence on the unit-mixing path.
theorem singular_luders_1 (a : J) (ha : IsEffect a) :
    ∃ x : ℕ → J, (∀ n, IsEffect (x n) ∧ StrictPositive (x n)) ∧
      Filter.Tendsto x Filter.atTop (nhds a) := by
  obtain ⟨hgood, hlim⟩ := SequentialRules.strict_effect_density a ha
  refine ⟨fun n => (1 - (1 : ℝ) / ((n : ℝ) + 1)) • a +
    ((1 : ℝ) / ((n : ℝ) + 1)) • (1 : J), ?_, ?_⟩
  · intro n
    refine hgood _ (by positivity) ?_
    apply (div_le_iff₀ (by positivity)).2
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  · simpa [Function.comp_def] using
      hlim.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

end SequentialRules.ProofSupply
