module

public import SequentialRules.PhysicsDefinitions


@[expose] public section

noncomputable section
open scoped BigOperators
open EuclideanJordan
open scoped ComplexOrder
namespace SequentialRules.Split.Helpers.Core

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem singular_twist_approximation (a : J) (ha : IsEffect a) : ∃ x : ℕ → J,
    (∀ k, IsEffect (x k) ∧ StrictPositive (x k)) ∧ Filter.Tendsto x Filter.atTop (nhds a) := by
  have hc (x : J) : IsSoS (jmulₗ J) x ↔ Positive x := by
    rw [isSoS_iff_exists_sq (jmulₗ_comm (J := J)) jmulₗ_jordan jmulₗ_formallyReal jmulₗ_inner_assoc (1 : J) jmulₗ_one_mul]
    constructor <;> rintro ⟨y, hy⟩ <;> exact ⟨y, hy.symm⟩
  have hscale {r : ℝ} (hr : 0 ≤ r) {x : J} (hx : Positive x) : Positive (r • x) :=
    (hc _).mp (((hc _).mpr hx).smul hr)
  have hadd {x y : J} (hx : Positive x) (hy : Positive y) : Positive (x + y) :=
    (hc _).mp (((hc _).mpr hx).add ((hc _).mpr hy))
  have hone : Positive (1 : J) := ⟨1, EuclideanJordanAlgebra.one_mul 1⟩
  have hmix (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
      IsEffect ((1 - ε) • a + ε • (1 : J)) ∧ StrictPositive ((1 - ε) • a + ε • (1 : J)) := by
    have h0 : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
    have hpos := hscale h0 ha.1
    have hunit := hscale (le_of_lt hε) hone
    have hcomp := hscale h0 ha.2
    refine ⟨⟨hadd hpos hunit, ?_⟩, ⟨ε, hε, ?_⟩⟩
    · change Positive (1 - ((1 - ε) • a + ε • (1 : J)))
      have heq : (1 : J) - ((1 - ε) • a + ε • (1 : J)) = (1 - ε) • ((1 : J) - a) := by
        module
      rw [heq]
      exact hcomp
    · change Positive ((1 - ε) • a + ε • (1 : J) - ε • (1 : J))
      simpa using hpos
  let f : ℝ → J := fun ε => (1 - ε) • a + ε • (1 : J)
  let e : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  refine ⟨fun k => f (e k), ?_, ?_⟩
  · intro k
    have he : 0 < e k := by
      dsimp [e]
      exact one_div_pos.mpr (by positivity)
    have he1 : e k ≤ 1 := by
      dsimp [e]
      apply (div_le_iff₀ (by positivity : 0 < (k : ℝ) + 1)).2
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    simpa [f, e] using hmix (e k) he he1
  · have hf : Continuous f := by
      dsimp [f]
      fun_prop
    have hfa : Filter.Tendsto f (nhds 0) (nhds a) := by
      simpa [f] using (hf.continuousAt (x := (0 : ℝ))).tendsto
    have he : Filter.Tendsto e Filter.atTop (nhds 0) := by
      dsimp [e]
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    change Filter.Tendsto (f ∘ e) Filter.atTop (nhds a)
    exact hfa.comp he

end SequentialRules.Split.Helpers.Core
