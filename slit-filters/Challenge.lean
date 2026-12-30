module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Exact cut-family classification of higher-order coherence in ambient filter systems

Let `V` be any real topological vector space carrying a closed convex state cone `K ⊆ V`
and a Boolean family of positive slit-filter projections `P : Finset (Fin n) → (V →ₗ[ℝ] V)`
satisfying `P ∅ v = 0`, `P univ v = v`, `P S (P T v) = P (S ∩ T) v`, `P S K ⊆ K`, and the
supported-face condition: any `v ∈ K` with `P {i} v = 0` for all `i ∉ S` satisfies `P S v = v`.

Define the Sorkin / Barnum-Lee-Selby inclusion-exclusion coherence operator
`Q_T v = ∑_{S ⊆ T} (-1)^|T \ S| • P S v` and, at scale `r > 1`, the oriented two-block filter
boost `E_S(r) v = v + (r - 1) • P S v + (r⁻¹ - 1) • P Sᶜ v`.

This file states the exact classification of arbitrary finite oriented cut families `F` on any
coherence sector `T ⊆ Fin n` (`|T| ≥ 2`) in arbitrary ambient topological filter systems:
1. **Universal ambient obstruction (single fixed scale, arbitrary dimension, simultaneous
   coherence sectors):** If no strictly positive weight vector `w` on `T` (`∑_{i ∈ T} w i = 1`)
   gives the amplified side at least as much weight as the damped side
   (`∑_{i ∈ T \ S} w i ≤ ∑_{i ∈ T ∩ S} w i`, equivalently `1 / 2 ≤ ∑_{i ∈ T ∩ S} w i`) for
   every splitting cut `S ∈ F` of `T`, then for any fixed `r > 1`, invariance of `K` under
   `E_S(r)` (`S ∈ F`) forces `Q_T v = 0` for all `v ∈ K`.
2. **Exact `r`-independent active-slit ambient converse:** Conversely, whenever such strictly
   positive weights exist, there is a single `(n + 1)`-dimensional ambient filter system on
   `(Fin n → ℝ) × ℝ` with every slit active that is invariant under `E_S(r)` for ALL `S ∈ F`
   and ALL `r > 1`, yet carries `v ∈ K` with `Q_T v ≠ 0`.
3. **Explicit quantum `n × n` real symmetric PSD persistence under ALL `2^n` cuts (`n ≥ 2`):**
   The explicit cone `realSymPsdCone n` of `n × n` real symmetric positive-semidefinite matrices
   with principal-submatrix masks `P S X i j = if i ∈ S ∧ j ∈ S then X i j else 0` is an ambient
   filter system invariant under `E_S(r)` for ALL `S : Finset (Fin n)` and ALL `r > 1`, kills
   every `|T| ≥ 3` coherence, and retains nonzero 2-slit coherence `Q_{i, j} X ≠ 0` on every
   distinct pair `i ≠ j`.
-/

@[expose] public section

namespace AmbientCutClassification

open scoped BigOperators

noncomputable section

/-- An ambient slit-filter system on a real topological vector space `V`: a closed convex
cone `K ⊆ V` with a commuting Boolean family of positive slit projections `P S` satisfying
the supported-face condition. -/
def IsAmbientFilterSystem {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (n : ℕ) (K : Set V) (P : Finset (Fin n) → (V →ₗ[ℝ] V)) : Prop :=
  IsClosed K ∧
  (0 : V) ∈ K ∧
  (∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) ∧
  (∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K) ∧
  (∀ v : V, P ∅ v = 0) ∧
  (∀ v : V, P Finset.univ v = v) ∧
  (∀ S T : Finset (Fin n), ∀ v : V, P S (P T v) = P (S ∩ T) v) ∧
  (∀ S : Finset (Fin n), ∀ v ∈ K, P S v ∈ K) ∧
  (∀ S : Finset (Fin n), ∀ v ∈ K, (∀ i : Fin n, i ∉ S → P {i} v = 0) → P S v = v)

/-- Inclusion-exclusion coherence operator `Q_T v = ∑_{S ⊆ T} (-1)^|T \ S| • P S v`
isolating the `|T|`-slit interference sector supported on `T ⊆ Fin n`. -/
def coherenceProj {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (P : Finset (Fin n) → (V →ₗ[ℝ] V)) (T : Finset (Fin n)) (v : V) : V :=
  ∑ S ∈ T.powerset, ((-1 : ℝ) ^ (T \ S).card) • P S v

/-- Single-scale two-block exponential boost `exp(s (P_S - P_{Sᶜ}))` (`r = e^s > 1`)
acting as `v ↦ v + (r - 1) • P S v + (r⁻¹ - 1) • P Sᶜ v`. -/
def cutExp {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (P : Finset (Fin n) → (V →ₗ[ℝ] V)) (S : Finset (Fin n)) (r : ℝ) (v : V) : V :=
  v + (r - 1) • P S v + (r⁻¹ - 1) • P Sᶜ v

/-- Feasibility of strictly positive normalized weights on `T` giving the amplified side
`T ∩ S` at least as much weight as the damped side `T \ S` (equivalently `≥ 1 / 2`) on every
splitting cut `S ∈ F` of `T`. -/
def HasFeasibleCutWeights {n : ℕ} (T : Finset (Fin n)) (F : Finset (Finset (Fin n))) : Prop :=
  ∃ w : Fin n → ℝ,
    (∀ i ∈ T, 0 < w i) ∧
    (∑ i ∈ T, w i = 1) ∧
    (∀ S ∈ F, (T ∩ S).Nonempty → (T \ S).Nonempty → ∑ i ∈ T \ S, w i ≤ ∑ i ∈ T ∩ S, w i)

/-- The explicit cone of `n × n` real symmetric positive-semidefinite matrices. -/
def realSymPsdCone (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  { X | (∀ i j, X i j = X j i) ∧ ∀ z : Fin n → ℝ, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, z i * X i j * z j }

/-- Exact cut-family classification of coherence sectors in arbitrary ambient topological filter
systems, `r`-independent active-slit converse, and simultaneous two-slit quantum persistence on
`realSymPsdCone n` under all `2^n` two-block filter boosts. -/
theorem ambient_cut_classification :
    (∀ (r : ℝ), 1 < r →
      ∀ (n : ℕ) (T : Finset (Fin n)), 2 ≤ T.card →
        ∀ (F : Finset (Finset (Fin n))), ¬ HasFeasibleCutWeights T F →
          ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
              [ContinuousAdd V] [ContinuousSMul ℝ V]
              (K : Set V) (P : Finset (Fin n) → (V →ₗ[ℝ] V)),
            IsAmbientFilterSystem n K P →
            (∀ S ∈ F, ∀ v ∈ K, cutExp P S r v ∈ K) →
            ∀ v ∈ K, coherenceProj P T v = 0) ∧
    (∀ (n : ℕ) (T : Finset (Fin n)), 2 ≤ T.card →
      ∀ (F : Finset (Finset (Fin n))), HasFeasibleCutWeights T F →
        ∃ (K : Set ((Fin n → ℝ) × ℝ))
          (P : Finset (Fin n) → (((Fin n → ℝ) × ℝ) →ₗ[ℝ] ((Fin n → ℝ) × ℝ))),
          IsAmbientFilterSystem n K P ∧
          (∀ v ∈ K, -v ∈ K → v = 0) ∧
          (∀ z : (Fin n → ℝ) × ℝ, ∃ v ∈ K, ∃ w ∈ K, z = v - w) ∧
          (∀ i : Fin n, ∃ v ∈ K, P {i} v ≠ 0) ∧
          (∀ r : ℝ, 1 < r → ∀ S ∈ F, ∀ v ∈ K, cutExp P S r v ∈ K) ∧
          ∃ v ∈ K, coherenceProj P T v ≠ 0) ∧
    (∀ (n : ℕ), 2 ≤ n →
      ∃ (P : Finset (Fin n) → (Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)),
        (∀ S X i j, P S X i j = if i ∈ S ∧ j ∈ S then X i j else 0) ∧
        IsAmbientFilterSystem n (realSymPsdCone n) P ∧
        (∀ r : ℝ, 1 < r → ∀ S : Finset (Fin n), ∀ X ∈ realSymPsdCone n,
          cutExp P S r X ∈ realSymPsdCone n) ∧
        (∀ T : Finset (Fin n), 3 ≤ T.card → ∀ X ∈ realSymPsdCone n, coherenceProj P T X = 0) ∧
        (∀ i j : Fin n, i ≠ j → ∃ X ∈ realSymPsdCone n, coherenceProj P {i, j} X ≠ 0)) := by
  sorry

end
end AmbientCutClassification
