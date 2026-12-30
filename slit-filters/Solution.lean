module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Real.Lemmas
import AmbientCutClassification.Models

/-!
# Exact cut-family classification of higher-order coherence in ambient filter systems

Proves `AmbientCutClassification.ambient_cut_classification` matching `Challenge.lean`
without importing `Challenge`.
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

private lemma sys_iff_internal {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    {n : ℕ} {K : Set V} {P : Finset (Fin n) → (V →ₗ[ℝ] V)} :
    IsAmbientFilterSystem n K P ↔ Internal.IsAmbientFilterSystem n K P := by
  unfold IsAmbientFilterSystem Internal.IsAmbientFilterSystem
  constructor
  · rintro ⟨h1, h0, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨h1, h0, h2, h3, LinearMap.ext h4, LinearMap.ext h5,
      fun S T => LinearMap.ext (h6 S T), h7, h8⟩
  · rintro ⟨h1, h0, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨h1, h0, h2, h3, fun v => by rw [h4]; rfl, fun v => by rw [h5]; rfl,
      fun S T v => by simpa [LinearMap.comp_apply] using congrArg (fun f : V →ₗ[ℝ] V => f v) (h6 S T),
      h7, h8⟩

private lemma coherenceProj_eq_internal {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (P : Finset (Fin n) → (V →ₗ[ℝ] V)) (T : Finset (Fin n)) (v : V) :
    coherenceProj P T v = Internal.coherenceProj P T v := by
  simp [coherenceProj, Internal.coherenceProj, LinearMap.sum_apply]

private lemma cutExp_eq_internal {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (P : Finset (Fin n) → (V →ₗ[ℝ] V)) (S : Finset (Fin n)) (r : ℝ) (v : V) :
    cutExp P S r v = Internal.cutExp P S r v := by
  simp [cutExp, Internal.cutExp]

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
  refine ⟨?_, ?_, ?_⟩
  · intro r hr n T hT2 F hinfeas V _ _ _ _ _ K P hsys hF v hv
    rw [coherenceProj_eq_internal]
    exact Internal.universal_ambient_cut_obstruction (sys_iff_internal.mp hsys) hr T hT2 F hinfeas
      (fun S hS x hx => by rw [← cutExp_eq_internal]; exact hF S hS x hx) v hv
  · intro n T hT2 F hfeas
    obtain ⟨K, P, hsys, hpointed, hspan, hactive, hinv, v, hv, hne⟩ :=
      Internal.ambient_feasible_power_cone T hT2 F hfeas
    refine ⟨K, P, sys_iff_internal.mpr hsys, hpointed, hspan, hactive,
      fun r hr S hS x hx => by rw [cutExp_eq_internal]; exact hinv r hr S hS x hx,
      v, hv, by rw [coherenceProj_eq_internal]; exact hne⟩
  · intro n hn
    obtain ⟨P, hmask, hsys, hinv, hkill, h2slit⟩ := Internal.quantum_psd_all_cuts_model hn
    refine ⟨P, hmask, sys_iff_internal.mpr hsys,
      fun r hr S X hX => by rw [cutExp_eq_internal]; exact hinv r hr S X hX,
      fun T hT3 X hX => by rw [coherenceProj_eq_internal]; exact hkill T hT3 X hX,
      fun i j hij => by
        obtain ⟨X, hX, hne⟩ := h2slit i j hij
        exact ⟨X, hX, by rw [coherenceProj_eq_internal]; exact hne⟩⟩

end
end AmbientCutClassification
