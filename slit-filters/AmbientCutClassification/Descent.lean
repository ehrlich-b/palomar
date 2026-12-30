module

/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/

public import AmbientCutClassification.Farkas
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Two-stage spectral descent and exact ambient cut-family obstruction

Proves Clause 1 of `AmbientCutClassification.ambient_cut_classification`:
in any real topological vector space `V` carrying an ambient slit-filter system `(K, P)`
invariant under `cutExp P S r` (`r > 1`) for all `S ∈ F`, if no strictly positive normalized
weight vector on `T` (`2 ≤ |T|`) dominates `1 / 2` on every splitting cut `S ∈ F` of `T`,
then `coherenceProj P T v = 0` for every `v ∈ K`.

Crucially, for general non-singleton cut families, an intermediate coherence sector `U ⊊ T`
(`3 ≤ |U| < |T|`) can have strictly positive combined exponent `totExp U > 0` even when every
singleton has `totExp {i} ≤ 0` and `totExp T = 0`. A two-stage spectral descent resolves this:
1. Strong induction downward on the maximum positive exponent `B` rescales `M^k (P T v)` by
   `(r ^ (-B))^k`, converging in the closed cone `K` to a limit killed by every singleton `P {i}`;
   the supported-face axiom at `S = ∅` forces the limit to `0`, annihilating every `totExp U > 0`.
2. Unrescaled iteration `M^k (P T v)` then converges in `K` to a limit killed by `P {i0}` for
   the strict Farkas witness `i0 ∈ T`, and the supported-face axiom at `S = T.erase i0` kills
   `coherenceProj P T v`.
-/

@[expose] public section

namespace AmbientCutClassification.Internal

open Finset Filter
open scoped BigOperators Topology

noncomputable section

/-- Internal copy of `IsAmbientFilterSystem` (decoupled from `Challenge.lean`). -/
def IsAmbientFilterSystem {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (n : ℕ) (K : Set V) (P : Finset (Fin n) → (V →ₗ[ℝ] V)) : Prop :=
  IsClosed K ∧
  (0 : V) ∈ K ∧
  (∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) ∧
  (∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K) ∧
  P ∅ = 0 ∧
  P Finset.univ = LinearMap.id ∧
  (∀ S T : Finset (Fin n), (P S).comp (P T) = P (S ∩ T)) ∧
  (∀ S : Finset (Fin n), ∀ v ∈ K, P S v ∈ K) ∧
  (∀ S : Finset (Fin n), ∀ v ∈ K, (∀ i : Fin n, i ∉ S → P {i} v = 0) → P S v = v)

/-- Internal copy of `coherenceProj`. -/
def coherenceProj {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (P : Finset (Fin n) → (V →ₗ[ℝ] V)) (T : Finset (Fin n)) : V →ₗ[ℝ] V :=
  ∑ S ∈ T.powerset, ((-1 : ℝ) ^ (T \ S).card) • P S

/-- Internal copy of `cutExp`. -/
def cutExp {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (P : Finset (Fin n) → (V →ₗ[ℝ] V)) (S : Finset (Fin n)) (r : ℝ) : V →ₗ[ℝ] V :=
  LinearMap.id + (r - 1) • P S + (r⁻¹ - 1) • P Sᶜ

/-- Internal copy of `HasFeasibleCutWeights`. -/
def HasFeasibleCutWeights {n : ℕ} (T : Finset (Fin n)) (F : Finset (Finset (Fin n))) : Prop :=
  ∃ w : Fin n → ℝ,
    (∀ i ∈ T, 0 < w i) ∧
    (∑ i ∈ T, w i = 1) ∧
    (∀ S ∈ F, (T ∩ S).Nonempty → (T \ S).Nonempty → ∑ i ∈ T \ S, w i ≤ ∑ i ∈ T ∩ S, w i)

/-! ## 1. Boolean Möbius inversion and coherence projector algebra -/

lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (D : Finset α) :
    ∑ R ∈ D.powerset, (-1 : ℝ) ^ R.card = if D = ∅ then 1 else 0 := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
      rw [Finset.powerset_insert, sum_union]
      · have himg : ∑ R ∈ s.powerset.image (insert a), (-1 : ℝ) ^ R.card =
            -∑ R ∈ s.powerset, (-1 : ℝ) ^ R.card := by
          rw [sum_image]
          · rw [← sum_neg_distrib]
            refine sum_congr rfl fun R hR => ?_
            have haR : a ∉ R := fun h => has (mem_powerset.mp hR h)
            rw [card_insert_of_notMem haR, pow_succ]
            ring
          · intro R1 hR1 R2 hR2 heq
            have h1 : a ∉ R1 := fun h => has (mem_powerset.mp hR1 h)
            have h2 : a ∉ R2 := fun h => has (mem_powerset.mp hR2 h)
            have h := congrArg (fun t => t.erase a) heq
            simpa [erase_insert h1, erase_insert h2] using h
        rw [himg, add_neg_cancel]
        simp
      · rw [Finset.disjoint_left]
        intro R hR1 hR2
        rcases mem_image.mp hR2 with ⟨R', _, rfl⟩
        exact has (mem_powerset.mp hR1 (mem_insert_self a R'))

private lemma sum_smul' {ι M : Type*} [AddCommGroup M] [Module ℝ M]
    (s : Finset ι) (f : ι → ℝ) (x : M) :
    (∑ i ∈ s, f i) • x = ∑ i ∈ s, f i • x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => rw [sum_insert hat, sum_insert hat, add_smul, ih]

lemma sum_coherenceProj_eq_P {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (P : Finset (Fin n) → (V →ₗ[ℝ] V)) (U : Finset (Fin n)) :
    ∑ T ∈ U.powerset, coherenceProj P T = P U := by
  unfold coherenceProj
  have hswap : ∑ T ∈ U.powerset, ∑ S ∈ T.powerset, ((-1 : ℝ) ^ (T \ S).card) • P S =
      ∑ S ∈ U.powerset, (∑ T ∈ U.powerset.filter (fun T => S ⊆ T), (-1 : ℝ) ^ (T \ S).card) • P S := by
    have h1 : ∀ T ∈ U.powerset,
        ∑ S ∈ T.powerset, ((-1 : ℝ) ^ (T \ S).card) • P S =
        ∑ S ∈ U.powerset, if S ⊆ T then ((-1 : ℝ) ^ (T \ S).card) • P S else 0 := by
      intro T hT
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext S
      simp only [mem_powerset, mem_filter]
      exact ⟨fun h => ⟨h.trans (mem_powerset.mp hT), h⟩, fun h => h.2⟩
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun S _ => ?_
    rw [← sum_filter, sum_smul']
  rw [hswap]
  have hcoeff (S : Finset (Fin n)) (hS : S ∈ U.powerset) :
      ∑ T ∈ U.powerset.filter (fun T => S ⊆ T), (-1 : ℝ) ^ (T \ S).card =
        if S = U then 1 else 0 := by
    have hSU : S ⊆ U := mem_powerset.mp hS
    have hbij : ∑ T ∈ U.powerset.filter (fun T => S ⊆ T), (-1 : ℝ) ^ (T \ S).card =
        ∑ R ∈ (U \ S).powerset, (-1 : ℝ) ^ R.card := by
      refine sum_bij (fun T _ => T \ S) ?_ ?_ ?_ ?_
      · intro T hT
        rw [mem_powerset]
        exact sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hT).1) (Subset.refl S)
      · intro T1 hT1 T2 hT2 heq
        have h1 : S ⊆ T1 := (mem_filter.mp hT1).2
        have h2 : S ⊆ T2 := (mem_filter.mp hT2).2
        rw [← sdiff_union_of_subset h1, ← sdiff_union_of_subset h2, heq]
      · intro R hR
        refine ⟨R ∪ S, ?_, ?_⟩
        · rw [mem_filter, mem_powerset]
          exact ⟨union_subset ((mem_powerset.mp hR).trans sdiff_subset) hSU, subset_union_right⟩
        · have hdisj : Disjoint R S :=
            Disjoint.mono_left (mem_powerset.mp hR) disjoint_sdiff_self_left
          exact union_sdiff_cancel_right hdisj
      · intro _ _; rfl
    rw [hbij, sum_powerset_neg_one_pow]
    have hiff : U \ S = ∅ ↔ S = U := by
      rw [sdiff_eq_empty_iff_subset]
      exact ⟨fun h => Subset.antisymm hSU h, fun h => h ▸ Subset.refl U⟩
    by_cases h : S = U
    · simp [h]
    · simp [h, mt hiff.mp h]
  have hrew : ∑ S ∈ U.powerset,
        (∑ T ∈ U.powerset.filter (fun T => S ⊆ T), (-1 : ℝ) ^ (T \ S).card) • P S =
      ∑ S ∈ U.powerset, if S = U then P S else 0 := by
    refine sum_congr rfl fun S hS => ?_
    rw [hcoeff S hS]
    split_ifs <;> simp
  rw [hrew, sum_ite_eq']
  simp

lemma lm_comp_sum {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*}
    (s : Finset ι) (f : V →ₗ[ℝ] V) (g : ι → V →ₗ[ℝ] V) :
    f.comp (∑ i ∈ s, g i) = ∑ i ∈ s, f.comp (g i) := by
  ext v; simp [LinearMap.sum_apply, map_sum]

lemma lm_sum_comp {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*}
    (s : Finset ι) (g : ι → V →ₗ[ℝ] V) (f : V →ₗ[ℝ] V) :
    (∑ i ∈ s, g i).comp f = ∑ i ∈ s, (g i).comp f := by
  ext v; simp [LinearMap.sum_apply]

lemma P_comp_coherenceProj {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    {P : Finset (Fin n) → (V →ₗ[ℝ] V)}
    (hinter : ∀ S T : Finset (Fin n), (P S).comp (P T) = P (S ∩ T))
    (S T : Finset (Fin n)) :
    (P S).comp (coherenceProj P T) = if T ⊆ S then coherenceProj P T else 0 := by
  unfold coherenceProj
  rw [lm_comp_sum]
  have hterm (U : Finset (Fin n)) :
      (P S).comp (((-1 : ℝ) ^ (T \ U).card) • P U) = ((-1 : ℝ) ^ (T \ U).card) • P (S ∩ U) := by
    rw [LinearMap.comp_smul, hinter S U]
  simp_rw [hterm]
  by_cases hTS : T ⊆ S
  · simp only [hTS, ite_true]
    refine sum_congr rfl fun U hU => ?_
    have hUS : U ⊆ S := (mem_powerset.mp hU).trans hTS
    rw [inter_eq_right.mpr hUS]
  · simp only [hTS, ite_false]
    rw [Finset.not_subset] at hTS
    obtain ⟨i, hiT, hiS⟩ := hTS
    have hsplit : T.powerset = (T.erase i).powerset ∪ (T.erase i).powerset.image (insert i) := by
      rw [← Finset.powerset_insert, insert_erase hiT]
    have hdisj : Disjoint (T.erase i).powerset ((T.erase i).powerset.image (insert i)) := by
      rw [Finset.disjoint_left]
      intro U hU1 hU2
      rcases mem_image.mp hU2 with ⟨U', _, rfl⟩
      exact notMem_erase i T (mem_powerset.mp hU1 (mem_insert_self i U'))
    rw [hsplit, sum_union hdisj]
    have himg : ∑ U ∈ (T.erase i).powerset.image (insert i),
          ((-1 : ℝ) ^ (T \ U).card) • P (S ∩ U) =
        -∑ U ∈ (T.erase i).powerset, ((-1 : ℝ) ^ (T \ U).card) • P (S ∩ U) := by
      rw [sum_image]
      · rw [← sum_neg_distrib]
        refine sum_congr rfl fun U hU => ?_
        have hiU : i ∉ U := fun h => notMem_erase i T (mem_powerset.mp hU h)
        have hinter_eq : S ∩ insert i U = S ∩ U := by
          ext x
          simp only [mem_inter, mem_insert]
          constructor
          · rintro ⟨hxS, rfl | hxU⟩
            · exact absurd hxS hiS
            · exact ⟨hxS, hxU⟩
          · rintro ⟨hxS, hxU⟩; exact ⟨hxS, Or.inr hxU⟩
        have hdiff : T \ U = insert i (T \ insert i U) := by
          ext x
          by_cases hx : x = i
          · subst hx; simp [hiT, hiU]
          · simp [hx]
        have hinot : i ∉ T \ insert i U := by simp
        rw [hinter_eq, hdiff, card_insert_of_notMem hinot, pow_succ]
        rw [show (-1 : ℝ) ^ (T \ insert i U).card * -1 = -((-1 : ℝ) ^ (T \ insert i U).card) by ring]
        rw [neg_smul, neg_neg]
      · intro U1 hU1 U2 hU2 heq
        have h1 : i ∉ U1 := fun h => notMem_erase i T (mem_powerset.mp hU1 h)
        have h2 : i ∉ U2 := fun h => notMem_erase i T (mem_powerset.mp hU2 h)
        have h := congrArg (fun t => t.erase i) heq
        simpa [erase_insert h1, erase_insert h2] using h
    rw [himg, add_neg_cancel]

lemma coherenceProj_comp_P {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    {P : Finset (Fin n) → (V →ₗ[ℝ] V)}
    (hinter : ∀ S T : Finset (Fin n), (P S).comp (P T) = P (S ∩ T))
    (T S : Finset (Fin n)) :
    (coherenceProj P T).comp (P S) = if T ⊆ S then coherenceProj P T else 0 := by
  have hcomm : (coherenceProj P T).comp (P S) = (P S).comp (coherenceProj P T) := by
    unfold coherenceProj
    rw [lm_sum_comp, lm_comp_sum]
    refine sum_congr rfl fun U _ => ?_
    rw [LinearMap.smul_comp, LinearMap.comp_smul, hinter U S, hinter S U, inter_comm]
  rw [hcomm, P_comp_coherenceProj hinter]

lemma coherenceProj_comp_coherenceProj {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    {P : Finset (Fin n) → (V →ₗ[ℝ] V)}
    (hinter : ∀ S T : Finset (Fin n), (P S).comp (P T) = P (S ∩ T))
    (T1 T2 : Finset (Fin n)) :
    (coherenceProj P T1).comp (coherenceProj P T2) =
      if T1 = T2 then coherenceProj P T1 else 0 := by
  have hleft : (coherenceProj P T1).comp (coherenceProj P T2) =
      ∑ S ∈ T1.powerset, (((-1 : ℝ) ^ (T1 \ S).card) • P S).comp (coherenceProj P T2) := by
    change (∑ S ∈ T1.powerset, ((-1 : ℝ) ^ (T1 \ S).card) • P S).comp (coherenceProj P T2) = _
    exact lm_sum_comp T1.powerset (fun S => ((-1 : ℝ) ^ (T1 \ S).card) • P S) (coherenceProj P T2)
  rw [hleft]
  have hterm (S : Finset (Fin n)) :
      (((-1 : ℝ) ^ (T1 \ S).card) • P S).comp (coherenceProj P T2) =
        if T2 ⊆ S then ((-1 : ℝ) ^ (T1 \ S).card) • coherenceProj P T2 else 0 := by
    rw [LinearMap.smul_comp, P_comp_coherenceProj hinter]
    split_ifs
    · rfl
    · simp
  rw [sum_congr rfl fun S _ => hterm S]
  rw [← sum_filter, ← sum_smul']
  by_cases h21 : T2 ⊆ T1
  · have hbij : ∑ S ∈ T1.powerset.filter (fun S => T2 ⊆ S), (-1 : ℝ) ^ (T1 \ S).card =
        ∑ R ∈ (T1 \ T2).powerset, (-1 : ℝ) ^ R.card := by
      refine sum_bij (fun S _ => T1 \ S) ?_ ?_ ?_ ?_
      · intro S hS
        rw [mem_powerset]
        exact sdiff_subset_sdiff (Subset.refl T1) (mem_filter.mp hS).2
      · intro S1 hS1 S2 hS2 heq
        have h1 : S1 ⊆ T1 := mem_powerset.mp (mem_filter.mp hS1).1
        have h2 : S2 ⊆ T1 := mem_powerset.mp (mem_filter.mp hS2).1
        rw [← Finset.sdiff_sdiff_eq_self h1, ← Finset.sdiff_sdiff_eq_self h2, heq]
      · intro R hR
        have hRT1 : R ⊆ T1 := (mem_powerset.mp hR).trans sdiff_subset
        have hdisj : Disjoint R T2 :=
          Disjoint.mono_left (mem_powerset.mp hR) disjoint_sdiff_self_left
        refine ⟨T1 \ R, ?_, ?_⟩
        · rw [mem_filter, mem_powerset]
          exact ⟨sdiff_subset, subset_sdiff.mpr ⟨h21, hdisj.symm⟩⟩
        · exact Finset.sdiff_sdiff_eq_self hRT1
      · intro _ _; rfl
    rw [hbij, sum_powerset_neg_one_pow]
    have hiff : T1 \ T2 = ∅ ↔ T1 = T2 := by
      rw [sdiff_eq_empty_iff_subset]
      exact ⟨fun h => Subset.antisymm h h21, fun h => h ▸ Subset.refl T2⟩
    by_cases h : T1 = T2
    · subst h; simp
    · simp [h, mt hiff.mp h]
  · have hempty : T1.powerset.filter (fun S => T2 ⊆ S) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro S hS
      exact h21 ((mem_filter.mp hS).2.trans (mem_powerset.mp (mem_filter.mp hS).1))
    have hne : T1 ≠ T2 := fun h => h21 (h ▸ Subset.refl T2)
    simp [hempty, hne]

/-! ## 2. Exact eigenvalues of arbitrary oriented two-block boosts `cutExp P S r` -/

/-- Integer scaling exponent of `cutExp P S r` on nonempty coherence sector `U`:
`+1` if `U ⊆ S`, `-1` if `U ⊆ Sᶜ`, and `0` if `U` straddles `S`. -/
def cutSign {n : ℕ} (S U : Finset (Fin n)) : ℤ :=
  if U ⊆ S then 1 else if U ⊆ Sᶜ then -1 else 0

lemma cutSign_le_one {n : ℕ} (S U : Finset (Fin n)) : cutSign S U ≤ 1 := by
  unfold cutSign; split_ifs <;> omega

lemma cutSign_singleton {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    cutSign S {i} = if i ∈ S then 1 else -1 := by
  unfold cutSign
  by_cases hi : i ∈ S
  · simp [hi]
  · have hsubc : ({i} : Finset (Fin n)) ⊆ Sᶜ := by simp [hi]
    simp [hi, hsubc]

lemma cutSign_splitting {n : ℕ} {S T : Finset (Fin n)}
    (h1 : (T ∩ S).Nonempty) (h2 : (T \ S).Nonempty) :
    cutSign S T = 0 := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  have hnot1 : ¬ T ⊆ S := fun h => (mem_sdiff.mp hb).2 (h (mem_sdiff.mp hb).1)
  have hnot2 : ¬ T ⊆ Sᶜ := fun h => mem_compl.mp (h (mem_inter.mp ha).1) (mem_inter.mp ha).2
  simp [cutSign, hnot1, hnot2]

lemma cutExp_comp_coherenceProj {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    {P : Finset (Fin n) → (V →ₗ[ℝ] V)}
    (hempty : P ∅ = 0)
    (hinter : ∀ S T : Finset (Fin n), (P S).comp (P T) = P (S ∩ T))
    (S : Finset (Fin n)) (r : ℝ) (U : Finset (Fin n)) :
    (cutExp P S r).comp (coherenceProj P U) = (r ^ cutSign S U) • coherenceProj P U := by
  by_cases hU0 : U = ∅
  · subst hU0
    have hQ0 : coherenceProj P (∅ : Finset (Fin n)) = 0 := by
      simp [coherenceProj, hempty]
    simp [hQ0]
  · have hUne : U.Nonempty := Finset.ne_empty_iff_nonempty.mp hU0
    unfold cutExp cutSign
    rw [LinearMap.add_comp, LinearMap.add_comp, LinearMap.id_comp,
      LinearMap.smul_comp, LinearMap.smul_comp,
      P_comp_coherenceProj hinter, P_comp_coherenceProj hinter]
    by_cases hUS : U ⊆ S
    · have hnotc : ¬ U ⊆ Sᶜ := by
        intro hUc
        obtain ⟨x, hx⟩ := hUne
        exact mem_compl.mp (hUc hx) (hUS hx)
      simp only [hUS, hnotc, ite_true, ite_false, smul_zero, add_zero, zpow_one]
      ext v
      simp only [LinearMap.add_apply, LinearMap.smul_apply]
      have h1 : coherenceProj P U v + (r - 1) • coherenceProj P U v =
          (1 + (r - 1)) • coherenceProj P U v := by rw [add_smul, one_smul]
      rw [h1]; congr 1; ring
    · by_cases hUc : U ⊆ Sᶜ
      · simp only [hUS, hUc, ite_false, ite_true, smul_zero, add_zero, zpow_neg_one]
        ext v
        simp only [LinearMap.add_apply, LinearMap.smul_apply]
        have h1 : coherenceProj P U v + (r⁻¹ - 1) • coherenceProj P U v =
            (1 + (r⁻¹ - 1)) • coherenceProj P U v := by rw [add_smul, one_smul]
        rw [h1]; congr 1; ring
      · simp [hUS, hUc]

/-- Composite positive linear operator `∏_{(S, c) ∈ L} cutExp(P, S, r)^c`. -/
def prodCutExp {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (P : Finset (Fin n) → (V →ₗ[ℝ] V)) (r : ℝ) :
    List (Finset (Fin n) × ℕ) → (V →ₗ[ℝ] V)
  | [] => LinearMap.id
  | (S, c) :: rest => ((cutExp P S r) ^ c).comp (prodCutExp P r rest)

/-- Total integer scaling exponent `∑_{(S, c) ∈ L} c * cutSign S U`. -/
def listExp {n : ℕ} : List (Finset (Fin n) × ℕ) → Finset (Fin n) → ℤ
  | [], _ => 0
  | (S, c) :: rest, U => (c : ℤ) * cutSign S U + listExp rest U

lemma listExp_le_sum {n : ℕ} (L : List (Finset (Fin n) × ℕ)) (U : Finset (Fin n)) :
    listExp L U ≤ ((L.map Prod.snd).sum : ℤ) := by
  induction L with
  | nil => simp [listExp]
  | cons hd tl ih =>
      rcases hd with ⟨S, c⟩
      simp only [listExp, List.map_cons, List.sum_cons, Nat.cast_add]
      have h1 : (c : ℤ) * cutSign S U ≤ (c : ℤ) := by
        have hc := cutSign_le_one S U
        nlinarith [Nat.cast_nonneg (α := ℤ) c]
      linarith

lemma prodCutExp_mem {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    {K : Set V} {P : Finset (Fin n) → (V →ₗ[ℝ] V)} {r : ℝ}
    (L : List (Finset (Fin n) × ℕ))
    (hL : ∀ p ∈ L, ∀ v ∈ K, cutExp P p.1 r v ∈ K) :
    ∀ v ∈ K, prodCutExp P r L v ∈ K := by
  induction L with
  | nil => intro v hv; exact hv
  | cons hd tl ih =>
      rcases hd with ⟨S, c⟩
      intro v hv
      have htl : prodCutExp P r tl v ∈ K :=
        ih (fun p hp => hL p (List.mem_cons_of_mem _ hp)) v hv
      have hS : ∀ x ∈ K, cutExp P S r x ∈ K := hL (S, c) (List.mem_cons_self ..)
      have hpow : ∀ k : ℕ, ∀ x ∈ K, ((cutExp P S r) ^ k) x ∈ K := by
        intro k
        induction k with
        | zero => intro x hx; simpa using hx
        | succ k ihk =>
            intro x hx
            rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
            exact hS _ (ihk x hx)
      exact hpow c _ htl

lemma prodCutExp_comp_coherenceProj {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    {P : Finset (Fin n) → (V →ₗ[ℝ] V)}
    (hempty : P ∅ = 0)
    (hinter : ∀ S T : Finset (Fin n), (P S).comp (P T) = P (S ∩ T))
    {r : ℝ} (hr : 0 < r) (L : List (Finset (Fin n) × ℕ)) (U : Finset (Fin n)) :
    (prodCutExp P r L).comp (coherenceProj P U) =
      (r ^ listExp L U) • coherenceProj P U := by
  induction L with
  | nil => simp [prodCutExp, listExp]
  | cons hd tl ih =>
      rcases hd with ⟨S, c⟩
      simp only [prodCutExp, listExp]
      rw [LinearMap.comp_assoc, ih, LinearMap.comp_smul]
      have hpow (k : ℕ) :
          ((cutExp P S r) ^ k).comp (coherenceProj P U) =
            (r ^ ((k : ℤ) * cutSign S U)) • coherenceProj P U := by
        induction k with
        | zero => simp [Module.End.one_eq_id]
        | succ k ihk =>
            rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_assoc, ihk,
              LinearMap.comp_smul, cutExp_comp_coherenceProj hempty hinter S r U,
              smul_smul, Nat.cast_succ, add_mul, one_mul, zpow_add₀ hr.ne', mul_comm]
      rw [hpow c, smul_smul, zpow_add₀ hr.ne', mul_comm]

/-! ## 3. Two-stage spectral descent and exact Clause 1 obstruction -/

/-- **Two-stage spectral descent:** Given any `K`-preserving composite cut operator `M`
diagonalized on `coherenceProj P U` with integer exponents `totExp U` bounded above by `B : ℕ`,
if `totExp T = 0`, `totExp {i} ≤ 0` for all `i ∈ T`, and `totExp {i0} < 0` for some `i0 ∈ T`,
then `coherenceProj P T v = 0` for every `v ∈ K`. -/
lemma spectral_descent_kill {n : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℝ V]
    {K : Set V} {P : Finset (Fin n) → (V →ₗ[ℝ] V)}
    (hsys : IsAmbientFilterSystem n K P)
    {r : ℝ} (hr : 1 < r)
    (T : Finset (Fin n)) (M : V →ₗ[ℝ] V) (totExp : Finset (Fin n) → ℤ) (B : ℕ)
    (hM_inv : ∀ x ∈ K, M x ∈ K)
    (hM_diag : ∀ U : Finset (Fin n), M.comp (coherenceProj P U) = (r ^ totExp U) • coherenceProj P U)
    (hB : ∀ U : Finset (Fin n), totExp U ≤ (B : ℤ))
    (hT0 : totExp T = 0)
    (hsing_le : ∀ i ∈ T, totExp {i} ≤ 0)
    (i0 : Fin n) (hi0T : i0 ∈ T) (hi0_lt : totExp {i0} < 0)
    (v : V) (hv : v ∈ K) :
    coherenceProj P T v = 0 := by
  obtain ⟨hclosed, _, _, hsmul, hempty, _, hinter, hPmem, hface⟩ := hsys
  have hr0 : 0 < r := by linarith
  let vT : V := P T v
  have hvT_mem : vT ∈ K := hPmem T v hv
  have hQ_vT_eq (U : Finset (Fin n)) (hU : U ⊆ T) :
      coherenceProj P U vT = coherenceProj P U v := by
    dsimp only [vT]
    have hcomp := congrArg (fun f : V →ₗ[ℝ] V => f v) (coherenceProj_comp_P hinter U T)
    simpa [hU] using hcomp
  have hvT_decomp : vT = ∑ U ∈ T.powerset, coherenceProj P U vT := by
    have h1 := congrArg (fun f : V →ₗ[ℝ] V => f vT) (sum_coherenceProj_eq_P P T)
    have hPT_vT : P T vT = vT := by
      dsimp only [vT]
      have hcomp := congrArg (fun f : V →ₗ[ℝ] V => f v) (hinter T T)
      simpa [inter_self] using hcomp
    rw [hPT_vT, LinearMap.sum_apply] at h1
    exact h1.symm
  have hMk_mem (k : ℕ) : (M ^ k) vT ∈ K := by
    induction k with
    | zero => simpa using hvT_mem
    | succ k ih =>
        rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
        exact hM_inv _ ih
  have hMk_on (k : ℕ) (U : Finset (Fin n)) :
      (M ^ k) (coherenceProj P U vT) = ((r ^ totExp U) ^ k) • coherenceProj P U vT := by
    have hcomp : (M ^ k).comp (coherenceProj P U) = ((r ^ totExp U) ^ k) • coherenceProj P U := by
      induction k with
      | zero => rw [pow_zero, Module.End.one_eq_id, LinearMap.id_comp, pow_zero, one_smul]
      | succ k ih =>
          rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_assoc, ih,
            LinearMap.comp_smul, hM_diag, smul_smul, pow_succ', mul_comm]
    have h := congrArg (fun f : V →ₗ[ℝ] V => f vT) hcomp
    simpa using h
  have hMk_expand (k : ℕ) :
      (M ^ k) vT = ∑ U ∈ T.powerset, ((r ^ totExp U) ^ k) • coherenceProj P U vT := by
    conv_lhs => rw [hvT_decomp]
    rw [map_sum]
    exact sum_congr rfl fun U _ => hMk_on k U
  -- Helper: limit of finite sum of scalar multiples
  have hsum_tendsto (s : Finset (Finset (Fin n))) (c : Finset (Fin n) → ℕ → ℝ)
      (limc : Finset (Fin n) → ℝ) (x : Finset (Fin n) → V)
      (h : ∀ U ∈ s, Tendsto (fun k => c U k • x U) atTop (𝓝 (limc U • x U))) :
      Tendsto (fun k => ∑ U ∈ s, c U k • x U) atTop (𝓝 (∑ U ∈ s, limc U • x U)) := by
    induction s using Finset.induction_on with
    | empty => simpa using tendsto_const_nhds
    | insert a t hat ih =>
        simp_rw [Finset.sum_insert hat]
        exact (h a (mem_insert_self a t)).add (ih fun U hU => h U (mem_insert_of_mem hU))
  -- STAGE 1: Strong induction killing ALL intermediate sectors `U ⊆ T` with `0 < totExp U`!
  have hkill_pos : ∀ (m : ℕ),
      (∀ U ∈ T.powerset, coherenceProj P U vT ≠ 0 → totExp U ≤ (m : ℤ)) →
      ∀ U ∈ T.powerset, (0 : ℤ) < totExp U → coherenceProj P U vT = 0 := by
    intro m
    induction m with
    | zero =>
        intro hbound U hU hpos
        by_contra hne
        have := hbound U hU hne
        omega
    | succ m ih =>
        intro hbound
        let wM : V := ∑ U ∈ T.powerset,
          (if totExp U = (m + 1 : ℤ) then (1 : ℝ) else 0) • coherenceProj P U vT
        have hrescaled (k : ℕ) :
            ((r ^ (-(m + 1 : ℤ))) ^ k) • (M ^ k) vT =
              ∑ U ∈ T.powerset, ((r ^ (totExp U - (m + 1 : ℤ))) ^ k) • coherenceProj P U vT := by
          rw [hMk_expand k, smul_sum]
          refine sum_congr rfl fun U _ => ?_
          rw [smul_smul, ← mul_pow, ← zpow_add₀ hr0.ne']
          congr 3
          ring
        have hlimM : Tendsto (fun k : ℕ => ((r ^ (-(m + 1 : ℤ))) ^ k) • (M ^ k) vT) atTop (𝓝 wM) := by
          simp_rw [hrescaled]
          refine hsum_tendsto T.powerset _ _ _ fun U hU => ?_
          by_cases hU0 : coherenceProj P U vT = 0
          · simp [hU0]; exact tendsto_const_nhds
          · have hle := hbound U hU hU0
            by_cases heq : totExp U = (m + 1 : ℤ)
            · simp only [heq, sub_self, zpow_zero, one_pow, ite_true]
              exact tendsto_const_nhds
            · have hlt : totExp U - (m + 1 : ℤ) < 0 := by omega
              simp only [heq, ite_false]
              have hbase_nn : 0 ≤ r ^ (totExp U - (m + 1 : ℤ)) := zpow_nonneg hr0.le _
              have hbase_lt1 : r ^ (totExp U - (m + 1 : ℤ)) < 1 := zpow_lt_one_of_neg₀ hr hlt
              have h0lim : Tendsto (fun k : ℕ => (r ^ (totExp U - (m + 1 : ℤ))) ^ k) atTop (𝓝 0) :=
                tendsto_pow_atTop_nhds_zero_of_lt_one hbase_nn hbase_lt1
              exact h0lim.smul_const (coherenceProj P U vT)
        have hwM_mem : wM ∈ K :=
          hclosed.mem_of_tendsto hlimM (Eventually.of_forall fun k =>
            hsmul _ (pow_nonneg (zpow_nonneg hr0.le _) k) _ (hMk_mem k))
        -- Every singleton `P {i}` annihilates `wM` (since `totExp {i} ≤ 0 < m + 1`)!
        have hwM_sing : ∀ i : Fin n, i ∉ (∅ : Finset (Fin n)) → P {i} wM = 0 := by
          intro i _
          dsimp only [wM]
          rw [map_sum]
          refine sum_eq_zero fun U hU => ?_
          rw [map_smul]
          split_ifs with htop
          · rw [one_smul]
            have hPU := congrArg (fun f : V →ₗ[ℝ] V => f vT) (P_comp_coherenceProj hinter {i} U)
            simp only [LinearMap.comp_apply] at hPU
            rw [hPU]
            split_ifs with hsub
            · rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
              · simp [coherenceProj, hempty]
              · have hiT : i ∈ T := mem_powerset.mp hU (mem_singleton_self i)
                have hle := hsing_le i hiT
                omega
            · rfl
          · simp
        have hwM_zero : wM = 0 := by
          have h1 := hface ∅ wM hwM_mem hwM_sing
          rw [hempty] at h1
          exact h1.symm
        have hkill_top (U : Finset (Fin n)) (hU : U ∈ T.powerset) (htop : totExp U = (m + 1 : ℤ)) :
            coherenceProj P U vT = 0 := by
          have h1 := congrArg (fun x => coherenceProj P U x) hwM_zero
          rw [map_zero] at h1
          have hcalc : coherenceProj P U wM = coherenceProj P U vT := by
            dsimp only [wM]
            rw [map_sum]
            have hterm (W : Finset (Fin n)) :
                coherenceProj P U
                  ((if totExp W = (m + 1 : ℤ) then (1 : ℝ) else 0) • coherenceProj P W vT) =
                  if W = U then coherenceProj P U vT else 0 := by
              rw [map_smul]
              have hcomp := congrArg (fun f : V →ₗ[ℝ] V => f vT)
                (coherenceProj_comp_coherenceProj hinter U W)
              simp only [LinearMap.comp_apply] at hcomp
              rw [hcomp]
              by_cases hWU : W = U
              · subst hWU; simp [htop]
              · simp [hWU, Ne.symm hWU]
            simp_rw [hterm]
            rw [sum_ite_eq']
            simp [hU]
          rw [hcalc] at h1
          exact h1
        exact ih fun U hU hne => by
          have hle := hbound U hU hne
          have hnot_top : totExp U ≠ (m + 1 : ℤ) := fun h => hne (hkill_top U hU h)
          omega
  have hall_nonpos (U : Finset (Fin n)) (hU : U ∈ T.powerset) (hne : coherenceProj P U vT ≠ 0) :
      totExp U ≤ 0 := by
    by_contra hgt
    have hpos : (0 : ℤ) < totExp U := by omega
    exact hne (hkill_pos B (fun W _ _ => hB W) U hU hpos)
  -- STAGE 2: Unrescaled convergence `M^k vT → w` with `P (T.erase i0) w = w` kills `Q_T v`!
  let w : V := ∑ U ∈ T.powerset,
    (if totExp U = 0 then (1 : ℝ) else 0) • coherenceProj P U vT
  have hlim : Tendsto (fun k : ℕ => (M ^ k) vT) atTop (𝓝 w) := by
    simp_rw [hMk_expand]
    refine hsum_tendsto T.powerset _ _ _ fun U hU => ?_
    by_cases hU0 : coherenceProj P U vT = 0
    · simp [hU0]; exact tendsto_const_nhds
    · have hle := hall_nonpos U hU hU0
      by_cases h0 : totExp U = 0
      · simp only [h0, zpow_zero, one_pow, ite_true]
        exact tendsto_const_nhds
      · have hlt : totExp U < 0 := lt_of_le_of_ne hle h0
        simp only [h0, ite_false]
        have hbase_nn : 0 ≤ r ^ totExp U := zpow_nonneg hr0.le _
        have hbase_lt1 : r ^ totExp U < 1 := zpow_lt_one_of_neg₀ hr hlt
        have h0lim : Tendsto (fun k : ℕ => (r ^ totExp U) ^ k) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one hbase_nn hbase_lt1
        exact h0lim.smul_const (coherenceProj P U vT)
  have hw_mem : w ∈ K := hclosed.mem_of_tendsto hlim (Eventually.of_forall hMk_mem)
  have hw_supp : ∀ c : Fin n, c ∉ T.erase i0 → P {c} w = 0 := by
    intro c hc
    dsimp only [w]
    rw [map_sum]
    refine sum_eq_zero fun U hU => ?_
    rw [map_smul]
    split_ifs with h0
    · rw [one_smul]
      have hPU := congrArg (fun f : V →ₗ[ℝ] V => f vT) (P_comp_coherenceProj hinter {c} U)
      simp only [LinearMap.comp_apply] at hPU
      rw [hPU]
      split_ifs with hsub
      · rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
        · simp [coherenceProj, hempty]
        · have hcT : c ∈ T := mem_powerset.mp hU (mem_singleton_self c)
          have hci0 : c = i0 := by
            by_contra hne
            exact hc (mem_erase.mpr ⟨hne, hcT⟩)
          subst hci0
          omega
      · rfl
    · simp
  have hP_erase_w : P (T.erase i0) w = w := hface (T.erase i0) w hw_mem hw_supp
  have hLHS : coherenceProj P T (P (T.erase i0) w) = 0 := by
    have hnot : ¬ T ⊆ T.erase i0 := fun h => notMem_erase i0 T (h hi0T)
    have hcomp := congrArg (fun f : V →ₗ[ℝ] V => f w) (coherenceProj_comp_P hinter T (T.erase i0))
    simpa [hnot] using hcomp
  have hRHS : coherenceProj P T w = coherenceProj P T v := by
    rw [← hQ_vT_eq T (Subset.refl T)]
    dsimp only [w]
    rw [map_sum]
    have hterm (U : Finset (Fin n)) :
        coherenceProj P T ((if totExp U = 0 then (1 : ℝ) else 0) • coherenceProj P U vT) =
          if U = T then coherenceProj P T vT else 0 := by
      rw [map_smul]
      have hcomp := congrArg (fun f : V →ₗ[ℝ] V => f vT)
        (coherenceProj_comp_coherenceProj hinter T U)
      simp only [LinearMap.comp_apply] at hcomp
      rw [hcomp]
      by_cases hUT : U = T
      · subst hUT; simp [hT0]
      · simp [hUT, Ne.symm hUT]
    simp_rw [hterm]
    rw [sum_ite_eq']
    simp
  rw [hP_erase_w, hRHS] at hLHS
  exact hLHS

/-- **Main Theorem Part 1:** Exact universal obstruction for arbitrary finite oriented cut
families `F` on any sector `T` (`2 ≤ T.card`) in any ambient topological filter system. -/
theorem universal_ambient_cut_obstruction {n : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℝ V]
    {K : Set V} {P : Finset (Fin n) → (V →ₗ[ℝ] V)}
    (hsys : IsAmbientFilterSystem n K P)
    {r : ℝ} (hr : 1 < r)
    (T : Finset (Fin n)) (hT2 : 2 ≤ T.card)
    (F : Finset (Finset (Fin n))) (hinfeas : ¬ HasFeasibleCutWeights T F)
    (hF : ∀ S ∈ F, ∀ v ∈ K, cutExp P S r v ∈ K)
    (v : V) (hv : v ∈ K) :
    coherenceProj P T v = 0 := by
  classical
  have hr0 : 0 < r := by linarith
  let FT : Finset (Finset (Fin n)) :=
    F.filter (fun S => (T ∩ S).Nonempty ∧ (T \ S).Nonempty)
  let eT : T ≃ Fin T.card := T.equivFin
  let eF : FT ≃ Fin FT.card := FT.equivFin
  let cuts : Fin FT.card → Finset (Fin T.card) := fun j =>
    Finset.univ.filter (fun idx : Fin T.card => (eT.symm idx).1 ∈ (eF.symm j).1)
  rcases cut_matrix_alternative (by omega : 1 ≤ T.card) cuts with
    ⟨w', hw'_pos, hw'_sum, hw'_cuts⟩ | ⟨mult, hmult_le, idx0, hmult_lt⟩
  · -- Feasible positive weights contradict `hinfeas`!
    exfalso
    apply hinfeas
    let w : Fin n → ℝ := fun i => if hi : i ∈ T then w' (eT ⟨i, hi⟩) else 0
    have hw_sum : ∑ i ∈ T, w i = 1 := by
      have hbij : ∑ i ∈ T, w i = ∑ idx : Fin T.card, w' idx := by
        refine sum_bij (fun i hi => eT ⟨i, hi⟩) (fun _ _ => mem_univ _) ?_ ?_ ?_
        · intro i1 hi1 i2 hi2 h
          exact congrArg Subtype.val (eT.injective h)
        · intro idx _
          exact ⟨(eT.symm idx).1, (eT.symm idx).2, by simp⟩
        · intro i hi; simp [w, hi]
      rw [hbij, hw'_sum]
    refine ⟨w, fun i hi => by simp [w, hi, hw'_pos], hw_sum, ?_⟩
    intro S hSF h1 h2
    have hSFT : S ∈ FT := mem_filter.mpr ⟨hSF, h1, h2⟩
    let j : Fin FT.card := eF ⟨S, hSFT⟩
    have hbij : ∑ i ∈ T ∩ S, w i = ∑ idx ∈ cuts j, w' idx := by
      refine sum_bij (fun i hi => eT ⟨i, (mem_inter.mp hi).1⟩) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [cuts, mem_filter, mem_univ, true_and, j, Equiv.symm_apply_apply]
        exact (mem_inter.mp hi).2
      · intro i1 hi1 i2 hi2 h
        exact congrArg Subtype.val (eT.injective h)
      · intro idx hidx
        simp only [cuts, mem_filter, mem_univ, true_and, j, Equiv.symm_apply_apply] at hidx
        exact ⟨(eT.symm idx).1, mem_inter.mpr ⟨(eT.symm idx).2, hidx⟩, by simp⟩
      · intro i hi
        have hiT : i ∈ T := (mem_inter.mp hi).1
        simp [w, hiT]
    have hge : (1 / 2 : ℝ) ≤ ∑ i ∈ T ∩ S, w i := by rw [hbij]; exact hw'_cuts j
    have hpart : (∑ i ∈ T ∩ S, w i) + (∑ i ∈ T \ S, w i) = 1 := by
      have hunion : T ∩ S ∪ T \ S = T := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      rw [← sum_union disjoint_inf_sdiff, hunion, hw_sum]
    linarith
  · -- Integer contraction certificate `mult` feeds directly into two-stage spectral descent!
    let L : List (Finset (Fin n) × ℕ) :=
      (List.finRange FT.card).map (fun j => ((eF.symm j).1, mult j))
    let M : V →ₗ[ℝ] V := prodCutExp P r L
    have hL_inv : ∀ p ∈ L, ∀ x ∈ K, cutExp P p.1 r x ∈ K := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨j, _, rfl⟩
      exact hF _ (mem_filter.mp (eF.symm j).2).1
    have hlistExp_eq (U : Finset (Fin n)) :
        listExp L U = ∑ j : Fin FT.card, (mult j : ℤ) * cutSign (eF.symm j).1 U := by
      have haux (l : List (Fin FT.card)) :
          listExp (l.map (fun j => ((eF.symm j).1, mult j))) U =
            (l.map (fun j => (mult j : ℤ) * cutSign (eF.symm j).1 U)).sum := by
        induction l with
        | nil => simp [listExp]
        | cons hd tl ih => simp [listExp, ih]
      dsimp only [L]
      rw [haux, ← Fin.sum_univ_def]
    have hT0 : listExp L T = 0 := by
      rw [hlistExp_eq T]
      refine sum_eq_zero fun j _ => ?_
      have hsplit := (mem_filter.mp (eF.symm j).2).2
      rw [cutSign_splitting hsplit.1 hsplit.2, mul_zero]
    have hsing_eq (idx : Fin T.card) :
        listExp L {(eT.symm idx).1} =
          ∑ j : Fin FT.card, (mult j : ℤ) * (if idx ∈ cuts j then (1 : ℤ) else -1) := by
      rw [hlistExp_eq]
      refine sum_congr rfl fun j _ => ?_
      rw [cutSign_singleton]
      simp [cuts]
    have hsing_le (i : Fin n) (hi : i ∈ T) : listExp L {i} ≤ 0 := by
      have h1 := hsing_eq (eT ⟨i, hi⟩)
      simp only [Equiv.symm_apply_apply] at h1
      rw [h1]
      exact hmult_le (eT ⟨i, hi⟩)
    have hi0_lt : listExp L {(eT.symm idx0).1} < 0 := by
      rw [hsing_eq idx0]
      exact hmult_lt
    have ⟨_, _, _, _, hempty, _, hinter, _, _⟩ := hsys
    exact spectral_descent_kill hsys hr T M (listExp L) (L.map Prod.snd).sum
      (prodCutExp_mem L hL_inv)
      (prodCutExp_comp_coherenceProj hempty hinter hr0 L)
      (listExp_le_sum L) hT0 hsing_le (eT.symm idx0).1 (eT.symm idx0).2 hi0_lt v hv

end
end AmbientCutClassification.Internal
