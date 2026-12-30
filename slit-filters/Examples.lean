module

/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/

public import Solution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Headline corollaries of `AmbientCutClassification.ambient_cut_classification`

Derives three immediate corollaries directly from the main theorem:
1. `ambient_cut_classification_iff`: exact `iff` equivalence between universal vanishing of `Q_T`
   across all `F`-invariant ambient topological filter systems and infeasibility of `HasFeasibleCutWeights T F`.
2. `ambient_two_slit_never_obstructed`: for `|T| = 2`, `HasFeasibleCutWeights T F` holds for
   every cut family `F`, so no finite oriented boost family eliminates 2-slit coherence.
3. `ambient_singleton_threshold_iff`: for `n ≥ 3`, a set `A ⊆ Fin n` of singleton boosts
   universally eliminates every higher-order coherence `|T| ≥ 3` if and only if `n - 1 ≤ A.card`.
-/

@[expose] public section

namespace AmbientCutClassification.Examples

open Finset
open scoped BigOperators

noncomputable section

/-- Exact `iff` classification of arbitrary finite oriented cut families `F` on any sector
`T` (`2 ≤ |T|`) across ALL ambient topological filter systems at any fixed scale `r > 1`. -/
theorem ambient_cut_classification_iff (r : ℝ) (hr : 1 < r) (n : ℕ)
    (T : Finset (Fin n)) (hT2 : 2 ≤ T.card) (F : Finset (Finset (Fin n))) :
    (∀ (V : Type) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
        [ContinuousAdd V] [ContinuousSMul ℝ V]
        (K : Set V) (P : Finset (Fin n) → (V →ₗ[ℝ] V)),
      IsAmbientFilterSystem n K P →
      (∀ S ∈ F, ∀ v ∈ K, cutExp P S r v ∈ K) →
      ∀ v ∈ K, coherenceProj P T v = 0) ↔
    ¬ HasFeasibleCutWeights T F := by
  have hmain := ambient_cut_classification
  constructor
  · intro hall hfeas
    obtain ⟨K, P, hsys, _, _, _, hinv, v, hv, hne⟩ := hmain.2.1 n T hT2 F hfeas
    exact hne (hall ((Fin n → ℝ) × ℝ) K P hsys (hinv r hr) v hv)
  · intro hinfeas V _ _ _ _ _ K P hsys hF v hv
    exact hmain.1 r hr n T hT2 F hinfeas V K P hsys hF v hv

/-- No finite oriented cut family can eliminate a 2-slit coherence sector `|T| = 2`: uniform
weights `(1 / 2, 1 / 2)` satisfy every splitting cut simultaneously. -/
theorem ambient_two_slit_never_obstructed (n : ℕ) (T : Finset (Fin n)) (hT2 : T.card = 2)
    (F : Finset (Finset (Fin n))) :
    HasFeasibleCutWeights T F := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hT2
  refine ⟨fun i => if i = a ∨ i = b then (1 / 2 : ℝ) else 0, ?_, ?_, ?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi'
    · norm_num
    · rw [mem_singleton.mp hi']; norm_num
  · rw [sum_insert (by simp [hab]), sum_singleton]; norm_num
  · intro S _ h1 _
    let w : Fin n → ℝ := fun i => if i = a ∨ i = b then (1 / 2 : ℝ) else 0
    have hw_sum : ∑ i ∈ ({a, b} : Finset (Fin n)), w i = 1 := by
      rw [sum_insert (by simp [hab]), sum_singleton]; simp [w]; norm_num
    obtain ⟨x, hx⟩ := h1
    have hxT : x ∈ ({a, b} : Finset (Fin n)) := (mem_inter.mp hx).1
    have hsub : ({x} : Finset (Fin n)) ⊆ {a, b} ∩ S := by
      intro y hy; rw [mem_singleton.mp hy]; exact hx
    have hval : w x = 1 / 2 := by
      rcases mem_insert.mp hxT with rfl | hx'
      · simp [w]
      · rw [mem_singleton.mp hx']; simp [w]
    have hge : (1 / 2 : ℝ) ≤ ∑ i ∈ ({a, b} : Finset (Fin n)) ∩ S, w i := by
      have hle := sum_le_sum_of_subset_of_nonneg (f := w) hsub fun i _ _ => by
        dsimp only [w]; split_ifs <;> norm_num
      rwa [sum_singleton, hval] at hle
    have hunion : ({a, b} : Finset (Fin n)) ∩ S ∪ ({a, b} : Finset (Fin n)) \ S = {a, b} := by
      ext y; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hpart : (∑ i ∈ ({a, b} : Finset (Fin n)) ∩ S, w i) +
        (∑ i ∈ ({a, b} : Finset (Fin n)) \ S, w i) = 1 := by
      rw [← sum_union disjoint_inf_sdiff, hunion, hw_sum]
    change ∑ i ∈ ({a, b} : Finset (Fin n)) \ S, w i ≤ ∑ i ∈ ({a, b} : Finset (Fin n)) ∩ S, w i
    linarith

/-- Exact `n - 1` singleton-test threshold across ALL ambient topological filter systems (`n ≥ 3`):
a set `A ⊆ Fin n` of single-scale singleton boosts universally eliminates every higher-order
coherence projector `Q_T` (`3 ≤ |T|`) if and only if `n - 1 ≤ A.card`. -/
theorem ambient_singleton_threshold_iff (r : ℝ) (hr : 1 < r) (n : ℕ) (hn : 3 ≤ n)
    (A : Finset (Fin n)) :
    (∀ (V : Type) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
        [ContinuousAdd V] [ContinuousSMul ℝ V]
        (K : Set V) (P : Finset (Fin n) → (V →ₗ[ℝ] V)),
      IsAmbientFilterSystem n K P →
      (∀ a ∈ A, ∀ v ∈ K, cutExp P {a} r v ∈ K) →
      ∀ (T : Finset (Fin n)), 3 ≤ T.card → ∀ v ∈ K, coherenceProj P T v = 0) ↔
    n - 1 ≤ A.card := by
  let F : Finset (Finset (Fin n)) := A.image fun a => ({a} : Finset (Fin n))
  constructor
  · intro hall
    by_contra! hlt
    have hcompl_ge2 : 2 ≤ Aᶜ.card := by
      have := Finset.card_add_card_compl A
      simp only [Fintype.card_fin] at this
      omega
    obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp (by omega : 1 < Aᶜ.card)
    have hbA : b ∉ A := mem_compl.mp hb
    have hcA : c ∉ A := mem_compl.mp hc
    have hrem : (({b, c} : Finset (Fin n))ᶜ).Nonempty := by
      rw [← card_pos, card_compl, Fintype.card_fin, card_pair hbc]
      omega
    obtain ⟨a, ha⟩ := hrem
    have ha_not : a ∉ ({b, c} : Finset (Fin n)) := mem_compl.mp ha
    have hab : a ≠ b := fun h => ha_not (by simp [h])
    have hac : a ≠ c := fun h => ha_not (by simp [h])
    let T : Finset (Fin n) := {a, b, c}
    have hT_card : T.card = 3 := by
      rw [card_insert_of_notMem ha_not, card_pair hbc]
    have hfeas : HasFeasibleCutWeights T F := by
      refine ⟨fun i => if i = a then (1 / 2 : ℝ) else if i = b ∨ i = c then (1 / 4 : ℝ) else 0,
        ?_, ?_, ?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl | hi1
        · norm_num
        · rcases mem_insert.mp hi1 with rfl | hi2
          · simp [hab.symm]
          · rw [mem_singleton.mp hi2]; simp [hac.symm]
      · dsimp only [T]
        rw [sum_insert ha_not, sum_insert (by simp [hbc]), sum_singleton]
        simp [hab.symm, hac.symm]
        norm_num
      · intro S hSF h1 _
        rcases mem_image.mp hSF with ⟨x, hxA, rfl⟩
        obtain ⟨y, hy⟩ := h1
        have hyx : y = x := mem_singleton.mp (mem_inter.mp hy).2
        subst y
        have hxT : x ∈ T := (mem_inter.mp hy).1
        have hxa : x = a := by
          rcases mem_insert.mp hxT with rfl | hx1
          · rfl
          · rcases mem_insert.mp hx1 with rfl | hx2
            · exact absurd hxA hbA
            · rw [mem_singleton.mp hx2] at hxA; exact absurd hxA hcA
        subst x
        let w : Fin n → ℝ := fun i =>
          if i = a then (1 / 2 : ℝ) else if i = b ∨ i = c then (1 / 4 : ℝ) else 0
        have hw_sum : ∑ i ∈ T, w i = 1 := by
          dsimp only [T, w]
          rw [sum_insert ha_not, sum_insert (by simp [hbc]), sum_singleton]
          simp [hab.symm, hac.symm]; norm_num
        have heq : T ∩ {a} = {a} := by ext z; simp [hxT]
        have hunion : T ∩ {a} ∪ T \ {a} = T := by
          ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        have hpart : (∑ i ∈ T ∩ {a}, w i) + (∑ i ∈ T \ {a}, w i) = 1 := by
          rw [← sum_union disjoint_inf_sdiff, hunion, hw_sum]
        have hwa : ∑ i ∈ T ∩ {a}, w i = 1 / 2 := by rw [heq, sum_singleton]; simp [w]
        change ∑ i ∈ T \ {a}, w i ≤ ∑ i ∈ T ∩ {a}, w i
        linarith
    obtain ⟨K, P, hsys, _, _, _, hinv, v, hv, hne⟩ :=
      ambient_cut_classification.2.1 n T (by omega) F hfeas
    have hAinv : ∀ x ∈ A, ∀ u ∈ K, cutExp P {x} r u ∈ K :=
      fun x hx u hu => hinv r hr {x} (mem_image.mpr ⟨x, hx, rfl⟩) u hu
    exact hne (hall ((Fin n → ℝ) × ℝ) K P hsys hAinv T (by omega) v hv)
  · intro hA V _ _ _ _ _ K P hsys hinv T hT3 v hv
    have hTA2 : 2 ≤ (T ∩ A).card := by
      have hsub : T \ A ⊆ Aᶜ := fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2
      have hc1 : (T \ A).card ≤ Aᶜ.card := card_le_card hsub
      have hc2 : A.card + Aᶜ.card = n := by
        have := Finset.card_add_card_compl A
        simp only [Fintype.card_fin] at this
        exact this
      have hc3 : (T ∩ A).card + (T \ A).card = T.card := Finset.card_inter_add_card_sdiff T A
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (T ∩ A).card)
    have haT : a ∈ T := (mem_inter.mp ha).1
    have haA : a ∈ A := (mem_inter.mp ha).2
    have hbT : b ∈ T := (mem_inter.mp hb).1
    have hbA : b ∈ A := (mem_inter.mp hb).2
    obtain ⟨c, hcT⟩ := Finset.card_pos.mp (show 0 < (T \ {a, b}).card by
      have hsub : ({a, b} : Finset (Fin n)) ⊆ T := by
        intro x hx; rcases mem_insert.mp hx with rfl | hx'
        · exact haT
        · rw [mem_singleton.mp hx']; exact hbT
      rw [card_sdiff_of_subset hsub, card_pair hab]; omega)
    have hc_not : c ∉ ({a, b} : Finset (Fin n)) := (mem_sdiff.mp hcT).2
    have hcT' : c ∈ T := (mem_sdiff.mp hcT).1
    have hca : c ≠ a := fun h => hc_not (by simp [h])
    have hcb : c ≠ b := fun h => hc_not (by simp [h])
    have hinfeas : ¬ HasFeasibleCutWeights T F := by
      rintro ⟨w, hw_pos, hw_sum, hw_cuts⟩
      have hwa : (1 / 2 : ℝ) ≤ w a := by
        have h1 := hw_cuts {a} (mem_image.mpr ⟨a, haA, rfl⟩)
          ⟨a, mem_inter.mpr ⟨haT, mem_singleton_self a⟩⟩
          ⟨b, mem_sdiff.mpr ⟨hbT, by simp [hab.symm]⟩⟩
        have hunion : T ∩ {a} ∪ T \ {a} = T := by
          ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        have hpart : (∑ i ∈ T ∩ {a}, w i) + (∑ i ∈ T \ {a}, w i) = 1 := by
          rw [← sum_union disjoint_inf_sdiff, hunion, hw_sum]
        have heq : T ∩ {a} = {a} := by ext x; simp [haT]
        rw [heq, sum_singleton] at h1 hpart
        linarith
      have hwb : (1 / 2 : ℝ) ≤ w b := by
        have h1 := hw_cuts {b} (mem_image.mpr ⟨b, hbA, rfl⟩)
          ⟨b, mem_inter.mpr ⟨hbT, mem_singleton_self b⟩⟩
          ⟨a, mem_sdiff.mpr ⟨haT, by simp [hab]⟩⟩
        have hunion : T ∩ {b} ∪ T \ {b} = T := by
          ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        have hpart : (∑ i ∈ T ∩ {b}, w i) + (∑ i ∈ T \ {b}, w i) = 1 := by
          rw [← sum_union disjoint_inf_sdiff, hunion, hw_sum]
        have heq : T ∩ {b} = {b} := by ext x; simp [hbT]
        rw [heq, sum_singleton] at h1 hpart
        linarith
      have hsub3 : ({a, b, c} : Finset (Fin n)) ⊆ T := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx1
        · exact haT
        · rcases mem_insert.mp hx1 with rfl | hx2
          · exact hbT
          · rw [mem_singleton.mp hx2]; exact hcT'
      have hle_sum : w a + w b + w c ≤ ∑ i ∈ T, w i := by
        have hsum3 : ∑ i ∈ ({a, b, c} : Finset (Fin n)), w i = w a + w b + w c := by
          rw [sum_insert (by simp [hab, hca.symm]), sum_insert (by simp [hcb.symm]), sum_singleton]
          ring
        rw [← hsum3]
        exact sum_le_sum_of_subset_of_nonneg hsub3 fun i hi _ => (hw_pos i hi).le
      linarith [hw_pos c hcT']
    have hFinv : ∀ S ∈ F, ∀ u ∈ K, cutExp P S r u ∈ K := by
      intro S hSF u hu
      rcases mem_image.mp hSF with ⟨x, hxA, rfl⟩
      exact hinv x hxA u hu
    exact ambient_cut_classification.1 r hr n T (by omega) F hinfeas V K P hsys hFinv v hv

end
end AmbientCutClassification.Examples
