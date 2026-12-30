module

/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/

public import AmbientCutClassification.Descent
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Ambient weighted power-cone converse and all-cuts quantum PSD persistence model

Proves Clauses 2 and 3 of `AmbientCutClassification.ambient_cut_classification`:
1. Whenever `HasFeasibleCutWeights T F` (`2 ≤ |T|`), constructs a single `r`-independent
   `(n + 1)`-dimensional ambient filter system on `(Fin n → ℝ) × ℝ` with every slit active,
   invariant under `cutExp P S r` for ALL `S ∈ F` and ALL `r > 1`, carrying `coherenceProj P T v ≠ 0`.
2. For every `n ≥ 2`, proves that `realSymPsdCone n` with explicit principal-submatrix masks
   `P S X i j = if i ∈ S ∧ j ∈ S then X i j else 0` is an ambient filter system invariant under
   `cutExp P S r` for ALL `S : Finset (Fin n)` and ALL `r > 1`, kills all `|T| ≥ 3` coherences,
   and retains nonzero 2-slit coherence `Q_{i, j}` on every distinct pair `i ≠ j`.
-/

@[expose] public section

namespace AmbientCutClassification.Internal

open Finset
open scoped BigOperators

noncomputable section

/-! ## 1. Weighted geometric-mean power cone embedded into an `(n + 1)`-dim ambient filter system -/

private lemma geomMeanOn_nonneg {n : ℕ} {T : Finset (Fin n)} {w x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) :
    0 ≤ ∏ i ∈ T, (x i) ^ (w i) :=
  prod_nonneg fun i _ => Real.rpow_nonneg (hx i) (w i)

private lemma geomMeanOn_add {n : ℕ} {T : Finset (Fin n)} {w : Fin n → ℝ}
    (hw_pos : ∀ i ∈ T, 0 < w i) (hw_sum : ∑ i ∈ T, w i = 1)
    {x y : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    (∏ i ∈ T, (x i) ^ (w i)) + (∏ i ∈ T, (y i) ^ (w i)) ≤
      ∏ i ∈ T, (x i + y i) ^ (w i) := by
  by_cases hzero : ∃ i ∈ T, x i + y i = 0
  · obtain ⟨i0, hi0T, hi0⟩ := hzero
    have hx0 : x i0 = 0 := by linarith [hx i0, hy i0]
    have hy0 : y i0 = 0 := by linarith [hx i0, hy i0]
    have hgx : ∏ i ∈ T, (x i) ^ (w i) = 0 :=
      prod_eq_zero hi0T (by rw [hx0, Real.zero_rpow (hw_pos i0 hi0T).ne'])
    have hgy : ∏ i ∈ T, (y i) ^ (w i) = 0 :=
      prod_eq_zero hi0T (by rw [hy0, Real.zero_rpow (hw_pos i0 hi0T).ne'])
    rw [hgx, hgy, add_zero]
    exact geomMeanOn_nonneg fun i => add_nonneg (hx i) (hy i)
  · push Not at hzero
    have hxy_pos (i : Fin n) (hi : i ∈ T) : 0 < x i + y i :=
      lt_of_le_of_ne (add_nonneg (hx i) (hy i)) (Ne.symm (hzero i hi))
    have hg_pos : 0 < ∏ i ∈ T, (x i + y i) ^ (w i) :=
      prod_pos fun i hi => Real.rpow_pos_of_pos (hxy_pos i hi) (w i)
    have h1 : (∏ i ∈ T, (x i) ^ (w i)) / (∏ i ∈ T, (x i + y i) ^ (w i)) ≤
        ∑ i ∈ T, w i * (x i / (x i + y i)) := by
      rw [← prod_div_distrib]
      have hrew : ∏ i ∈ T, (x i) ^ (w i) / (x i + y i) ^ (w i) =
          ∏ i ∈ T, (x i / (x i + y i)) ^ (w i) :=
        prod_congr rfl fun i hi => (Real.div_rpow (hx i) (hxy_pos i hi).le (w i)).symm
      rw [hrew]
      exact Real.geom_mean_le_arith_mean_weighted T w (fun i => x i / (x i + y i))
        (fun i hi => (hw_pos i hi).le) hw_sum (fun i hi => div_nonneg (hx i) (hxy_pos i hi).le)
    have h2 : (∏ i ∈ T, (y i) ^ (w i)) / (∏ i ∈ T, (x i + y i) ^ (w i)) ≤
        ∑ i ∈ T, w i * (y i / (x i + y i)) := by
      rw [← prod_div_distrib]
      have hrew : ∏ i ∈ T, (y i) ^ (w i) / (x i + y i) ^ (w i) =
          ∏ i ∈ T, (y i / (x i + y i)) ^ (w i) :=
        prod_congr rfl fun i hi => (Real.div_rpow (hy i) (hxy_pos i hi).le (w i)).symm
      rw [hrew]
      exact Real.geom_mean_le_arith_mean_weighted T w (fun i => y i / (x i + y i))
        (fun i hi => (hw_pos i hi).le) hw_sum (fun i hi => div_nonneg (hy i) (hxy_pos i hi).le)
    have hsum1 : (∑ i ∈ T, w i * (x i / (x i + y i))) +
        (∑ i ∈ T, w i * (y i / (x i + y i))) = 1 := by
      rw [← sum_add_distrib]
      calc
        ∑ i ∈ T, (w i * (x i / (x i + y i)) + w i * (y i / (x i + y i)))
            = ∑ i ∈ T, w i := by
              refine sum_congr rfl fun i hi => ?_
              have hne : x i + y i ≠ 0 := (hxy_pos i hi).ne'
              field_simp [hne]
        _ = 1 := hw_sum
    have hdiv_le : ((∏ i ∈ T, (x i) ^ (w i)) + (∏ i ∈ T, (y i) ^ (w i))) /
        (∏ i ∈ T, (x i + y i) ^ (w i)) ≤ 1 := by
      rw [add_div]; linarith
    exact (div_le_one hg_pos).mp hdiv_le

private lemma geomMeanOn_smul {n : ℕ} {T : Finset (Fin n)} (hTne : T.Nonempty)
    {w : Fin n → ℝ} (hw_pos : ∀ i ∈ T, 0 < w i) (hw_sum : ∑ i ∈ T, w i = 1)
    {c : ℝ} (hc : 0 ≤ c) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (∏ i ∈ T, (c * x i) ^ (w i)) = c * ∏ i ∈ T, (x i) ^ (w i) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · obtain ⟨i0, hi0⟩ := hTne
    have h0 : ∏ i ∈ T, (0 * x i) ^ (w i) = 0 :=
      prod_eq_zero hi0 (by simp [Real.zero_rpow (hw_pos i0 hi0).ne'])
    rw [h0, zero_mul]
  · have hsplit : ∏ i ∈ T, (c * x i) ^ (w i) =
        (∏ i ∈ T, c ^ (w i)) * (∏ i ∈ T, (x i) ^ (w i)) := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun i _ => Real.mul_rpow hc_pos.le (hx i)
    have hcpow : ∏ i ∈ T, c ^ (w i) = c := by
      rw [← Real.rpow_sum_of_pos hc_pos, hw_sum, Real.rpow_one]
    rw [hsplit, hcpow]

/-- **Main Theorem Part 2:** Whenever `HasFeasibleCutWeights T F` (`2 ≤ |T|`), there exists a
single `r`-independent `(n + 1)`-dimensional ambient filter system with every slit active that
survives `cutExp P S r` for ALL `S ∈ F` and ALL `r > 1`, carrying `coherenceProj P T v ≠ 0`. -/
theorem ambient_feasible_power_cone {n : ℕ} (T : Finset (Fin n)) (hT2 : 2 ≤ T.card)
    (F : Finset (Finset (Fin n))) (hfeas : HasFeasibleCutWeights T F) :
    ∃ (K : Set ((Fin n → ℝ) × ℝ))
      (P : Finset (Fin n) → (((Fin n → ℝ) × ℝ) →ₗ[ℝ] ((Fin n → ℝ) × ℝ))),
      IsAmbientFilterSystem n K P ∧
      (∀ v ∈ K, -v ∈ K → v = 0) ∧
      (∀ z : (Fin n → ℝ) × ℝ, ∃ v ∈ K, ∃ w ∈ K, z = v - w) ∧
      (∀ i : Fin n, ∃ v ∈ K, P {i} v ≠ 0) ∧
      (∀ r : ℝ, 1 < r → ∀ S ∈ F, ∀ v ∈ K, cutExp P S r v ∈ K) ∧
      ∃ v ∈ K, coherenceProj P T v ≠ 0 := by
  classical
  obtain ⟨w, hw_pos, hw_sum, hw_cuts⟩ := hfeas
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  let g (x : Fin n → ℝ) : ℝ := ∏ i ∈ T, (x i) ^ (w i)
  let K : Set ((Fin n → ℝ) × ℝ) := { p | (∀ i, 0 ≤ p.1 i) ∧ |p.2| ≤ g p.1 }
  let P (A : Finset (Fin n)) : ((Fin n → ℝ) × ℝ) →ₗ[ℝ] ((Fin n → ℝ) × ℝ) :=
    { toFun := fun p => (fun i => if i ∈ A then p.1 i else 0, if T ⊆ A then p.2 else 0)
      map_add' := fun p q => by
        refine Prod.ext (funext fun i => ?_) ?_
        · simp only [Prod.fst_add, Pi.add_apply]; split_ifs <;> ring
        · simp only [Prod.snd_add]; split_ifs <;> ring
      map_smul' := fun c p => by
        refine Prod.ext (funext fun i => ?_) ?_
        · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          split_ifs <;> ring
        · simp only [Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
          split_ifs <;> ring }
  have hsys : IsAmbientFilterSystem n K P := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Closedness
      have hcont : Continuous (fun p : (Fin n → ℝ) × ℝ => g p.1) := by
        dsimp only [g]
        have haux : ∀ s : Finset (Fin n), s ⊆ T →
            Continuous (fun p : (Fin n → ℝ) × ℝ => ∏ i ∈ s, (p.1 i) ^ (w i)) := by
          intro s hs
          induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert a t hat ih =>
              simp_rw [Finset.prod_insert hat]
              have haT : a ∈ T := hs (mem_insert_self a t)
              have htT : t ⊆ T := fun x hx => hs (mem_insert_of_mem hx)
              exact (((continuous_apply a).comp continuous_fst).rpow_const
                fun _ => Or.inr (hw_pos a haT).le).mul (ih htT)
        exact haux T (Subset.refl T)
      have h1 : IsClosed { p : (Fin n → ℝ) × ℝ | ∀ i : Fin n, 0 ≤ p.1 i } := by
        have : { p : (Fin n → ℝ) × ℝ | ∀ i : Fin n, 0 ≤ p.1 i } =
            ⋂ i : Fin n, { p : (Fin n → ℝ) × ℝ | 0 ≤ p.1 i } := by ext p; simp
        rw [this]
        exact isClosed_iInter fun i =>
          isClosed_le continuous_const ((continuous_apply i).comp continuous_fst)
      have h2 : IsClosed { p : (Fin n → ℝ) × ℝ | |p.2| ≤ g p.1 } :=
        isClosed_le (continuous_abs.comp continuous_snd) hcont
      exact h1.inter h2
    · -- `0 ∈ K`
      refine ⟨fun _ => le_refl 0, ?_⟩
      show |(0 : ℝ)| ≤ g (0 : Fin n → ℝ)
      rw [abs_zero]
      exact geomMeanOn_nonneg fun _ => le_refl 0
    · -- Additive closure
      rintro ⟨x, u⟩ ⟨hx, hu⟩ ⟨y, v⟩ ⟨hy, hv⟩
      refine ⟨fun i => add_nonneg (hx i) (hy i), ?_⟩
      calc
        |u + v| ≤ |u| + |v| := abs_add_le u v
        _ ≤ g x + g y := add_le_add hu hv
        _ ≤ g (x + y) := geomMeanOn_add hw_pos hw_sum hx hy
    · -- Nonnegative scaling
      rintro c hc ⟨x, u⟩ ⟨hx, hu⟩
      refine ⟨fun i => mul_nonneg hc (hx i), ?_⟩
      show |c * u| ≤ g (c • x)
      rw [abs_mul, abs_of_nonneg hc]
      have hgs : g (c • x) = c * g x := by
        simpa [g, Pi.smul_apply, smul_eq_mul] using geomMeanOn_smul hTne hw_pos hw_sum hc hx
      rw [hgs]
      exact mul_le_mul_of_nonneg_left hu hc
    · -- `P ∅ = 0`
      apply LinearMap.ext; rintro ⟨x, u⟩
      have hnot : ¬ T ⊆ (∅ : Finset (Fin n)) := by
        intro h; have := Finset.card_le_card h; rw [card_empty] at this; omega
      exact Prod.ext (funext fun i => by simp [P]) (by simp [P, hnot])
    · -- `P univ = id`
      apply LinearMap.ext; rintro ⟨x, u⟩
      exact Prod.ext (funext fun i => by simp [P]) (by simp [P])
    · -- `P A ∘ P B = P (A ∩ B)`
      intro A B
      apply LinearMap.ext; rintro ⟨x, u⟩
      refine Prod.ext (funext fun i => ?_) ?_
      · simp only [LinearMap.comp_apply, P, LinearMap.coe_mk, AddHom.coe_mk, mem_inter]
        by_cases hiA : i ∈ A <;> by_cases hiB : i ∈ B <;> simp [hiA, hiB]
      · simp only [LinearMap.comp_apply, P, LinearMap.coe_mk, AddHom.coe_mk, subset_inter_iff]
        by_cases hA : T ⊆ A <;> by_cases hB : T ⊆ B <;> simp [hA, hB]
    · -- `P A K ⊆ K`
      intro A ⟨x, u⟩ ⟨hx, hu⟩
      refine ⟨fun i => by simp only [P, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs; exact hx i; exact le_refl 0, ?_⟩
      simp only [P, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with hTA
      · have hgx : g (fun i => if i ∈ A then x i else 0) = g x :=
          prod_congr rfl fun i hi => by simp [hTA hi]
        rw [hgx]; exact hu
      · rw [abs_zero]
        exact geomMeanOn_nonneg fun i => by split_ifs; exact hx i; exact le_refl 0
    · -- Supported-face condition
      intro A ⟨x, u⟩ ⟨hx, hu⟩ hzero
      have hxi0 (i : Fin n) (hi : i ∉ A) : x i = 0 := by
        have h := congrArg (fun p : (Fin n → ℝ) × ℝ => p.1 i) (hzero i hi)
        simpa [P] using h
      refine Prod.ext (funext fun i => ?_) ?_
      · simp only [P, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hi : i ∈ A
        · simp [hi]
        · simp [hi, hxi0 i hi]
      · simp only [P, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs with hTA
        · rfl
        · rw [Finset.not_subset] at hTA
          obtain ⟨j, hjT, hjA⟩ := hTA
          have hxj : x j = 0 := hxi0 j hjA
          have hg0 : g x = 0 :=
            prod_eq_zero hjT (by rw [hxj, Real.zero_rpow (hw_pos j hjT).ne'])
          rw [hg0] at hu
          exact (abs_nonpos_iff.mp hu).symm
  -- Pointedness: `v ∈ K ∧ -v ∈ K → v = 0`
  have hpointed : ∀ v ∈ K, -v ∈ K → v = 0 := by
    rintro ⟨x, u⟩ ⟨hx, hu⟩ ⟨hnx, _⟩
    have hx0 : ∀ i : Fin n, x i = 0 := fun i => by
      have h1 := hx i
      have h2 : 0 ≤ -x i := hnx i
      linarith
    obtain ⟨j0, hj0⟩ := hTne
    have hg0 : g x = 0 :=
      prod_eq_zero hj0 (by rw [hx0 j0, Real.zero_rpow (hw_pos j0 hj0).ne'])
    rw [hg0] at hu
    exact Prod.ext (funext hx0) (abs_nonpos_iff.mp hu)
  -- Generating / spans the full ambient space `(Fin n → ℝ) × ℝ`
  have hspan : ∀ z : (Fin n → ℝ) × ℝ, ∃ v ∈ K, ∃ w ∈ K, z = v - w := by
    rintro ⟨y, t⟩
    let M : ℝ := 1 + |t| + ∑ i : Fin n, |y i|
    have hsum_nn : 0 ≤ ∑ i : Fin n, |y i| := sum_nonneg fun i _ => abs_nonneg _
    have hM_ge (i : Fin n) : |y i| ≤ ∑ k : Fin n, |y k| :=
      single_le_sum (fun k _ => abs_nonneg (y k)) (mem_univ i)
    have hMy_ge (i : Fin n) : 1 + |t| ≤ M + y i := by
      have h1 := neg_abs_le (y i)
      have h2 := hM_ge i
      dsimp only [M]
      linarith
    have hM_nn : 0 ≤ M := by dsimp only [M]; linarith [abs_nonneg t]
    have hv_mem : (fun i => M + y i, t) ∈ K := by
      refine ⟨fun i => by linarith [hMy_ge i, abs_nonneg t], ?_⟩
      have h1t_pos : 0 < 1 + |t| := by linarith [abs_nonneg t]
      have hprod_ge : ∏ i ∈ T, (1 + |t|) ^ (w i) ≤ ∏ i ∈ T, (M + y i) ^ (w i) := by
        have haux : ∀ s : Finset (Fin n), s ⊆ T →
            ∏ i ∈ s, (1 + |t|) ^ (w i) ≤ ∏ i ∈ s, (M + y i) ^ (w i) := by
          intro s hs
          induction s using Finset.induction_on with
          | empty => simp
          | insert a u hau ih =>
              rw [Finset.prod_insert hau, Finset.prod_insert hau]
              have haT : a ∈ T := hs (mem_insert_self a u)
              have huT : u ⊆ T := fun x hx => hs (mem_insert_of_mem hx)
              exact mul_le_mul (Real.rpow_le_rpow h1t_pos.le (hMy_ge a) (hw_pos a haT).le)
                (ih huT) (prod_nonneg fun i _ => Real.rpow_nonneg h1t_pos.le _)
                (Real.rpow_nonneg (by linarith [hMy_ge a, abs_nonneg t]) _)
        exact haux T (Subset.refl T)
      have hconst : ∏ i ∈ T, (1 + |t|) ^ (w i) = 1 + |t| := by
        rw [← Real.rpow_sum_of_pos h1t_pos, hw_sum, Real.rpow_one]
      dsimp only [g]
      linarith
    have hw_mem : (fun _ : Fin n => M, (0 : ℝ)) ∈ K :=
      ⟨fun _ => hM_nn, by rw [abs_zero]; exact geomMeanOn_nonneg fun _ => hM_nn⟩
    refine ⟨(fun i => M + y i, t), hv_mem, (fun _ => M, 0), hw_mem, ?_⟩
    exact Prod.ext (funext fun i => by simp) (by simp)
  -- Active slits on `(fun _ => 1, 0) ∈ K`
  have hactive (i : Fin n) : ∃ v ∈ K, P {i} v ≠ 0 := by
    refine ⟨(fun _ => 1, 0), ⟨fun _ => by norm_num, by simp [g]⟩, fun h0 => ?_⟩
    have h1 := congrArg (fun p : (Fin n → ℝ) × ℝ => p.1 i) h0
    simp [P] at h1
  -- Invariance under `cutExp P S r` for ALL `r > 1` and ALL `S ∈ F`!
  have hinv (r : ℝ) (hr : 1 < r) (S : Finset (Fin n)) (hSF : S ∈ F) :
      ∀ v ∈ K, cutExp P S r v ∈ K := by
    have hr0 : 0 < r := by linarith
    rintro ⟨x, u⟩ ⟨hx, hu⟩
    have hfst (i : Fin n) :
        (cutExp P S r (x, u)).1 i = (if i ∈ S then r else r⁻¹) * x i := by
      simp only [cutExp, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply,
        P, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, mem_compl]
      by_cases hi : i ∈ S <;> simp [hi] <;> ring
    have hsnd :
        (cutExp P S r (x, u)).2 =
          (if T ⊆ S then r else if T ⊆ Sᶜ then r⁻¹ else 1) * u := by
      simp only [cutExp, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply,
        P, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      by_cases hTS : T ⊆ S
      · have hnotc : ¬ T ⊆ Sᶜ := by
          intro hc; obtain ⟨a, ha⟩ := hTne; exact mem_compl.mp (hc ha) (hTS ha)
        simp [hTS, hnotc]; ring
      · by_cases hTc : T ⊆ Sᶜ
        · simp [hTS, hTc]; ring
        · simp [hTS, hTc]
    refine ⟨fun i => ?_, ?_⟩
    · rw [hfst i]
      exact mul_nonneg (by split_ifs <;> positivity) (hx i)
    · rw [hsnd]
      have hg_fac : g (cutExp P S r (x, u)).1 =
          r ^ (2 * ∑ i ∈ T ∩ S, w i - 1) * g x := by
        dsimp only [g]
        have h1 : ∏ i ∈ T, ((cutExp P S r (x, u)).1 i) ^ (w i) =
            (∏ i ∈ T, (if i ∈ S then r else r⁻¹) ^ (w i)) * (∏ i ∈ T, (x i) ^ (w i)) := by
          rw [← prod_mul_distrib]
          refine prod_congr rfl fun i _ => ?_
          rw [hfst i, Real.mul_rpow (by split_ifs <;> positivity) (hx i)]
        rw [h1]
        congr 1
        have hpow : ∏ i ∈ T, (if i ∈ S then r else r⁻¹) ^ (w i) =
            ∏ i ∈ T, r ^ (if i ∈ S then w i else -w i) := by
          refine prod_congr rfl fun i _ => ?_
          split_ifs
          · rfl
          · rw [Real.inv_rpow hr0.le, Real.rpow_neg hr0.le]
        rw [hpow, ← Real.rpow_sum_of_pos hr0]
        congr 1
        have hunion : T ∩ S ∪ T \ S = T := by
          ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        have hdisj : Disjoint (T ∩ S) (T \ S) := disjoint_inf_sdiff
        have hpart : (∑ i ∈ T ∩ S, w i) + (∑ i ∈ T \ S, w i) = 1 := by
          rw [← sum_union hdisj, hunion, hw_sum]
        have hsplit : ∑ i ∈ T, (if i ∈ S then w i else -w i) =
            (∑ i ∈ T ∩ S, w i) - (∑ i ∈ T \ S, w i) := by
          calc
            ∑ i ∈ T, (if i ∈ S then w i else -w i)
                = ∑ i ∈ T ∩ S ∪ T \ S, (if i ∈ S then w i else -w i) := by rw [hunion]
            _ = (∑ i ∈ T ∩ S, (if i ∈ S then w i else -w i)) +
                (∑ i ∈ T \ S, (if i ∈ S then w i else -w i)) := sum_union hdisj
            _ = (∑ i ∈ T ∩ S, w i) + (-∑ i ∈ T \ S, w i) := by
                  congr 1
                  · exact sum_congr rfl fun i hi => by simp [(mem_inter.mp hi).2]
                  · rw [← sum_neg_distrib]
                    exact sum_congr rfl fun i hi => by simp [(mem_sdiff.mp hi).2]
            _ = (∑ i ∈ T ∩ S, w i) - (∑ i ∈ T \ S, w i) := by ring
        linarith
      rw [hg_fac]
      by_cases hTS : T ⊆ S
      · have hinter_eq : T ∩ S = T := inter_eq_left.mpr hTS
        simp only [hTS, ite_true, hinter_eq, hw_sum]
        rw [show (2 : ℝ) * 1 - 1 = 1 by ring, Real.rpow_one, abs_mul, abs_of_pos hr0]
        exact mul_le_mul_of_nonneg_left hu hr0.le
      · by_cases hTc : T ⊆ Sᶜ
        · have hinter_eq : T ∩ S = ∅ := by
            rw [eq_empty_iff_forall_notMem]
            intro i hi
            exact mem_compl.mp (hTc (mem_inter.mp hi).1) (mem_inter.mp hi).2
          simp only [hTS, hTc, ite_false, ite_true, hinter_eq, sum_empty]
          rw [show (2 : ℝ) * 0 - 1 = -1 by ring, Real.rpow_neg_one, abs_mul,
            abs_of_pos (inv_pos.mpr hr0)]
          exact mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hr0.le)
        · -- Genuine splitting cut: `T ∩ S` and `T \ S` are both nonempty!
          have hne1 : (T ∩ S).Nonempty := by
            by_contra hempty
            rw [not_nonempty_iff_eq_empty] at hempty
            apply hTc
            intro i hi
            rw [mem_compl]
            intro hiS
            have : i ∈ T ∩ S := mem_inter.mpr ⟨hi, hiS⟩
            rw [hempty] at this
            exact notMem_empty i this
          have hne2 : (T \ S).Nonempty := by
            rw [Finset.not_subset] at hTS
            obtain ⟨i, hiT, hiS⟩ := hTS
            exact ⟨i, mem_sdiff.mpr ⟨hiT, hiS⟩⟩
          have hw_ge : (1 / 2 : ℝ) ≤ ∑ i ∈ T ∩ S, w i := by
            have hle := hw_cuts S hSF hne1 hne2
            have hunion : T ∩ S ∪ T \ S = T := by
              ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
            have hpart : (∑ i ∈ T ∩ S, w i) + (∑ i ∈ T \ S, w i) = 1 := by
              rw [← sum_union disjoint_inf_sdiff, hunion, hw_sum]
            linarith
          have h1le : (1 : ℝ) ≤ r ^ (2 * ∑ i ∈ T ∩ S, w i - 1) :=
            Real.one_le_rpow hr.le (by linarith)
          simp only [hTS, hTc, ite_false, one_mul]
          calc
            |u| ≤ 1 * g x := by rw [one_mul]; exact hu
            _ ≤ r ^ (2 * ∑ i ∈ T ∩ S, w i - 1) * g x :=
                  mul_le_mul_of_nonneg_right h1le (geomMeanOn_nonneg hx)
  -- Nonzero `T`-coherence witness `(fun _ => 1, 1) ∈ K`
  refine ⟨K, P, hsys, hpointed, hspan, hactive, hinv, (fun _ => 1, 1),
    ⟨fun _ => by norm_num, by simp [g]⟩, ?_⟩
  intro hzero
  have hsnd := congrArg Prod.snd hzero
  have hcalc : (coherenceProj P T (fun _ => 1, 1)).2 = 1 := by
    unfold coherenceProj
    rw [LinearMap.sum_apply, Prod.snd_sum]
    have hterm (A : Finset (Fin n)) (hA : A ∈ T.powerset) :
        ((((-1 : ℝ) ^ (T \ A).card) • P A) (fun _ => 1, 1)).2 = if A = T then 1 else 0 := by
      have hAT : A ⊆ T := mem_powerset.mp hA
      simp only [LinearMap.smul_apply, P, LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_snd, smul_eq_mul]
      by_cases h : A = T
      · subst h; simp
      · have hnot : ¬ T ⊆ A := fun hTA => h (Subset.antisymm hAT hTA)
        simp [h, hnot]
    rw [sum_congr rfl hterm, sum_ite_eq']
    simp
  rw [hcalc] at hsnd
  norm_num at hsnd

/-! ## 2. Explicit quantum `n × n` real symmetric PSD cone surviving ALL `2^n` cuts -/

/-- The explicit cone of `n × n` real symmetric positive-semidefinite matrices. -/
def realSymPsdCone (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  { X | (∀ i j, X i j = X j i) ∧ ∀ z : Fin n → ℝ, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, z i * X i j * z j }

/-- **Main Theorem Part 3:** For every `n ≥ 2`, `realSymPsdCone n` with principal-submatrix
masks `P S X i j = if i ∈ S ∧ j ∈ S then X i j else 0` is an ambient filter system invariant
under `cutExp P S r` for ALL `S : Finset (Fin n)` and ALL `r > 1`, kills all `|T| ≥ 3`
coherences, and retains nonzero 2-slit coherence `Q_{i, j}` on every distinct pair `i ≠ j`. -/
theorem quantum_psd_all_cuts_model {n : ℕ} (_hn : 2 ≤ n) :
    ∃ (P : Finset (Fin n) → (Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)),
      (∀ S X i j, P S X i j = if i ∈ S ∧ j ∈ S then X i j else 0) ∧
      IsAmbientFilterSystem n (realSymPsdCone n) P ∧
      (∀ r : ℝ, 1 < r → ∀ S : Finset (Fin n), ∀ X ∈ realSymPsdCone n,
        cutExp P S r X ∈ realSymPsdCone n) ∧
      (∀ T : Finset (Fin n), 3 ≤ T.card → ∀ X ∈ realSymPsdCone n, coherenceProj P T X = 0) ∧
      (∀ i j : Fin n, i ≠ j → ∃ X ∈ realSymPsdCone n, coherenceProj P {i, j} X ≠ 0) := by
  let K : Set (Matrix (Fin n) (Fin n) ℝ) := realSymPsdCone n
  let P (S : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun X => Matrix.of fun i j => if i ∈ S ∧ j ∈ S then X i j else 0
      map_add' := fun X Y => by
        ext i j; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> ring
      map_smul' := fun c X => by
        ext i j
        simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  have hsys : IsAmbientFilterSystem n K P := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Closedness
      have hsym : IsClosed { X : Matrix (Fin n) (Fin n) ℝ | ∀ i j, X i j = X j i } := by
        have h1 : { X : Matrix (Fin n) (Fin n) ℝ | ∀ i j, X i j = X j i } =
            ⋂ i : Fin n, ⋂ j : Fin n, { X : Matrix (Fin n) (Fin n) ℝ | X i j = X j i } := by
          ext X; simp
        rw [h1]
        refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
        exact isClosed_eq ((continuous_apply j).comp (continuous_apply i))
          ((continuous_apply i).comp (continuous_apply j))
      have hpsd : IsClosed { X : Matrix (Fin n) (Fin n) ℝ |
          ∀ z : Fin n → ℝ, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, z i * X i j * z j } := by
        have h1 : { X : Matrix (Fin n) (Fin n) ℝ |
            ∀ z : Fin n → ℝ, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, z i * X i j * z j } =
            ⋂ z : Fin n → ℝ, { X : Matrix (Fin n) (Fin n) ℝ |
              0 ≤ ∑ i : Fin n, ∑ j : Fin n, z i * X i j * z j } := by
          ext X; simp
        rw [h1]
        refine isClosed_iInter fun z => isClosed_le continuous_const ?_
        have hsum_cont (s : Finset (Fin n)) (f : Fin n → Matrix (Fin n) (Fin n) ℝ → ℝ)
            (hf : ∀ k ∈ s, Continuous (f k)) : Continuous (fun X => ∑ k ∈ s, f k X) := by
          induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert k t hkt ih =>
              simp_rw [Finset.sum_insert hkt]
              exact (hf k (mem_insert_self k t)).add
                (ih fun k' hk' => hf k' (mem_insert_of_mem hk'))
        refine hsum_cont univ (fun i X => ∑ j : Fin n, z i * X i j * z j) fun i _ =>
          hsum_cont univ (fun j X => z i * X i j * z j) fun j _ => ?_
        have hcont_ij : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ => X i j) :=
          (continuous_apply j).comp (continuous_apply i)
        exact (continuous_const.mul hcont_ij).mul continuous_const
      exact hsym.inter hpsd
    · -- `0 ∈ K`
      exact ⟨fun _ _ => rfl, fun _ => by simp⟩
    · -- Additive closure
      rintro X ⟨hXs, hXp⟩ Y ⟨hYs, hYp⟩
      refine ⟨fun i j => by simp [hXs i j, hYs i j], fun z => ?_⟩
      have hadd : ∑ i : Fin n, ∑ j : Fin n, z i * (X + Y) i j * z j =
          (∑ i : Fin n, ∑ j : Fin n, z i * X i j * z j) +
          (∑ i : Fin n, ∑ j : Fin n, z i * Y i j * z j) := by
        simp_rw [Matrix.add_apply, mul_add, add_mul, sum_add_distrib]
      rw [hadd]
      exact add_nonneg (hXp z) (hYp z)
    · -- Nonnegative scaling
      rintro c hc X ⟨hXs, hXp⟩
      refine ⟨fun i j => by simp [hXs i j], fun z => ?_⟩
      have hsmul : ∑ i : Fin n, ∑ j : Fin n, z i * (c • X) i j * z j =
          c * ∑ i : Fin n, ∑ j : Fin n, z i * X i j * z j := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by simp only [Matrix.smul_apply, smul_eq_mul]; ring
      rw [hsmul]
      exact mul_nonneg hc (hXp z)
    · -- `P ∅ = 0`
      ext X i j; simp [P]
    · -- `P univ = id`
      ext X i j; simp [P]
    · -- `P S ∘ P T = P (S ∩ T)`
      intro S U
      ext X i j
      simp only [LinearMap.comp_apply, P, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, mem_inter]
      by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S <;>
        by_cases hiU : i ∈ U <;> by_cases hjU : j ∈ U <;> simp [hiS, hjS, hiU, hjU]
    · -- `P S K ⊆ K`
      intro S X ⟨hXs, hXp⟩
      refine ⟨fun i j => ?_, fun z => ?_⟩
      · simp only [P, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
        by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj, hXs i j]
      · let zS : Fin n → ℝ := fun i => if i ∈ S then z i else 0
        have heq : ∑ i : Fin n, ∑ j : Fin n, z i * (P S X) i j * z j =
            ∑ i : Fin n, ∑ j : Fin n, zS i * X i j * zS j := by
          refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
          simp only [P, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, zS]
          by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]
        rw [heq]; exact hXp zS
    · -- Supported-face condition
      intro S X ⟨hXs, hXp⟩ hzero
      have hdiag0 (i : Fin n) (hi : i ∉ S) : X i i = 0 := by
        have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) (hzero i hi)
        simpa [P] using h
      have hrow0 (i j : Fin n) (hi : i ∉ S) : X i j = 0 := by
        by_cases hij : i = j
        · subst hij; exact hdiag0 i hi
        · have hquad (t : ℝ) : 0 ≤ 2 * t * X i j + X j j := by
            let z : Fin n → ℝ := fun k => (if k = i then t else 0) + (if k = j then 1 else 0)
            have hz := hXp z
            have hval : ∑ p : Fin n, ∑ q : Fin n, z p * X p q * z q =
                t ^ 2 * X i i + 2 * t * X i j + X j j := by
              have hterm (p q : Fin n) : z p * X p q * z q =
                  (if p = i then (if q = i then t * t * X i i else 0) else 0) +
                  (if p = i then (if q = j then t * X i j else 0) else 0) +
                  (if p = j then (if q = i then t * X j i else 0) else 0) +
                  (if p = j then (if q = j then X j j else 0) else 0) := by
                dsimp only [z]
                by_cases hpi : p = i <;> by_cases hpj : p = j <;>
                  by_cases hqi : q = i <;> by_cases hqj : q = j <;>
                  simp_all [Ne.symm hij, mul_comm]
              simp_rw [hterm, sum_add_distrib]
              have s1 : ∑ p : Fin n, ∑ q : Fin n, (if p = i then (if q = i then t * t * X i i else 0) else 0) =
                  t * t * X i i := by simp
              have s2 : ∑ p : Fin n, ∑ q : Fin n, (if p = i then (if q = j then t * X i j else 0) else 0) =
                  t * X i j := by simp
              have s3 : ∑ p : Fin n, ∑ q : Fin n, (if p = j then (if q = i then t * X j i else 0) else 0) =
                  t * X j i := by simp
              have s4 : ∑ p : Fin n, ∑ q : Fin n, (if p = j then (if q = j then X j j else 0) else 0) =
                  X j j := by simp
              rw [s1, s2, s3, s4, hXs j i]; ring
            rw [hval, hdiag0 i hi] at hz
            linarith
          by_contra hne
          have hbad := hquad (-(X j j + 1) / (2 * X i j))
          have h2ne : 2 * X i j ≠ 0 := mul_ne_zero (by norm_num) hne
          have hmul : 2 * (-(X j j + 1) / (2 * X i j)) * X i j = -(X j j + 1) := by
            have : 2 * (-(X j j + 1) / (2 * X i j)) * X i j =
                (-(X j j + 1) / (2 * X i j)) * (2 * X i j) := by ring
            rw [this, div_mul_cancel₀ _ h2ne]
          linarith
      ext i j
      simp only [P, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
      by_cases hi : i ∈ S
      · by_cases hj : j ∈ S
        · simp [hi, hj]
        · simp only [hi, hj, and_false, ite_false]
          rw [hXs i j, hrow0 j i hj]
      · simp only [hi, false_and, ite_false]
        exact (hrow0 i j hi).symm
  -- Invariance under `cutExp P S r` for ALL `r > 1` and ALL `S : Finset (Fin n)` via `D X D`!
  have hinv (r : ℝ) (hr : 1 < r) (S : Finset (Fin n)) : ∀ X ∈ K, cutExp P S r X ∈ K := by
    rintro X ⟨hXs, hXp⟩
    have hr0 : 0 < r := by linarith
    let d : Fin n → ℝ := fun i => if i ∈ S then Real.sqrt r else (Real.sqrt r)⁻¹
    have hsr : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0.le
    have hsr_ne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr0).ne'
    have hinv_sr : (Real.sqrt r)⁻¹ ^ 2 = r⁻¹ := by rw [inv_pow, hsr]
    have hentry (i j : Fin n) : (cutExp P S r X) i j = d i * X i j * d j := by
      simp only [cutExp, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply,
        P, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_apply, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul, mem_compl, d]
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
      · simp only [hi, hj, ite_true, and_self, not_true_eq_false, ite_false, mul_zero, add_zero]
        have : Real.sqrt r * X i j * Real.sqrt r = Real.sqrt r ^ 2 * X i j := by ring
        rw [this, hsr]; ring
      · simp only [hi, hj, ite_true, ite_false, and_false, false_and, not_true_eq_false,
          mul_zero, add_zero]
        have : Real.sqrt r * X i j * (Real.sqrt r)⁻¹ = (Real.sqrt r * (Real.sqrt r)⁻¹) * X i j := by ring
        rw [this, mul_inv_cancel₀ hsr_ne, one_mul]
      · simp only [hi, hj, ite_true, ite_false, and_false, false_and, not_true_eq_false,
          mul_zero, add_zero]
        have : (Real.sqrt r)⁻¹ * X i j * Real.sqrt r = ((Real.sqrt r)⁻¹ * Real.sqrt r) * X i j := by ring
        rw [this, inv_mul_cancel₀ hsr_ne, one_mul]
      · simp only [hi, hj, ite_false, and_self, not_false_eq_true, ite_true, mul_zero, add_zero]
        have : (Real.sqrt r)⁻¹ * X i j * (Real.sqrt r)⁻¹ = (Real.sqrt r)⁻¹ ^ 2 * X i j := by ring
        rw [this, hinv_sr]; ring
    refine ⟨fun i j => by rw [hentry i j, hentry j i, hXs i j]; ring, fun z => ?_⟩
    have heq : ∑ i : Fin n, ∑ j : Fin n, z i * (cutExp P S r X) i j * z j =
        ∑ i : Fin n, ∑ j : Fin n, (d i * z i) * X i j * (d j * z j) := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [hentry i j]; ring
    rw [heq]; exact hXp (fun i => d i * z i)
  -- Vanishing of all `|T| ≥ 3` coherences follows immediately from Part 1 with `F = univ`!
  have hkill (T : Finset (Fin n)) (hT3 : 3 ≤ T.card) (X : Matrix (Fin n) (Fin n) ℝ) (hX : X ∈ K) :
      coherenceProj P T X = 0 := by
    have hinfeas : ¬ HasFeasibleCutWeights T Finset.univ := by
      rintro ⟨w, hw_pos, hw_sum, hw_cuts⟩
      obtain ⟨a, haT, b, hbT, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
      obtain ⟨c, hcT⟩ := Finset.card_pos.mp (show 0 < (T \ {a, b}).card by
        have hsub : ({a, b} : Finset (Fin n)) ⊆ T := by
          intro x hx; rcases mem_insert.mp hx with rfl | hx'
          · exact haT
          · rw [mem_singleton.mp hx']; exact hbT
        rw [card_sdiff_of_subset hsub, card_pair hab]; omega)
      have hc_not_ab : c ∉ ({a, b} : Finset (Fin n)) := (mem_sdiff.mp hcT).2
      have hcT' : c ∈ T := (mem_sdiff.mp hcT).1
      have hca : c ≠ a := fun h => hc_not_ab (by simp [h])
      have hcb : c ≠ b := fun h => hc_not_ab (by simp [h])
      have hwa : (1 / 2 : ℝ) ≤ w a := by
        have h1 := hw_cuts {a} (mem_univ _) ⟨a, mem_inter.mpr ⟨haT, mem_singleton_self a⟩⟩
          ⟨b, mem_sdiff.mpr ⟨hbT, by simp [hab.symm]⟩⟩
        have hunion : T ∩ {a} ∪ T \ {a} = T := by
          ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        have hpart : (∑ i ∈ T ∩ {a}, w i) + (∑ i ∈ T \ {a}, w i) = 1 := by
          rw [← sum_union disjoint_inf_sdiff, hunion, hw_sum]
        have heq : T ∩ {a} = {a} := by ext x; simp [haT]
        rw [heq, sum_singleton] at h1 hpart
        linarith
      have hwb : (1 / 2 : ℝ) ≤ w b := by
        have h1 := hw_cuts {b} (mem_univ _) ⟨b, mem_inter.mpr ⟨hbT, mem_singleton_self b⟩⟩
          ⟨a, mem_sdiff.mpr ⟨haT, by simp [hab]⟩⟩
        have hunion : T ∩ {b} ∪ T \ {b} = T := by
          ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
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
    exact universal_ambient_cut_obstruction hsys (show (1 : ℝ) < 2 by norm_num) T (by omega)
      Finset.univ hinfeas (fun S _ => hinv 2 (by norm_num) S) X hX
  -- Nonvanishing 2-slit coherence on every distinct pair `i ≠ j`!
  refine ⟨P, fun _ _ _ _ => rfl, hsys, hinv, hkill, fun i j hij => ?_⟩
  let u : Fin n → ℝ := fun k => if k = i ∨ k = j then 1 else 0
  let X : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun p q => u p * u q
  have hX_mem : X ∈ K := by
    refine ⟨fun p q => by simp [X, mul_comm], fun z => ?_⟩
    have hsq : ∑ p : Fin n, ∑ q : Fin n, z p * X p q * z q =
        (∑ p : Fin n, z p * u p) ^ 2 := by
      rw [sq, sum_mul]
      refine sum_congr rfl fun p _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun q _ => by simp only [X, Matrix.of_apply]; ring
    rw [hsq]; exact sq_nonneg _
  refine ⟨X, hX_mem, fun hzero => ?_⟩
  have hij_eq := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hzero
  have hcalc : (coherenceProj P {i, j} X) i j = 1 := by
    unfold coherenceProj
    rw [LinearMap.sum_apply, Matrix.sum_apply]
    have hterm (S : Finset (Fin n)) (hS : S ∈ ({i, j} : Finset (Fin n)).powerset) :
        ((((-1 : ℝ) ^ (({i, j} : Finset (Fin n)) \ S).card) • P S) X) i j =
          if S = {i, j} then 1 else 0 := by
      have hSub : S ⊆ {i, j} := mem_powerset.mp hS
      simp only [LinearMap.smul_apply, P, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, X, u]
      by_cases h : S = {i, j}
      · subst h; simp
      · have hnot : ¬ (i ∈ S ∧ j ∈ S) := by
          rintro ⟨hiS, hjS⟩
          apply h
          refine Subset.antisymm hSub ?_
          intro k hk
          rcases mem_insert.mp hk with rfl | hk'
          · exact hiS
          · rw [mem_singleton.mp hk']; exact hjS
        simp [h, hnot]
    rw [sum_congr rfl hterm, sum_ite_eq']
    simp
  rw [hcalc] at hij_eq
  norm_num at hij_eq

end
end AmbientCutClassification.Internal
