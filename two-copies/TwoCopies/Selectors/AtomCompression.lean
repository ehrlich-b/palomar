module

public import TwoCopies.Selectors.OrderCone

@[expose] public section

/-! Identify atoms with normalized rays and compute sharp joins by compression. -/

noncomputable section
open scoped BigOperators Polynomial Topology
open Filter EuclideanJordan

namespace TwoCopies.Selectors.Reconstruction

variable {V : Type} [OrderUnitSpace V] [FiniteDimensional ℝ V]

/-- Van de Wetering Propositions 10–11. Sum the
sharp spectral projections with positive coefficients to get a ceiling.
The ceiling of the midpoint of two sharps is their join, because any
positive multiple of a sharp has the same ceiling. -/
theorem sharp_ceiling_and_join (P : OrderProduct V) (L : LeftMaps P)
    (hresolution : ∀ x : V, atomicResolution P x)
    (hbelow : ∀ p a, sharp P p → orderEffect a →
      (a ≤ p ↔ P.sp p a = a ∧ P.sp a p = a))
    (hadd : ∀ p q, sharp P p → sharp P q → P.sp p q = 0 → sharp P (p + q)) :
    (∀ a, orderEffect a → ∃ p, sharpCeiling P a p) ∧
    ∃ join : SharpEffect P → SharpEffect P → SharpEffect P,
      ∀ p q, p.val ≤ (join p q).val ∧ q.val ≤ (join p q).val ∧
        ∀ s : SharpEffect P, p.val ≤ s.val → q.val ≤ s.val → (join p q).val ≤ s.val := by
  classical
  let _ : AddLeftMono V := ⟨fun a b c h => OrderUnitSpace.add_le_add_left b c h a⟩
  have hzero (x : V) (hx : orderEffect x) : P.sp x 0 = 0 := by
    rw [← L.on_effects x 0 hx OrderUnitSpace.isEffect_zero, map_zero]
  have hunit (x : V) (hx : orderEffect x) : L.map x (orderUnit V) = x := by
    have h := P.S6_compl x 0 hx OrderUnitSpace.isEffect_zero
      ((hzero x hx).trans (P.S4 x 0 hx OrderUnitSpace.isEffect_zero (hzero x hx)).symm)
    rw [sub_zero, P.S3 x hx] at h
    exact (L.on_effects x (orderUnit V) hx OrderUnitSpace.isEffect_unit).trans h
  have hmono (x : V) (hx : orderEffect x) : Monotone (L.map x) := by
    intro y z hyz
    apply OrderUnitSpace.le_of_sub_nonneg
    rw [← map_sub]
    exact L.positive x _ hx (OrderUnitSpace.sub_nonneg_of_le hyz)
  -- On effects, being below a sharp is the same as being fixed by its left map.
  have hfixed {s b : V} (hs : sharp P s) (hb : orderEffect b) :
      b ≤ s ↔ L.map s b = b := by
    constructor
    · intro h
      exact (L.on_effects s b hs.1 hb).trans ((hbelow s b hs hb).mp h).1
    · intro h
      calc
        b = L.map s b := h.symm
        _ ≤ L.map s (orderUnit V) := hmono s hs.1 hb.2
        _ = s := hunit s hs.1
  have hscaled {s b : V} {t : ℝ} (hs : sharp P s) (hb : orderEffect b)
      (ht : 0 < t) (hle : t • b ≤ s) : b ≤ s := by
    have htbe : orderEffect (t • b) :=
      ⟨OrderUnitSpace.smul_nonneg' ht.le hb.1, hle.trans hs.1.2⟩
    apply (hfixed hs hb).mpr
    apply smul_right_injective V ht.ne'
    simpa only [map_smul] using (hfixed hs htbe).mp hle
  -- The sum of the spectral projections with positive coefficients is the ceiling.
  have hceiling : ∀ a, orderEffect a → ∃ p, sharpCeiling P a p := by
    intro a ha
    obtain ⟨n, p, c, hp, horth, _, ha_sum, hnneg, _⟩ := hresolution a
    have hp_sharp (i : Fin n) : sharp P (p i) := ⟨(hp i).1, (hp i).2.1⟩
    have hcn (i : Fin n) : 0 ≤ c i := hnneg.mp ha.1 i
    have hsums (s : Finset (Fin n)) : sharp P (∑ i ∈ s, p i) := by
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty]
        exact ⟨OrderUnitSpace.isEffect_zero, hzero 0 OrderUnitSpace.isEffect_zero⟩
      | @insert i s hi hs =>
        rw [Finset.sum_insert hi]
        apply hadd _ _ (hp_sharp i) hs
        rw [← L.on_effects _ _ (hp_sharp i).1 hs.1, map_sum]
        exact Finset.sum_eq_zero fun j hj =>
          (L.on_effects _ _ (hp_sharp i).1 (hp_sharp j).1).trans
            (horth i j (by rintro rfl; exact hi hj))
    let s : Finset (Fin n) := Finset.univ.filter fun i => 0 < c i
    let r := ∑ i ∈ s, p i
    have hr : sharp P r := hsums s
    have hmem (i : Fin n) : i ∈ s ↔ 0 < c i := by simp [s]
    refine ⟨r, hr, (hfixed hr ha).mpr ?_, ?_⟩
    · rw [ha_sum, map_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [map_smul]
      by_cases hi : i ∈ s
      · rw [(hfixed hr (hp_sharp i).1).mp
          (Finset.single_le_sum (fun j _ => (hp_sharp j).1.1) hi)]
      · have hz : c i = 0 := le_antisymm (le_of_not_gt (fun h => hi ((hmem i).mpr h))) (hcn i)
        simp [hz]
    · intro q hq haq
      apply (hfixed hq hr.1).mpr
      change L.map q (∑ i ∈ s, p i) = _
      rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro i hi
      apply (hfixed hq (hp_sharp i).1).mp
      apply hscaled hq (hp_sharp i).1 ((hmem i).mp hi)
      rw [ha_sum] at haq
      exact (Finset.single_le_sum (fun j _ => OrderUnitSpace.smul_nonneg' (hcn j) (hp_sharp j).1.1)
        (Finset.mem_univ i)).trans haq
  -- A finite spanning subfamily suffices to find a sharp bound for a whole family of effects.
  have hsup (A : Set V) (hA : ∀ x ∈ A, orderEffect x) :
      ∃ r : SharpEffect P, (∀ x ∈ A, x ≤ r.val) ∧
        ∀ s : SharpEffect P, (∀ x ∈ A, x ≤ s.val) → r.val ≤ s.val := by
    obtain ⟨F, hF, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset A).mp
      (IsNoetherian.noetherian (Submodule.span ℝ A))
    let u : V := ∑ x ∈ F, x
    have hu : 0 ≤ u := Finset.sum_nonneg fun x hx => (hA x (hF hx)).1
    obtain ⟨d, hd, hdu⟩ := OrderUnitSpace.archimedean u
    let c : ℝ := d + 1
    have hc : 0 < c := add_pos_of_nonneg_of_pos hd zero_lt_one
    have hpos : 0 < c⁻¹ := inv_pos.mpr hc
    have hbound : u ≤ c • orderUnit V := hdu.trans
      (OrderUnitSpace.smul_le_smul_of_le_of_nonneg (le_add_of_nonneg_right zero_le_one)
        OrderUnitSpace.ousUnit_nonneg)
    let b : V := c⁻¹ • u
    have hb : orderEffect b := by
      refine ⟨OrderUnitSpace.smul_nonneg' hpos.le hu, ?_⟩
      have h := OrderUnitSpace.smul_nonneg_mono c⁻¹ hpos.le hbound
      simpa only [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] using h
    obtain ⟨r, hr, hbr, hrmin⟩ := hceiling b hb
    have hker : Submodule.span ℝ A ≤ LinearMap.ker (L.map r - LinearMap.id) := by
      rw [hspan]
      refine Submodule.span_le.mpr ?_
      intro x hx
      have hxe := hA x (hF hx)
      change L.map r x - x = 0
      apply sub_eq_zero.mpr
      apply (hfixed hr hxe).mp
      apply hscaled hr hxe hpos
      exact (OrderUnitSpace.smul_nonneg_mono c⁻¹ hpos.le
        (Finset.single_le_sum (fun y hy => (hA y (hF hy)).1) hx)).trans hbr
    refine ⟨⟨r, hr⟩, ?_, ?_⟩
    · intro x hx
      apply (hfixed hr (hA x hx)).mpr
      have h := hker (Submodule.subset_span hx)
      rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at h
    · intro s hs
      apply hrmin s.val s.property
      apply (hfixed s.property hb).mpr
      dsimp [b, u]
      rw [map_smul, map_sum]
      exact congrArg (fun y : V => c⁻¹ • y) <|
        Finset.sum_congr rfl fun x hx => (hfixed s.property (hA x (hF hx))).mp (hs x (hF hx))
  have hpair (p q : SharpEffect P) : ∃ r : SharpEffect P, p.val ≤ r.val ∧ q.val ≤ r.val ∧
      ∀ s : SharpEffect P, p.val ≤ s.val → q.val ≤ s.val → r.val ≤ s.val := by
    have hA : ∀ x ∈ ({p.val, q.val} : Set V), orderEffect x := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
        using And.intro p.property.1 q.property.1
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
      and_assoc, and_imp] using hsup _ hA
  choose j hj using hpair
  exact ⟨hceiling, j, hj⟩

/-- Van de Wetering Lemma 17 and Proposition 18.
Use spectral ceilings to show that the interval below an atom is a ray;
conversely, decompose an extreme positive vector and retain its single
nonzero spectral term. A nonzero sharp has norm one by its left map. -/
theorem atoms_are_normalized_rays (P : OrderProduct V) (L : LeftMaps P)
    (hnorm : OrderNorm V) (hresolution : ∀ x : V, atomicResolution P x)
    (hceil : ∀ a, orderEffect a → ∃ p, sharpCeiling P a p)
    (hright : ∀ a, orderEffect a → L.map a (orderUnit V) = a)
    (hbelow : ∀ p a, sharp P p → orderEffect a →
      (a ≤ p ↔ P.sp p a = a ∧ P.sp a p = a)) :
    ∀ p, atomicSharp P p ↔ extremeRay p ∧ ‖p‖ = 1 := by
  classical
  have : IsOrderedAddMonoid V :=
    { add_le_add_left := fun a b hab z => by
        rw [add_comm a z, add_comm b z]
        exact OrderUnitSpace.add_le_add_left a b hab z }
  have : PosSMulMono ℝ V := ⟨fun r hr _ _ hab => OrderUnitSpace.smul_nonneg_mono r hr hab⟩
  have hmono (q : V) (hq : orderEffect q) : Monotone (L.map q) := by
    intro x y hxy
    have h := L.positive q (y - x) hq (sub_nonneg.mpr hxy)
    rwa [map_sub, sub_nonneg] at h
  have hfixed (q : V) (hq : sharp P q) : L.map q q = q :=
    (L.on_effects q q hq.1 hq.1).trans hq.2
  -- An effect on the span of a sharp is fixed on both sides by that sharp.
  have hscale_le (q : V) (hq : sharp P q) (r : ℝ)
      (hx : orderEffect (r • q)) : r • q ≤ q := by
    let q' := orderUnit V - q
    have hq' : orderEffect q' := ⟨sub_nonneg.mpr hq.1.2, sub_le_self _ hq.1.1⟩
    have hcompl (a : V) (ha : orderEffect a) : P.sp a q' = a - P.sp a q := by
      rw [← L.on_effects a q' ha hq', ← L.on_effects a q ha hq.1]
      change L.map a (orderUnit V - q) = _
      rw [map_sub, hright a ha]
    have hqzero : P.sp q q' = 0 := by rw [hcompl q hq.1, hq.2, sub_self]
    have hz : L.map q' q = 0 :=
      (L.on_effects q' q hq' hq.1).trans (P.S4 q q' hq.1 hq' hqzero)
    have hxzero : P.sp (r • q) q' = 0 :=
      P.S4 q' _ hq' hx (by rw [← L.on_effects q' _ hq' hx, map_smul, hz, smul_zero])
    rw [hcompl _ hx, sub_eq_zero] at hxzero
    refine (hbelow q _ hq hx).2 ⟨?_, hxzero.symm⟩
    rw [← L.on_effects q _ hq.1 hx, map_smul, hfixed q hq]
  have heffect_norm (q : V) (hq : orderEffect q) : ‖q‖ ≤ 1 := by
    have hu : 0 ≤ orderUnit V := OrderUnitSpace.ousUnit_nonneg
    apply (hnorm q 1 zero_le_one).2
    simpa only [one_smul] using And.intro ((neg_nonpos.mpr hu).trans hq.1) hq.2
  have hsharp_norm (q : V) (hq : sharp P q) (hne : q ≠ 0) : ‖q‖ = 1 := by
    refine le_antisymm (heffect_norm q hq.1) ?_
    -- Bound the left map on the unit sphere, then test it on its fixed vector q.
    let T : V →L[ℝ] V := (L.map q).toContinuousLinearMap
    have hbound : ‖T‖ ≤ ‖q‖ := by
      refine ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg q) ?_
      intro x hx
      have hxu := (hnorm x 1 zero_le_one).1 hx.le
      rw [one_smul] at hxu
      have hup := hmono q hq.1 hxu.2
      have hlo := hmono q hq.1 hxu.1
      rw [hright q hq.1] at hup
      rw [map_neg, hright q hq.1] at hlo
      have hqu := ((hnorm q ‖q‖ (norm_nonneg q)).1 le_rfl).2
      exact (hnorm _ _ (norm_nonneg q)).2 ⟨(neg_le_neg hqu).trans hlo, hup.trans hqu⟩
    have hTq : T q = q := hfixed q hq
    refine le_trans ?_ hbound
    exact one_le_of_le_mul_right₀ (norm_pos_iff.mpr hne) (by simpa only [hTq] using T.le_opNorm q)
  have hterm {n : ℕ} {x : V} {a : Fin n → V} {c : Fin n → ℝ}
      (ha : ∀ i, atomicSharp P (a i)) (hc : ∀ i, 0 ≤ c i)
      (hsum : x = ∑ j, c j • a j) (i : Fin n) : c i • a i ≤ x := by
    rw [hsum]
    exact Finset.single_le_sum (fun j _ => smul_nonneg (hc j) (ha j).1.1) (Finset.mem_univ i)
  intro p
  constructor
  · intro hp
    obtain ⟨hp_eff, hp_idem, hpne, hp_min⟩ := hp
    have hp' : sharp P p := ⟨hp_eff, hp_idem⟩
    refine ⟨⟨hp_eff.1, hpne, ?_⟩, hsharp_norm p hp' hpne⟩
    intro b hb hbp
    obtain ⟨n, a, c, ha, _, _, hsum, hpos, _⟩ := hresolution b
    have hc := hpos.mp hb
    -- The ceiling of each nonzero term is its atom, and lies below p.
    have hsupport (i : Fin n) (hi : c i ≠ 0) : a i = p := by
      have hxp := (hterm ha hc hsum i).trans hbp
      obtain ⟨ha_eff, ha_idem, hane, ha_min⟩ := ha i
      have hx : orderEffect (c i • a i) :=
        ⟨smul_nonneg (hc i) ha_eff.1, hxp.trans hp_eff.2⟩
      have ha' : sharp P (a i) := ⟨ha_eff, ha_idem⟩
      obtain ⟨q, hq, hxq, hmin⟩ := hceil _ hx
      have hqa : q = a i := by
        refine (ha_min q hq.1 hq.2 (hmin (a i) ha' (hscale_le (a i) ha' (c i) hx))).resolve_left ?_
        intro heq
        rw [heq] at hxq
        exact smul_ne_zero hi hane (le_antisymm hxq hx.1)
      have hap : a i ≤ p := hqa ▸ hmin p hp' hxp
      exact (hp_min (a i) ha_eff ha_idem hap).resolve_left hane
    refine ⟨∑ i, c i, Finset.sum_nonneg (fun i _ => hc i), ?_⟩
    rw [hsum, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : c i = 0
    · simp only [hi, zero_smul]
    · rw [hsupport i hi]
  · rintro ⟨⟨hp, hpne, hray⟩, hpnorm⟩
    obtain ⟨n, a, c, ha, _, _, hsum, hpos, _⟩ := hresolution p
    have hc := hpos.mp hp
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
      by_contra! hz
      exact hpne (by simpa only [hz, zero_smul, Finset.sum_const_zero] using hsum)
    obtain ⟨t, ht, hta⟩ := hray _ (smul_nonneg (hc i) (ha i).1.1) (hterm ha hc hsum i)
    have ha' : sharp P (a i) := ⟨(ha i).1, (ha i).2.1⟩
    have hct : c i = t := by
      simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc i), abs_of_nonneg ht,
        hsharp_norm (a i) ha' (ha i).2.2.1, hpnorm, mul_one] using
        congrArg (fun x : V => ‖x‖) hta
    rw [← hct] at hta
    have heq : a i = p := smul_right_injective V hi hta
    exact heq ▸ ha i

omit [FiniteDimensional ℝ V] in
/-- Build a scaled reciprocal effect in the atomic resolution. The effects commute and
multiply to a positive scalar unit. -/
theorem strictly_positive_left_map_equiv_1 (P : OrderProduct V) (L : LeftMaps P)
    (hscale : ∀ a, orderEffect a → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → L.map (t • a) = t • L.map a)
    (a : V) (ha : orderEffect a)
    {n : ℕ} (p : Fin n → V) (c : Fin n → ℝ)
    (hatom : ∀ i, atomicSharp P (p i)) (ho : ∀ i j, i ≠ j → P.sp (p i) (p j) = 0)
    (htotal : (∑ i, p i) = orderUnit V) (haeq : a = ∑ i, c i • p i)
    (hc : ∀ i, 0 < c i) :
    ∃ (b : V) (t : ℝ), orderEffect b ∧ 0 < t ∧ t ≤ 1 ∧
      P.sp a b = t • orderUnit V ∧ P.sp b a = t • orderUnit V := by
  classical
  let s : ℝ := ∑ i : Fin n, (c i)⁻¹
  let t : ℝ := (1 + s)⁻¹
  let d : Fin n → ℝ := fun i => t * (c i)⁻¹
  let b : V := ∑ i, d i • p i
  have hs : 0 ≤ s := by
    dsimp [s]
    exact Finset.sum_nonneg fun i hi => inv_nonneg.mpr (le_of_lt (hc i))
  have htpos : 0 < t := by
    dsimp [t]
    positivity
  have htid : t * (1 + s) = 1 := by
    dsimp [t]
    exact inv_mul_cancel₀ (by linarith : (1 + s) ≠ 0)
  have htle : t ≤ 1 := by
    have hmul : 0 ≤ t * s := mul_nonneg htpos.le hs
    nlinarith
  have hp0 (i : Fin n) : 0 ≤ p i := by
    have hp := (hatom i).1
    change 0 ≤ p i ∧ p i ≤ orderUnit V at hp
    exact hp.1
  have hsi (i : Fin n) : (c i)⁻¹ ≤ s := by
    dsimp [s]
    exact Finset.single_le_sum
      (fun j hj => inv_nonneg.mpr (le_of_lt (hc j))) (Finset.mem_univ i)
  have htci (i : Fin n) : t ≤ c i := by
    have hden : 0 < 1 + s := by linarith
    have hprod : 1 ≤ c i * (1 + s) := by
      have hmul := mul_le_mul_of_nonneg_left (hsi i) (le_of_lt (hc i))
      have hinv : c i * (c i)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt (hc i))
      calc
        1 = c i * (c i)⁻¹ := hinv.symm
        _ ≤ c i * s := hmul
        _ ≤ c i * (1 + s) := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (hc i))
    by_contra h
    have hct : c i < t := lt_of_not_ge h
    have hlt := mul_lt_mul_of_pos_right hct hden
    nlinarith [htid]
  have hdnonneg (i : Fin n) : 0 ≤ d i := by
    dsimp [d]
    exact mul_nonneg htpos.le (inv_nonneg.mpr (le_of_lt (hc i)))
  have hdle (i : Fin n) : d i ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right (htci i)
      (inv_nonneg.mpr (le_of_lt (hc i)))
    have hinv : c i * (c i)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt (hc i))
    dsimp [d]
    calc
      t * (c i)⁻¹ ≤ c i * (c i)⁻¹ := hmul
      _ = 1 := hinv
  have sum_nonneg_fin : ∀ (s : Finset (Fin n)) (f : Fin n → V),
      (∀ i ∈ s, 0 ≤ f i) → 0 ≤ ∑ i ∈ s, f i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro f hf
        change 0 ≤ (0 : V)
        exact le_rfl
    | @insert i s hi ih =>
        intro f hf
        rw [Finset.sum_insert hi]
        exact OrderUnitSpace.add_nonneg (hf i (Finset.mem_insert_self i s))
          (ih f (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
  have sum_split (f : Fin n → V) (s : Finset (Fin n)) :
      (∑ i : Fin n, f i) = (∑ i ∈ s, f i) + (∑ i ∈ Finset.univ \ s, f i) := by
    classical
    calc
      (∑ i : Fin n, f i) = ∑ i ∈ (s ∪ (Finset.univ \ s)), f i := by
        rw [Finset.union_sdiff_of_subset (Finset.subset_univ s)]
      _ = (∑ i ∈ s, f i) + (∑ i ∈ Finset.univ \ s, f i) :=
        Finset.sum_union Finset.disjoint_sdiff
  have partial_effect (f : Fin n → V) (htot : orderEffect (∑ i : Fin n, f i))
      (hnonneg : ∀ i, 0 ≤ f i) (s : Finset (Fin n)) :
      orderEffect (∑ i ∈ s, f i) := by
    have hpos := sum_nonneg_fin s f (fun i hi => hnonneg i)
    have hrest := sum_nonneg_fin (Finset.univ \ s) f (fun i hi => hnonneg i)
    have hle : (∑ i ∈ s, f i) ≤ ∑ i : Fin n, f i := by
      rw [sum_split f s]
      exact OrderUnitSpace.le_add_of_nonneg_right hrest
    have ht := htot
    change 0 ≤ (∑ i : Fin n, f i) ∧ (∑ i : Fin n, f i) ≤ orderUnit V at ht
    change 0 ≤ (∑ i ∈ s, f i) ∧ (∑ i ∈ s, f i) ≤ orderUnit V
    exact ⟨hpos, le_trans hle ht.2⟩
  have hbpos : 0 ≤ b := by
    dsimp [b]
    exact sum_nonneg_fin Finset.univ (fun i => d i • p i)
      (fun i hi => OrderUnitSpace.smul_nonneg' (hdnonneg i) (hp0 i))
  have hbcomp : 0 ≤ orderUnit V - b := by
    have hsum : orderUnit V - b = ∑ i, (1 - d i) • p i := by
      dsimp [b]
      rw [← htotal, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      exact (by
        have h := (sub_smul (1 : ℝ) (d i) (p i)).symm
        simpa using h)
    rw [hsum]
    exact sum_nonneg_fin Finset.univ (fun i => (1 - d i) • p i)
      (fun i hi => OrderUnitSpace.smul_nonneg' (sub_nonneg.mpr (hdle i)) (hp0 i))
  have hble : b ≤ orderUnit V := OrderUnitSpace.le_of_sub_nonneg hbcomp
  have hb : orderEffect b := by
    change 0 ≤ b ∧ b ≤ orderUnit V
    exact ⟨hbpos, hble⟩
  have hbexp : b = ∑ i : Fin n, d i • p i := rfl
  have hLpi_b (i : Fin n) : L.map (p i) b = d i • p i := by
    rw [hbexp, map_sum]
    simp only [map_smul]
    rw [Finset.sum_eq_single i]
    · rw [L.on_effects (p i) (p i) (hatom i).1 (hatom i).1]
      simp [d, (hatom i).2.1]
    · intro j hj hji
      rw [L.on_effects (p i) (p j) (hatom i).1 (hatom j).1, ho i j (Ne.symm hji)]
      simp
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hLpi_a (i : Fin n) : L.map (p i) a = c i • p i := by
    rw [haeq, map_sum]
    simp only [map_smul]
    rw [Finset.sum_eq_single i]
    · rw [L.on_effects (p i) (p i) (hatom i).1 (hatom i).1]
      rw [(hatom i).2.1]
    · intro j hj hji
      rw [L.on_effects (p i) (p j) (hatom i).1 (hatom j).1, ho i j (Ne.symm hji)]
      simp
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have haTotal : orderEffect (∑ i : Fin n, c i • p i) := by
    rw [← haeq]
    exact ha
  have hbTotal : orderEffect (∑ i : Fin n, d i • p i) := by
    rw [← hbexp]
    exact hb
  have ha0 : 0 ≤ a := by
    change 0 ≤ a ∧ a ≤ orderUnit V at ha
    exact ha.1
  have hApos (i : Fin n) : 0 ≤ c i • p i := by
    calc
      0 ≤ L.map (p i) a := L.positive (p i) a (hatom i).1 ha0
      _ = c i • p i := hLpi_a i
  have hAeff (i : Fin n) : orderEffect (c i • p i) := by
    have hsp : P.sp (p i) a = c i • p i :=
      (L.on_effects (p i) a (hatom i).1 ha).symm.trans (hLpi_a i)
    rw [← hsp]
    exact P.closed (p i) a (hatom i).1 ha
  have hBnonneg (i : Fin n) : 0 ≤ d i • p i :=
    OrderUnitSpace.smul_nonneg' (hdnonneg i) (hp0 i)
  have hBeff (i : Fin n) : orderEffect (d i • p i) := by
    change 0 ≤ d i • p i ∧ d i • p i ≤ orderUnit V
    refine ⟨hBnonneg i, ?_⟩
    have hpE := (hatom i).1
    change 0 ≤ p i ∧ p i ≤ orderUnit V at hpE
    have hdiff : 0 ≤ p i - d i • p i := by
      have h := OrderUnitSpace.smul_nonneg' (sub_nonneg.mpr (hdle i)) (hp0 i)
      simpa [sub_smul] using h
    exact (OrderUnitSpace.le_of_sub_nonneg hdiff).trans hpE.2
  have scaleFirst (x : V) (hx : orderEffect x) (r : ℝ) (hr : 0 ≤ r)
      (hrx : orderEffect (r • x)) (y : V) :
      L.map (r • x) y = r • L.map x y := by
    by_cases hle : r ≤ 1
    · exact congrArg (fun f : V →ₗ[ℝ] V => f y) (hscale x hx r hr hle)
    · have hgt : 1 < r := lt_of_not_ge hle
      have hrpos : 0 < r := lt_trans zero_lt_one hgt
      have hinvpos : 0 < r⁻¹ := inv_pos.mpr hrpos
      have hinvle : r⁻¹ ≤ 1 := by
        by_contra hn
        have hInvgt : 1 < r⁻¹ := lt_of_not_ge hn
        have hm := mul_lt_mul_of_pos_right hInvgt hrpos
        have hcancel : r⁻¹ * r = 1 := inv_mul_cancel₀ hrpos.ne'
        nlinarith
      have hsmall := hscale (r • x) hrx r⁻¹ hinvpos.le hinvle
      have hvec : r⁻¹ • (r • x) = x := by
        rw [smul_smul, inv_mul_cancel₀ hrpos.ne', one_smul]
      have hlin : L.map x = r⁻¹ • L.map (r • x) := by
        calc
          L.map x = L.map (r⁻¹ • (r • x)) := by rw [hvec]
          _ = r⁻¹ • L.map (r • x) := hsmall
      have heval := congrArg (fun f : V →ₗ[ℝ] V => f y) hlin
      have hmul := congrArg (fun z : V => r • z) heval
      simpa [smul_smul, mul_inv_cancel₀ hrpos.ne'] using hmul.symm
  have hbase (i j : Fin n) : P.sp (p i) (p j) = P.sp (p j) (p i) := by
    by_cases hij : i = j
    · subst j
      rfl
    · have hz := ho i j hij
      have hr := P.S4 (p i) (p j) (hatom i).1 (hatom j).1 hz
      calc
        P.sp (p i) (p j) = 0 := hz
        _ = P.sp (p j) (p i) := hr.symm
  have hLbase (i j : Fin n) : L.map (p i) (p j) = L.map (p j) (p i) := by
    rw [L.on_effects (p i) (p j) (hatom i).1 (hatom j).1,
      L.on_effects (p j) (p i) (hatom j).1 (hatom i).1]
    exact hbase i j
  have scaled_compat (i j : Fin n) (r : ℝ) (hr : 0 ≤ r)
      (hrx : orderEffect (r • p i)) :
      P.sp (r • p i) (d j • p j) = P.sp (d j • p j) (r • p i) := by
    rw [← L.on_effects (r • p i) (d j • p j) hrx (hBeff j),
      ← L.on_effects (d j • p j) (r • p i) (hBeff j) hrx]
    calc
      L.map (r • p i) (d j • p j) = d j • L.map (r • p i) (p j) := by rw [map_smul]
      _ = d j • (r • L.map (p i) (p j)) := by
        rw [scaleFirst (p i) (hatom i).1 r hr hrx (p j)]
      _ = (d j * r) • L.map (p i) (p j) := by rw [smul_smul]
      _ = (r * d j) • L.map (p j) (p i) := by rw [mul_comm, hLbase]
      _ = r • (d j • L.map (p j) (p i)) := by rw [smul_smul]
      _ = r • L.map (d j • p j) (p i) := by
        rw [scaleFirst (p j) (hatom j).1 (d j) (hdnonneg j) (hBeff j) (p i)]
      _ = L.map (d j • p j) (r • p i) := by rw [map_smul]
  have hzeroRight (x : V) (hx : orderEffect x) : P.sp x 0 = 0 := by
    have hz : orderEffect (0 : V) := OrderUnitSpace.isEffect_zero
    rw [← L.on_effects x 0 hx hz]
    simp
  have hzeroLeft (x : V) (hx : orderEffect x) : P.sp 0 x = 0 := by
    have hz : orderEffect (0 : V) := OrderUnitSpace.isEffect_zero
    exact P.S4 x 0 hx hz (hzeroRight x hx)
  have compat_sum (x : V) (hx : orderEffect x) (f : Fin n → V)
      (htot : orderEffect (∑ i : Fin n, f i)) (hnonneg : ∀ i, 0 ≤ f i)
      (heff : ∀ i, orderEffect (f i))
      (hpairs : ∀ i, P.sp x (f i) = P.sp (f i) x) (s : Finset (Fin n)) :
      P.sp x (∑ i ∈ s, f i) = P.sp (∑ i ∈ s, f i) x := by
    classical
    induction s using Finset.induction_on with
    | empty =>
        rw [Finset.sum_empty]
        exact (hzeroRight x hx).trans (hzeroLeft x hx).symm
    | @insert i s hi ih =>
        rw [Finset.sum_insert hi]
        exact P.S6_sum x (f i) (∑ j ∈ s, f j) hx (heff i)
          (partial_effect f htot hnonneg s)
          (by simpa [Finset.sum_insert hi] using partial_effect f htot hnonneg (insert i s))
          (hpairs i) ih
  have hpairA (i j : Fin n) :
      P.sp (c i • p i) (d j • p j) = P.sp (d j • p j) (c i • p i) :=
    scaled_compat i j (c i) (le_of_lt (hc i)) (hAeff i)
  have hpairP (i j : Fin n) :
      P.sp (p i) (d j • p j) = P.sp (d j • p j) (p i) := by
    have h := scaled_compat i j 1 (by norm_num) (by simpa using (hatom i).1)
    simpa using h
  have hcompatA (i : Fin n) :
      P.sp (c i • p i) b = P.sp b (c i • p i) := by
    have h := compat_sum (c i • p i) (hAeff i) (fun j => d j • p j)
      hbTotal hBnonneg hBeff (hpairA i) Finset.univ
    simpa [hbexp] using h
  have hcompatP (i : Fin n) : P.sp (p i) b = P.sp b (p i) := by
    have h := compat_sum (p i) (hatom i).1 (fun j => d j • p j)
      hbTotal hBnonneg hBeff (hpairP i) Finset.univ
    simpa [hbexp] using h
  have hcompatBA : P.sp b a = P.sp a b := by
    have h := compat_sum b hb (fun i => c i • p i) haTotal hApos
      hAeff (fun i => (hcompatA i).symm) Finset.univ
    simpa [haeq] using h
  have hBa_i (i : Fin n) : L.map b (p i) = d i • p i := by
    calc
      L.map b (p i) = P.sp b (p i) := L.on_effects b (p i) hb (hatom i).1
      _ = P.sp (p i) b := (hcompatP i).symm
      _ = d i • p i := by
        exact (L.on_effects (p i) b (hatom i).1 hb).symm.trans (hLpi_b i)
  have hEvalBa : L.map b a = ∑ i : Fin n, c i • L.map b (p i) := by
    rw [haeq, map_sum]
    simp
  have hcd (i : Fin n) : c i * d i = t := by
    dsimp [d]
    calc
      c i * (t * (c i)⁻¹) = t * (c i * (c i)⁻¹) := by ring
      _ = t := by rw [mul_inv_cancel₀ (ne_of_gt (hc i)), mul_one]
  have hprodBA : P.sp b a = t • orderUnit V := by
    calc
      P.sp b a = L.map b a := (L.on_effects b a hb ha).symm
      _ = ∑ i : Fin n, c i • L.map b (p i) := hEvalBa
      _ = ∑ i, t • p i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hBa_i, smul_smul, hcd]
      _ = t • (∑ i : Fin n, p i) := by rw [Finset.smul_sum]
      _ = t • orderUnit V := by rw [htotal]
  have hprodAB : P.sp a b = t • orderUnit V := hcompatBA.symm.trans hprodBA
  exact ⟨b, t, hb, htpos, htle, hprodAB, hprodBA⟩

omit [FiniteDimensional ℝ V] in
/-- Lift the two associative identities for reciprocal effects to inverse linear maps on the
span of effects. -/
theorem strictly_positive_left_map_equiv_2 (P : OrderProduct V) (L : LeftMaps P)
    (hunit : L.map (orderUnit V) = 1)
    (hscale : ∀ a, orderEffect a → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → L.map (t • a) = t • L.map a)
    (a b : V) (ha : orderEffect a) (hb : orderEffect b)
    (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1)
    (hab : P.sp a b = t • orderUnit V) (hba : P.sp b a = t • orderUnit V) :
    (L.map a).comp (t⁻¹ • L.map b) = LinearMap.id ∧
      (t⁻¹ • L.map b).comp (L.map a) = LinearMap.id := by
  have hunitEff : orderEffect (orderUnit V) := OrderUnitSpace.isEffect_unit
  have ht0 : 0 ≤ t := le_of_lt ht
  have htsEff : orderEffect (t • orderUnit V) := by
    refine ⟨OrderUnitSpace.smul_nonneg' ht0 OrderUnitSpace.ousUnit_nonneg, ?_⟩
    calc
      t • orderUnit V ≤ 1 • orderUnit V :=
        OrderUnitSpace.smul_le_smul_of_le_of_nonneg ht' OrderUnitSpace.ousUnit_nonneg
      _ = orderUnit V := one_smul ℝ (orderUnit V)
  have hscaled : L.map (t • orderUnit V) = t • (LinearMap.id : V →ₗ[ℝ] V) := by
    calc
      L.map (t • orderUnit V) = t • L.map (orderUnit V) :=
        hscale (orderUnit V) hunitEff t ht0 ht'
      _ = t • (LinearMap.id : V →ₗ[ℝ] V) := by rw [hunit, Module.End.one_eq_id]
  have hspScalar (c : V) (hc : orderEffect c) :
      P.sp (t • orderUnit V) c = t • c := by
    calc
      P.sp (t • orderUnit V) c = L.map (t • orderUnit V) c :=
        (L.on_effects (t • orderUnit V) c htsEff hc).symm
      _ = (t • (LinearMap.id : V →ₗ[ℝ] V)) c := congrArg (fun f => f c) hscaled
      _ = t • c := by simp
  have hcomm : P.sp a b = P.sp b a := hab.trans hba.symm
  have hleftOn (c : V) (hc : orderEffect c) :
      (L.map a).comp (t⁻¹ • L.map b) c = c := by
    have hprod : L.map a (L.map b c) = t • c := by
      calc
        L.map a (L.map b c) = P.sp a (P.sp b c) := by
          calc
            L.map a (L.map b c) = L.map a (P.sp b c) :=
              congrArg (L.map a) (L.on_effects b c hb hc)
            _ = P.sp a (P.sp b c) := L.on_effects a (P.sp b c) ha (P.closed b c hb hc)
        _ = P.sp (P.sp a b) c := P.S5 a b c ha hb hc hcomm
        _ = P.sp (t • orderUnit V) c := by rw [hab]
        _ = t • c := hspScalar c hc
    calc
      (L.map a).comp (t⁻¹ • L.map b) c = L.map a (t⁻¹ • L.map b c) := rfl
      _ = t⁻¹ • L.map a (L.map b c) := by
        rw [map_smul]
      _ = t⁻¹ • (t • c) := by rw [hprod]
      _ = c := by rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  have hrightOn (c : V) (hc : orderEffect c) :
      (t⁻¹ • L.map b).comp (L.map a) c = c := by
    have hprod : L.map b (L.map a c) = t • c := by
      calc
        L.map b (L.map a c) = P.sp b (P.sp a c) := by
          calc
            L.map b (L.map a c) = L.map b (P.sp a c) :=
              congrArg (L.map b) (L.on_effects a c ha hc)
            _ = P.sp b (P.sp a c) := L.on_effects b (P.sp a c) hb (P.closed a c ha hc)
        _ = P.sp (P.sp b a) c := P.S5 b a c hb ha hc hcomm.symm
        _ = P.sp (t • orderUnit V) c := by rw [hba]
        _ = t • c := hspScalar c hc
    calc
      (t⁻¹ • L.map b).comp (L.map a) c = t⁻¹ • L.map b (L.map a c) := by simp
      _ = t⁻¹ • (t • c) := by rw [hprod]
      _ = c := by rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  constructor
  · exact OrderUnitSpace.linearMap_eq_of_eq_on_effects
      ((L.map a).comp (t⁻¹ • L.map b)) LinearMap.id hleftOn
  · exact OrderUnitSpace.linearMap_eq_of_eq_on_effects
      ((t⁻¹ • L.map b).comp (L.map a)) LinearMap.id hrightOn

/-- Van de Wetering Proposition 8 in one frame.
Clear denominators to apply S5 to a strictly positive effect and its
spectral reciprocal. Extend from effects to the entire space. -/
theorem strictly_positive_left_map_equiv (P : OrderProduct V) (L : LeftMaps P)
    (hunit : L.map (orderUnit V) = 1)
    (hscale : ∀ a, orderEffect a → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → L.map (t • a) = t • L.map a)
    (hresolution : ∀ x : V, atomicResolution P x) :
    ∀ a, orderEffect a → strictlyPositive a →
      ∃ g : V ≃ₗ[ℝ] V, g.toLinearMap = L.map a ∧ ∀ x, 0 ≤ g x ↔ 0 ≤ x := by
  intro a ha hs
  obtain ⟨n, p, c, hp, ho, hu, heq, _, hstrict⟩ := hresolution a
  obtain ⟨b, t, hb, ht, ht', hab, hba⟩ :=
    strictly_positive_left_map_equiv_1 P L hscale a ha p c hp ho hu heq (hstrict.mp hs)
  obtain ⟨hfg, hgf⟩ := strictly_positive_left_map_equiv_2 P L hunit hscale
    a b ha hb t ht ht' hab hba
  let f := L.map a
  let k : V →ₗ[ℝ] V := t⁻¹ • L.map b
  have rightInv : Function.RightInverse k f := fun x => DFunLike.congr_fun hfg x
  have leftInv : Function.LeftInverse k f := fun x => DFunLike.congr_fun hgf x
  let g := LinearEquiv.ofBijective f ⟨leftInv.injective, rightInv.surjective⟩
  refine ⟨g, rfl, fun x => ⟨?_, L.positive a x ha⟩⟩
  intro hx
  have hk : 0 ≤ k (f x) := OrderUnitSpace.smul_nonneg' (inv_nonneg.mpr ht.le)
    (L.positive b (f x) hb hx)
  rwa [leftInv x] at hk

/-- Van de Wetering Corollaries 18–19. Positive
order isomorphisms preserve extreme rays. Approximate a by strictly
positive effects, normalize each nonzero output, and use the closedness
of atoms (equivalently the norm-one sharp rank-one projections). -/
theorem compress_atom (P : OrderProduct V) (L : LeftMaps P)
    (hnorm : OrderNorm V) (hatom : ∀ p, atomicSharp P p ↔ extremeRay p ∧ ‖p‖ = 1)
    (hauto : ∀ a, orderEffect a → strictlyPositive a →
      ∃ g : V ≃ₗ[ℝ] V, g.toLinearMap = L.map a ∧ ∀ x, 0 ≤ g x ↔ 0 ≤ x)
    (a : V) (ha : orderEffect a) (q : Atom P) :
    P.sp a q.val = 0 ∨ ∃ r : Atom P, sharpCeiling P (P.sp a q.val) r.val := by
  have hzero : orderEffect (0 : V) := OrderUnitSpace.isEffect_zero
  have hunit : orderEffect (orderUnit V) := OrderUnitSpace.isEffect_unit
  have hright {b : V} (hb : orderEffect b) : L.map b (orderUnit V) = b := by
    have hz : P.sp b 0 = 0 := by rw [← L.on_effects b 0 hb hzero, map_zero]
    rw [L.on_effects _ _ hb hunit]
    simpa only [sub_zero, P.S3 b hb] using
      P.S6_compl b 0 hb hzero (hz.trans (P.S4 b 0 hb hzero hz).symm)
  have hmono {b : V} (hb : orderEffect b) : Monotone (L.map b) := by
    intro x y hxy
    apply OrderUnitSpace.le_of_sub_nonneg
    rw [← map_sub]
    exact L.positive _ _ hb (OrderUnitSpace.sub_nonneg_of_le hxy)
  have hcompl {b : V} (hb : orderEffect b) : orderEffect (orderUnit V - b) := by
    refine ⟨OrderUnitSpace.sub_nonneg_of_le hb.2, OrderUnitSpace.le_of_sub_nonneg ?_⟩
    simpa only [sub_sub_cancel] using hb.1
  have hfixed {b x : V} (hb : orderEffect b) (hx : orderEffect x)
      (hz : L.map (orderUnit V - b) x = 0) : L.map b x = x := by
    have hz' : P.sp (orderUnit V - b) x = 0 := by
      rwa [L.on_effects _ _ (hcompl hb) hx] at hz
    have hz'' := P.S4 _ _ (hcompl hb) hx hz'
    have hcomm := P.S6_compl _ _ hx (hcompl hb) (hz''.trans hz'.symm)
    rw [sub_sub_cancel, ← L.on_effects _ _ hx hb, ← L.on_effects _ _ hb hx] at hcomm
    have h := L.on_effects x _ hx (hcompl hb)
    rw [map_sub, hright hx, hz'', sub_eq_zero] at h
    exact hcomm.symm.trans h.symm
  -- The complement of a sharp annihilates exactly the effects below it.
  have hcut {b x : V} (hb : sharp P b) (hx : orderEffect x) :
      x ≤ b ↔ L.map (orderUnit V - b) x = 0 := by
    have h := L.on_effects b _ hb.1 (hcompl hb.1)
    rw [map_sub, hright hb.1, L.on_effects _ _ hb.1 hb.1, hb.2, sub_self] at h
    have hz := P.S4 _ _ hb.1 (hcompl hb.1) h.symm
    rw [← L.on_effects _ _ (hcompl hb.1) hb.1] at hz
    constructor
    · intro hxb
      exact le_antisymm (hz ▸ hmono (hcompl hb.1) hxb) (L.positive _ _ (hcompl hb.1) hx.1)
    · intro hxz
      simpa only [hfixed hb.1 hx hxz, hright hb.1] using hmono hb.1 hx.2
  -- In finite dimension, continuity on each fixed input gives joint continuity.
  let op (b : V) : V →L[ℝ] V := (L.map b).toContinuousLinearMap
  have hop : ContinuousOn op {b | orderEffect b} := by
    apply continuousOn_clm_apply.mpr
    intro x
    let c : ℝ := max ‖x‖ 1
    have hc : 0 < c := zero_lt_one.trans_le (le_max_right _ _)
    have hc' : 2 * c ≠ 0 := mul_ne_zero two_ne_zero hc.ne'
    have hi : 0 ≤ (2 * c)⁻¹ := inv_nonneg.mpr (mul_nonneg zero_le_two hc.le)
    obtain ⟨hl, hu⟩ := (hnorm x c hc.le).mp (le_max_left _ _)
    let z : V := (2 * c)⁻¹ • (x + c • orderUnit V)
    have hz : orderEffect z := by
      have hl' := OrderUnitSpace.add_le_add_right' hl (c • orderUnit V)
      have hu' := OrderUnitSpace.add_le_add_right' hu (c • orderUnit V)
      rw [neg_add_cancel] at hl'
      rw [← add_smul, ← two_mul] at hu'
      exact ⟨OrderUnitSpace.smul_nonneg' hi hl', by
        simpa only [inv_smul_smul₀ hc'] using OrderUnitSpace.smul_nonneg_mono _ hi hu'⟩
    have hx : x = (2 * c) • z - c • orderUnit V := by
      change x = (2 * c) • ((2 * c)⁻¹ • (x + c • orderUnit V)) - c • orderUnit V
      rw [smul_inv_smul₀ hc', add_sub_cancel_right]
    rw [hx]
    refine (((continuousOn_const (c := 2 * c)).smul (P.S2 z hz)).sub
      ((continuousOn_const (c := c)).smul continuousOn_id)).congr ?_
    intro b hb
    change L.map b ((2 * c) • z - c • orderUnit V) = (2 * c) • P.sp b z - c • b
    rw [map_sub, map_smul, L.on_effects _ _ hb hz, map_smul, hright hb]
  have hcont {F : Filter ℝ} {f g : ℝ → V} {b x : V} (hb : orderEffect b)
      (hf : Tendsto f F (𝓝 b)) (hfe : ∀ᶠ t in F, orderEffect (f t)) (hg : Tendsto g F (𝓝 x)) :
      Tendsto (fun t => L.map (f t) (g t)) F (𝓝 (L.map b x)) := by
    have ht : Tendsto f F (𝓝[{z | orderEffect z}] b) :=
      tendsto_nhdsWithin_iff.mpr ⟨hf, hfe⟩
    have hs : Tendsto op (𝓝[{z | orderEffect z}] b) (𝓝 (op b)) := hop b hb
    exact (isBoundedBilinearMap_apply.continuous.tendsto (op b, x)).comp
      ((hs.comp ht).prodMk_nhds hg)
  have hq : orderEffect q.val := q.property.1
  have htransport (g : V ≃ₗ[ℝ] V) (hg : ∀ x, 0 ≤ g x ↔ 0 ≤ x) :
      extremeRay (g q.val) := by
    have hqray := ((hatom _).mp q.property).1
    refine ⟨(hg _).mpr hqray.1, fun hz => hqray.2.1 (g.map_eq_zero_iff.mp hz), ?_⟩
    intro x hx hxl
    have hx' : 0 ≤ g.symm x := (hg _).mp (by simpa only [g.apply_symm_apply] using hx)
    have hxl' : g.symm x ≤ q.val := by
      apply OrderUnitSpace.le_of_sub_nonneg
      apply (hg _).mp
      rw [map_sub, g.apply_symm_apply]
      exact OrderUnitSpace.sub_nonneg_of_le hxl
    obtain ⟨t, ht, heq⟩ := hqray.2.2 _ hx' hxl'
    exact ⟨t, ht, by simpa only [g.apply_symm_apply, map_smul] using congrArg g heq⟩
  rw [← L.on_effects _ _ ha hq]
  set y := L.map a q.val with hy
  by_cases hy0 : y = 0
  · exact Or.inl hy0
  right
  have hye : orderEffect y := by
    rw [hy, L.on_effects _ _ ha hq]
    exact P.closed _ _ ha hq
  -- Approach a through strictly positive effects and normalize their outputs.
  let b (t : ℝ) : V := (1 - t) • a + t • orderUnit V
  have hb {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
      orderEffect (b t) ∧ strictlyPositive (b t) := by
    have ht0 : 0 < t := ht.1
    have hs0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hs := OrderUnitSpace.smul_nonneg' hs0 ha.1
    refine ⟨⟨OrderUnitSpace.add_nonneg hs (OrderUnitSpace.smul_nonneg' ht0.le hunit.1), ?_⟩,
      ⟨t, ht0, ?_⟩⟩
    · calc
        b t ≤ (1 - t) • orderUnit V + t • orderUnit V :=
          OrderUnitSpace.add_le_add_right' (OrderUnitSpace.smul_nonneg_mono _ hs0 ha.2) _
        _ = orderUnit V := by rw [← add_smul, sub_add_cancel, one_smul]
    · calc
        t • orderUnit V = (0 : V) + t • orderUnit V := (zero_add _).symm
        _ ≤ b t := OrderUnitSpace.add_le_add_right' hs _
  let F := 𝓝[Set.Ioc (0 : ℝ) 1] 0
  have : F.NeBot := by
    dsimp only [F]
    rw [nhdsWithin_Ioc_eq_nhdsGT zero_lt_one]
    infer_instance
  have hIoc : ∀ᶠ t in F, t ∈ Set.Ioc (0 : ℝ) 1 := self_mem_nhdsWithin
  have hblim : Tendsto b F (𝓝 a) := by
    have hc : Continuous b := ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
    have hz : b 0 = a := by simp [b]
    rw [← hz]
    exact (hc.continuousAt (x := 0)).continuousWithinAt
  let w (t : ℝ) : V := L.map (b t) q.val
  have hwlim : Tendsto w F (𝓝 y) := by
    rw [hy]
    exact hcont ha hblim (hIoc.mono fun _ ht => (hb ht).1) tendsto_const_nhds
  let normalize (x : V) : V := ‖x‖⁻¹ • x
  have hNnorm {x : V} (hx : ‖x‖ ≠ 0) : ‖normalize x‖ = 1 := by
    change ‖‖x‖⁻¹ • x‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ hx]
  let r := normalize y
  let p (t : ℝ) : V := normalize (w t)
  have hyn := (norm_pos_iff.mpr hy0).ne'
  have hplim : Tendsto p F (𝓝 r) := (hwlim.norm.inv₀ hyn).smul hwlim
  have hp : ∀ᶠ t in F, atomicSharp P (p t) := by
    filter_upwards [hIoc] with t ht
    obtain ⟨g, hg, hgpos⟩ := hauto _ (hb ht).1 (hb ht).2
    have he : g q.val = w t := DFunLike.congr_fun hg _
    have hn : ‖w t‖ ≠ 0 := by
      rw [← he]
      exact fun hz => q.property.2.2.1 (g.map_eq_zero_iff.mp (norm_eq_zero.mp hz))
    let g' : V ≃ₗ[ℝ] V := g.trans (LinearEquiv.smulOfNeZero ℝ V ‖w t‖⁻¹ (inv_ne_zero hn))
    have hg' (x : V) : 0 ≤ g' x ↔ 0 ≤ x := by
      change 0 ≤ ‖w t‖⁻¹ • g x ↔ 0 ≤ x
      constructor
      · intro h
        apply (hgpos x).mp
        simpa only [smul_inv_smul₀ hn] using OrderUnitSpace.smul_nonneg' (norm_nonneg (w t)) h
      · exact fun h =>
        OrderUnitSpace.smul_nonneg' (inv_nonneg.mpr (norm_nonneg _)) ((hgpos x).mpr h)
    have he' : g' q.val = p t := by
      change ‖w t‖⁻¹ • g q.val = ‖w t‖⁻¹ • w t
      rw [he]
    exact (hatom _).mpr ⟨he' ▸ htransport g' hg', hNnorm hn⟩
  -- The limit is again sharp, and its left map sends every effect into its ray.
  have hrnorm : ‖r‖ = 1 := hNnorm hyn
  have hre : orderEffect r :=
    ⟨OrderUnitSpace.smul_nonneg' (inv_nonneg.mpr (norm_nonneg y)) hye.1, by
      simpa only [one_smul] using ((hnorm r 1 zero_le_one).mp hrnorm.le).2⟩
  have hpe : ∀ᶠ t in F, orderEffect (p t) := hp.mono fun _ ht => ht.1
  have hL (x : V) : Tendsto (fun t => L.map (p t) x) F (𝓝 (L.map r x)) :=
    hcont hre hplim hpe tendsto_const_nhds
  have hrsharp : sharp P r := by
    refine ⟨hre, ?_⟩
    rw [← L.on_effects _ _ hre hre]
    exact tendsto_nhds_unique_of_eventuallyEq (hcont hre hplim hpe hplim) hplim
      (hp.mono fun t ht => (L.on_effects _ _ ht.1 ht.1).trans ht.2.1)
  have hray : extremeRay r := by
    refine ⟨hre.1, norm_pos_iff.mp (hrnorm.symm ▸ zero_lt_one), ?_⟩
    intro x hx hxr
    have hxe : orderEffect x := ⟨hx, hxr.trans hre.2⟩
    have hxfix := hfixed hre hxe ((hcut hrsharp hxe).mp hxr)
    have hlim : Tendsto (fun t => L.map (p t) x) F (𝓝 x) := by
      simpa only [hxfix] using hL x
    refine ⟨‖x‖, norm_nonneg x, tendsto_nhds_unique_of_eventuallyEq hlim (hlim.norm.smul hplim) ?_⟩
    filter_upwards [hp] with t ht
    obtain ⟨htRay, htNorm⟩ := (hatom _).mp ht
    have htx : L.map (p t) x ≤ p t := by
      simpa only [hright ht.1] using hmono ht.1 hxe.2
    obtain ⟨s, hs, heq⟩ := htRay.2.2 _ (L.positive _ _ ht.1 hx) htx
    rw [heq, norm_smul, Real.norm_of_nonneg hs, htNorm, mul_one]
  refine ⟨⟨r, (hatom _).mpr ⟨hray, hrnorm⟩⟩, hrsharp, ?_, ?_⟩
  · have hunit_neg : -orderUnit V ≤ 0 := OrderUnitSpace.le_of_sub_nonneg (by
      simpa only [sub_neg_eq_add, zero_add] using hunit.1)
    have hy1 : ‖y‖ ≤ 1 := (hnorm y 1 zero_le_one).mpr (by
      simpa only [one_smul] using And.intro (hunit_neg.trans hye.1) hye.2)
    calc
      y = ‖y‖ • r := (smul_inv_smul₀ hyn y).symm
      _ ≤ r := by
        simpa only [one_smul] using OrderUnitSpace.smul_le_smul_of_le_of_nonneg hy1 hre.1
  · intro s hs hys
    apply (hcut hs hre).mpr
    change L.map (orderUnit V - s) (‖y‖⁻¹ • y) = 0
    rw [map_smul, (hcut hs hye).mp hys, smul_zero]

/-- Van de Wetering Lemmas 13, 14 and 21. For a
sharp p use S5 on the compatible sharp bounds to identify the ceiling
of (1−p) & q with (p ∨ q) − p. The zero case gives the zero ceiling. -/
theorem sharp_complement_compression_ceiling (P : OrderProduct V)
    (L : LeftMaps P) (hresolution : ∀ x : V, atomicResolution P x)
    (hceil : ∀ a, orderEffect a → ∃ p, sharpCeiling P a p)
    (join : SharpEffect P → SharpEffect P → SharpEffect P)
    (hjoin : ∀ p q, p.val ≤ (join p q).val ∧ q.val ≤ (join p q).val ∧
      ∀ s : SharpEffect P, p.val ≤ s.val → q.val ≤ s.val → (join p q).val ≤ s.val)
    (hright : ∀ a, orderEffect a → L.map a (orderUnit V) = a)
    (p q : SharpEffect P) :
    sharp P (orderUnit V - p.val) ∧
      sharpCeiling P (P.sp (orderUnit V - p.val) q.val) ((join p q).val - p.val) := by
  let : AddLeftMono V := ⟨fun x {y z} hyz => OrderUnitSpace.add_le_add_left y z hyz x⟩
  let u := orderUnit V
  have compl_effect {a : V} (ha : orderEffect a) : orderEffect (u - a) :=
    ⟨sub_nonneg.mpr ha.2, sub_le_self _ ha.1⟩
  have sp_compl {a b : V} (ha : orderEffect a) (hb : orderEffect b) :
      P.sp a (u - b) = a - P.sp a b := by
    rw [← L.on_effects a (u - b) ha (compl_effect hb), map_sub, hright a ha,
      L.on_effects a b ha hb]
  have left_mono {a : V} (ha : orderEffect a) : Monotone (L.map a) := by
    intro x y hxy
    have h := L.positive a (y - x) ha (sub_nonneg.mpr hxy)
    rwa [map_sub, sub_nonneg] at h
  have sp_mono {a b c : V} (ha : orderEffect a) (hb : orderEffect b) (hc : orderEffect c)
      (hbc : b ≤ c) : P.sp a b ≤ P.sp a c := by
    simpa only [L.on_effects a b ha hb, L.on_effects a c ha hc] using left_mono ha hbc
  have sp_le_left {a b : V} (ha : orderEffect a) (hb : orderEffect b) : P.sp a b ≤ a := by
    simpa only [L.on_effects a b ha hb, hright a ha] using left_mono ha hb.2
  have sp_compl_zero {a : V} (ha : sharp P a) : P.sp a (u - a) = 0 := by
    rw [sp_compl ha.1 ha.1, ha.2, sub_self]
  have compl_sharp {a : V} (ha : sharp P a) : sharp P (u - a) := by
    have hc := compl_effect ha.1
    refine ⟨hc, ?_⟩
    rw [sp_compl hc ha.1, P.S4 a (u - a) ha.1 hc (sp_compl_zero ha), sub_zero]
  have flip_fix {a b : V} (ha : orderEffect a) (hb : orderEffect b)
      (h : P.sp a b = a) : P.sp b a = a := by
    have hz : P.sp a (u - b) = 0 := by rw [sp_compl ha hb, h, sub_self]
    have hc := compl_effect hb
    have hcomm := P.S6_compl a (u - b) ha hc (hz.trans (P.S4 _ _ ha hc hz).symm)
    rw [sub_sub_cancel] at hcomm
    exact hcomm.symm.trans h
  have zero_bound {a b : V} (ha : orderEffect a) (hb : orderEffect b)
      (hz : P.sp a b = 0) : a ≤ u - b := by
    have hfix : P.sp a (u - b) = a := by rw [sp_compl ha hb, hz, sub_zero]
    exact (flip_fix ha (compl_effect hb) hfix).symm.trans_le
      (sp_le_left (compl_effect hb) ha)
  have sharp_zero {a b : V} (ha : sharp P a) (hb : orderEffect b) (h : b ≤ u - a) :
      P.sp a b = 0 :=
    le_antisymm
      ((sp_mono ha.1 hb (compl_effect ha.1) h).trans_eq (sp_compl_zero ha))
      (P.closed a b ha.1 hb).1
  have absorb {a b : V} (ha : sharp P a) (hb : orderEffect b) (h : b ≤ a) :
      P.sp a b = b ∧ P.sp b a = b := by
    have hc := compl_sharp ha
    have hz := sharp_zero hc hb (by simpa only [sub_sub_cancel] using h)
    have hz' := P.S4 (u - a) b hc.1 hb hz
    have hfix : P.sp b a = b := by
      rw [← sub_sub_cancel u a, sp_compl hb hc.1, hz', sub_zero]
    exact ⟨flip_fix hb ha.1 hfix, hfix⟩
  -- The support of an effect in an atomic resolution is a sharp upper bound.
  -- It is also the limit of the spectral cutoffs with weights 1 - (1 - w) ^ m.
  have spectral_support (x : V) (hx : orderEffect x) :
      ∃ s : SharpEffect P, x ≤ s.val ∧
        ∀ a, orderEffect a → P.sp a x = 0 → P.sp a s.val = 0 := by
    classical
    obtain ⟨n, f, w, hat, hort, htotal, hxsum, hpos, _⟩ := hresolution x
    have hf (i : Fin n) : sharp P (f i) := ⟨(hat i).1, (hat i).2.1⟩
    have hw (i : Fin n) : 0 ≤ w i := hpos.mp hx.1 i
    let synth (d : Fin n → ℝ) := ∑ i, d i • f i
    change x = synth w at hxsum
    have synth_mono {d e : Fin n → ℝ} (h : ∀ i, d i ≤ e i) : synth d ≤ synth e :=
      Finset.sum_le_sum fun i _ => OrderUnitSpace.smul_le_smul_of_le_of_nonneg (h i) (hf i).1.1
    have synth_nonneg {d : Fin n → ℝ} (h : ∀ i, 0 ≤ d i) : 0 ≤ synth d :=
      Finset.sum_nonneg fun i _ => OrderUnitSpace.smul_nonneg' (h i) (hf i).1.1
    have read_coeff (d : Fin n → ℝ) (i : Fin n) : L.map (f i) (synth d) = d i • f i := by
      simp only [synth, map_sum, map_smul]
      rw [Finset.sum_eq_single i]
      · rw [L.on_effects _ _ (hf i).1 (hf i).1, (hf i).2]
      · intro j _ hji
        rw [L.on_effects _ _ (hf i).1 (hf j).1, hort i j hji.symm, smul_zero]
      · simp
    have hwle (i : Fin n) : w i ≤ 1 := by
      have h := left_mono (hf i).1 hx.2
      rw [hright _ (hf i).1, hxsum, read_coeff] at h
      by_contra! hlt
      have hp : 0 ≤ (w i - 1) • f i :=
        OrderUnitSpace.smul_nonneg' (sub_nonneg.mpr hlt.le) (hf i).1.1
      have hn : (w i - 1) • f i ≤ 0 := by simpa only [sub_smul, one_smul, sub_nonpos] using h
      exact (smul_ne_zero (sub_ne_zero.mpr hlt.ne') (hat i).2.2.1) (le_antisymm hn hp)
    let χ (i : Fin n) : ℝ := if 0 < w i then 1 else 0
    let s := synth χ
    have hχ (i : Fin n) : 0 ≤ χ i ∧ χ i ≤ 1 := by by_cases hi : 0 < w i <;> simp [χ, hi]
    have hs : orderEffect s := by
      refine ⟨synth_nonneg (fun i => (hχ i).1), ?_⟩
      simpa only [synth, one_smul, htotal] using synth_mono (e := fun _ => 1) (fun i => (hχ i).2)
    have hs_sharp : sharp P s := by
      refine ⟨hs, ?_⟩
      rw [← L.on_effects _ _ hs hs]
      change L.map s (∑ i, χ i • f i) = ∑ i, χ i • f i
      rw [map_sum]
      simp only [map_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : 0 < w i
      · have hi_fix : P.sp (f i) s = f i := by
          rw [← L.on_effects _ _ (hf i).1 hs]
          change L.map (f i) (synth χ) = f i
          rw [read_coeff]
          simp [χ, hi]
        rw [L.on_effects _ _ hs (hf i).1, flip_fix (hf i).1 hs hi_fix]
      · simp [χ, hi]
    refine ⟨⟨s, hs_sharp⟩, ?_, ?_⟩
    · change x ≤ synth χ
      rw [hxsum]
      apply synth_mono
      intro i
      by_cases hi : 0 < w i
      · simpa only [χ, if_pos hi] using hwle i
      · simpa only [χ, if_neg hi] using le_of_not_gt hi
    let seq (m : ℕ) := synth fun i => 1 - (1 - w i) ^ m
    have hseq₀ (m : ℕ) : 0 ≤ seq m :=
      synth_nonneg fun i =>
        sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr (hwle i)) (sub_le_self _ (hw i)))
    have hseq_le (m : ℕ) : seq m ≤ (m : ℝ) • x := by
      calc
        seq m ≤ synth (fun i => (m : ℝ) * w i) := by
          apply synth_mono
          intro i
          have h := one_add_mul_le_pow (a := -w i) (by linarith [hwle i]) m
          rw [← sub_eq_add_neg, mul_neg] at h
          linarith only [h]
        _ = (m : ℝ) • x := by simp only [hxsum, synth, Finset.smul_sum, smul_smul]
    have hlim : Tendsto seq atTop (𝓝 s) := by
      change Tendsto (fun m : ℕ => ∑ i, (1 - (1 - w i) ^ m) • f i) atTop (𝓝 (∑ i, χ i • f i))
      refine tendsto_finsetSum Finset.univ fun i _ => Tendsto.smul_const ?_ (f i)
      by_cases hi : 0 < w i
      · have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
          (sub_nonneg.mpr (hwle i)) (sub_lt_self _ hi)).const_sub 1
        simpa only [χ, if_pos hi, sub_zero] using h
      · have hi₀ := le_antisymm (le_of_not_gt hi) (hw i)
        simp [χ, hi₀]
    intro a ha haz
    have hLx : L.map a x = 0 := (L.on_effects _ _ ha hx).trans haz
    have hz (m : ℕ) : L.map a (seq m) = 0 := by
      apply le_antisymm _ (L.positive _ _ ha (hseq₀ m))
      simpa only [map_smul, hLx, smul_zero] using left_mono ha (hseq_le m)
    have hL := ((L.map a).continuous_of_finiteDimensional.tendsto s).comp hlim
    simp only [Function.comp_def, hz] at hL
    exact (L.on_effects _ _ ha hs).symm.trans (tendsto_nhds_unique hL tendsto_const_nhds)
  have hc := compl_sharp p.property
  obtain ⟨hpj, hqj, hjmin⟩ := hjoin p q
  have hj := (join p q).property
  obtain ⟨hjp, hpj'⟩ := absorb hj p.property.1 hpj
  have hprod : P.sp (u - p.val) (join p q).val = (join p q).val - p.val :=
    (P.S6_compl _ _ hj.1 p.property.1 (hjp.trans hpj'.symm)).symm.trans (by
      rw [sp_compl hj.1 p.property.1, hjp])
  let c := P.sp (u - p.val) q.val
  have hce : orderEffect c := P.closed _ _ hc.1 q.property.1
  have hcd : c ≤ (join p q).val - p.val := (sp_mono hc.1 q.property.1 hj.1 hqj).trans_eq hprod
  obtain ⟨s, hs, hcs, hsmin⟩ := hceil c hce
  have hsc : s ≤ u - p.val := hsmin _ hc (sp_le_left hc.1 q.property.1)
  have hsj : s ≤ (join p q).val := hsmin _ hj (hcd.trans (sub_le_self _ p.property.1.1))
  have hsd : s ≤ (join p q).val - p.val := calc
    s = P.sp (u - p.val) s := (absorb hc hs.1 hsc).1.symm
    _ ≤ P.sp (u - p.val) (join p q).val := sp_mono hc.1 hs.1 hj.1 hsj
    _ = (join p q).val - p.val := hprod
  -- The remainder of the complement annihilates both p and q. Its spectral
  -- support therefore has a sharp complement bounding their join.
  let k := u - p.val - s
  have hkcp : k ≤ u - p.val := sub_le_self _ hs.1.1
  have hk : orderEffect k := ⟨sub_nonneg.mpr hsc, hkcp.trans hc.1.2⟩
  have hks : k ≤ u - s := sub_le_sub_right hc.1.2 s
  have hk_sz : P.sp k s = 0 := P.S4 _ _ hs.1 hk (sharp_zero hs hk hks)
  have hkc : P.sp k c = 0 :=
    le_antisymm ((sp_mono hk hce hs.1 hcs).trans_eq hk_sz) (P.closed _ _ hk hce).1
  obtain ⟨hck, hkc'⟩ := absorb hc hk hkcp
  have hkq : P.sp k q.val = 0 := by
    have h := P.S5 k (u - p.val) q.val hk hc.1 q.property.1 (hkc'.trans hck.symm)
    rw [hkc'] at h
    exact h.symm.trans hkc
  obtain ⟨b, hkb, hb⟩ := spectral_support k hk
  have hpb : p.val ≤ u - b.val := zero_bound p.property.1 b.property.1
    (hb _ p.property.1 (sharp_zero p.property hk hkcp))
  have hqb : q.val ≤ u - b.val := zero_bound q.property.1 b.property.1
    (hb _ q.property.1 (P.S4 _ _ hk q.property.1 hkq))
  have htk : (join p q).val ≤ p.val + s := calc
    _ ≤ u - b.val := hjmin ⟨u - b.val, compl_sharp b.property⟩ hpb hqb
    _ ≤ u - k := sub_le_sub_left hkb u
    _ = p.val + s := by simp only [k, sub_sub, sub_sub_cancel]
  have hd_eq := le_antisymm ((sub_le_iff_le_add').2 htk) hsd
  refine ⟨hc, ?_⟩
  change sharpCeiling P c ((join p q).val - p.val)
  rw [hd_eq]
  exact ⟨hs, hcs, hsmin⟩

end TwoCopies.Selectors.Reconstruction
