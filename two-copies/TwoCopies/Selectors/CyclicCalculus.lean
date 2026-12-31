module

public import TwoCopies.Selectors.OrderCone

@[expose] public section

/-! Extend the left action and obtain positivity of polynomial evaluation on its cyclic span. -/

noncomputable section
open scoped BigOperators Polynomial Topology
open Filter EuclideanJordan

namespace TwoCopies.Selectors.Reconstruction

variable {V : Type} [OrderUnitSpace V] [FiniteDimensional ℝ V]

/-- Van de Wetering Propositions 1–2. Choose the
unique positive extensions, use S3, S4 and S6 for right unitality, and use
integer scaling followed by S2 for homogeneity in the first argument. -/
theorem left_maps_unit_and_scaling (P : OrderProduct V) (h : HasLeftExtensions P) :
    ∃ L : LeftMaps P,
      L.map (orderUnit V) = 1 ∧ (∀ a, orderEffect a → L.map a (orderUnit V) = a) ∧
      (∀ a, orderEffect a → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → L.map (t • a) = t • L.map a) := by
  classical
  let L : LeftMaps P :=
    { map := fun a => if ha : orderEffect a then (h a ha).choose else 0
      on_effects := by
        intro a b ha hb
        simpa only [dif_pos ha] using (h a ha).choose_spec.1 b hb
      positive := by
        intro a b ha hb
        simpa only [dif_pos ha] using (h a ha).choose_spec.2 b hb }
  have hu : orderEffect (orderUnit V) := OrderUnitSpace.isEffect_unit
  have hz : orderEffect (0 : V) := OrderUnitSpace.isEffect_zero
  have comm_zero (a : V) (ha : orderEffect a) : P.sp a 0 = P.sp 0 a := by
    have hright : P.sp a 0 = 0 := (L.on_effects a 0 ha hz).symm.trans (map_zero _)
    exact hright.trans (P.S4 a 0 ha hz hright).symm
  have right_unit (a : V) (ha : orderEffect a) : L.map a (orderUnit V) = a := by
    rw [L.on_effects _ _ ha hu]
    simpa only [sub_zero, P.S3 a ha] using P.S6_compl a 0 ha hz (comm_zero a ha)
  have scale_effect {a : V} (ha : orderEffect a) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
      orderEffect (t • a) :=
    ⟨OrderUnitSpace.smul_nonneg' ht ha.1,
      (OrderUnitSpace.smul_nonneg_mono t ht ha.2).trans (by
        simpa only [one_smul] using OrderUnitSpace.smul_le_smul_of_le_of_nonneg ht'
          (OrderUnitSpace.ousUnit_nonneg (V := V)))⟩
  -- An effect commuting with c also commutes with any effect that is a sum of copies of c.
  have comm_nsmul {a c : V} (ha : orderEffect a) (hc : orderEffect c)
      (hac : P.sp a c = P.sp c a) (n : ℕ) (hn : orderEffect (n • c)) :
      P.sp a (n • c) = P.sp (n • c) a := by
    induction n with
    | zero => simpa only [zero_nsmul] using comm_zero a ha
    | succ n ih =>
      rw [succ_nsmul] at hn ⊢
      have hn' : orderEffect (n • c) :=
        ⟨by
          rw [← Nat.cast_smul_eq_nsmul ℝ]
          exact OrderUnitSpace.smul_nonneg' (Nat.cast_nonneg n) hc.1,
          (OrderUnitSpace.le_add_of_nonneg_right hc.1).trans hn.2⟩
      exact P.S6_sum a (n • c) c ha hn' hc hn (ih hn') hac
  have comm_rat_smul (a : V) (ha : orderEffect a) (q : ℚ)
      (hq₀ : 0 ≤ (q : ℝ)) (hq₁ : (q : ℝ) ≤ 1) :
      P.sp ((q : ℝ) • a) a = P.sp a ((q : ℝ) • a) := by
    have hn : 1 ≤ (q.den : ℝ) := by exact_mod_cast q.den_pos
    let c := (q.den : ℝ)⁻¹ • a
    have hc : orderEffect c :=
      scale_effect ha (by positivity) (inv_le_one_of_one_le₀ hn)
    have hden : q.den • c = a := by
      dsimp only [c]
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        mul_inv_cancel₀ (ne_of_gt (zero_lt_one.trans_le hn)), one_smul]
    have hnum : q.num.natAbs • c = (q : ℝ) • a := by
      have hnonneg : 0 ≤ q.num := Rat.num_nonneg.mpr (Rat.cast_nonneg.mp hq₀)
      dsimp only [c]
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_natAbs,
        abs_of_nonneg hnonneg, ← div_eq_mul_inv, Rat.cast_def]
    have hac : P.sp a c = P.sp c a := by
      have hh := comm_nsmul hc hc rfl q.den (hden.symm ▸ ha)
      rw [hden] at hh
      exact hh.symm
    rw [← hnum]
    exact (comm_nsmul ha hc hac _ (hnum.symm ▸ scale_effect ha hq₀ hq₁)).symm
  -- S2 extends this commutation law from rational to real scalars in [0, 1].
  let ratios : Set ℝ := Set.Ioo 0 1 ∩ Set.range ((↑) : ℚ → ℝ)
  have hclosure : Set.Icc (0 : ℝ) 1 ⊆ closure ratios := by
    rw [← closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
    exact closure_minimal (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo)
      isClosed_closure
  have comm_smul (a : V) (ha : orderEffect a) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
      P.sp (t • a) a = P.sp a (t • a) := by
    have hc : Continuous (fun r : ℝ => r • a) := continuous_id.smul continuous_const
    have hf : ContinuousOn (fun r : ℝ => P.sp (r • a) a) (Set.Icc 0 1) :=
      (P.S2 a ha).comp hc.continuousOn (fun _ hr => scale_effect ha hr.1 hr.2)
    have hg : ContinuousOn (fun r : ℝ => L.map a (r • a)) (Set.Icc 0 1) :=
      ((L.map a).continuous_of_finiteDimensional.comp hc).continuousOn
    have heq : Set.EqOn (fun r : ℝ => P.sp (r • a) a) (fun r : ℝ => L.map a (r • a)) ratios := by
      rintro _ ⟨hq, ⟨q, rfl⟩⟩
      exact (comm_rat_smul a ha q hq.1.le hq.2.le).trans
        (L.on_effects _ _ ha (scale_effect ha hq.1.le hq.2.le)).symm
    rw [← L.on_effects _ _ ha (scale_effect ha ht ht')]
    exact heq.of_subset_closure hf hg (fun _ hr => ⟨hr.1.1.le, hr.1.2.le⟩) hclosure ⟨ht, ht'⟩
  -- Apply commutation to an effect and its complement to get commutation with t • orderUnit V.
  have comm_scalar (a : V) (ha : orderEffect a) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
      P.sp (t • orderUnit V) a = P.sp a (t • orderUnit V) := by
    have hcomp : orderEffect (orderUnit V - a) :=
      ⟨OrderUnitSpace.sub_nonneg_of_le ha.2,
        OrderUnitSpace.le_of_sub_nonneg (by simpa only [sub_sub_cancel] using ha.1)⟩
    have hca := P.S6_compl (t • (orderUnit V - a)) (orderUnit V - a)
      (scale_effect hcomp ht ht') hcomp (comm_smul _ hcomp t ht ht')
    rw [sub_sub_cancel] at hca
    have hsum : t • a + t • (orderUnit V - a) = t • orderUnit V := by
      rw [← smul_add, add_comm a, sub_add_cancel]
    have he : orderEffect (t • a + t • (orderUnit V - a)) := hsum.symm ▸ scale_effect hu ht ht'
    simpa only [hsum] using
      (P.S6_sum a _ _ ha (scale_effect ha ht ht') (scale_effect hcomp ht ht') he
        (comm_smul a ha t ht ht').symm hca.symm).symm
  refine ⟨L, ?_, right_unit, ?_⟩
  · apply OrderUnitSpace.linearMap_eq_of_eq_on_effects
    intro b hb
    rw [L.on_effects _ _ hu hb, P.S3 b hb, Module.End.one_apply]
  · intro a ha t ht ht'
    have scalar_left (b : V) (hb : orderEffect b) : P.sp (t • orderUnit V) b = t • b := by
      rw [comm_scalar b hb t ht ht', ← L.on_effects _ _ hb (scale_effect hu ht ht'),
        map_smul, right_unit b hb]
    apply OrderUnitSpace.linearMap_eq_of_eq_on_effects
    intro b hb
    change L.map (t • a) b = t • L.map a b
    rw [L.on_effects _ _ (scale_effect ha ht ht') hb, L.on_effects _ _ ha hb]
    have hassoc := P.S5 _ a b (scale_effect hu ht ht') ha hb (comm_scalar a ha t ht ht')
    rw [scalar_left (P.sp a b) (P.closed a b ha hb), scalar_left a ha] at hassoc
    exact hassoc.symm

/-- Van de Wetering Proposition 4. Use S6, scaling
and complements to clear positive and negative coefficients of a linear
combination. Iteration of S7 puts the powers in the bicommutant. -/
theorem effects_in_power_span_compatible (P : OrderProduct V) (L : LeftMaps P)
    (hunit : ∀ a, orderEffect a → L.map a (orderUnit V) = a)
    (hscale : ∀ a, orderEffect a → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      L.map (t • a) = t • L.map a)
    (a b : V) (ha : orderEffect a) (hb : orderEffect b) (hab : compatible P a b)
    (f : ℝ[X]) (hf : orderEffect (Polynomial.aeval (L.map a) f (orderUnit V))) :
    compatible P b (Polynomial.aeval (L.map a) f (orderUnit V)) := by
  let u := orderUnit V
  let T := L.map a
  let C : V → Prop := fun x => orderEffect x ∧ compatible P b x
  have hu : C u := by
    have he : orderEffect u := OrderUnitSpace.isEffect_unit
    refine ⟨he, ?_⟩
    rw [compatible, P.S3 b hb, ← L.on_effects b u hb he, hunit b hb]
  have hcompl {x : V} (hx : C x) : C (u - x) := by
    refine ⟨⟨OrderUnitSpace.sub_nonneg_of_le hx.1.2, ?_⟩, P.S6_compl b x hb hx.1 hx.2⟩
    apply OrderUnitSpace.le_of_sub_nonneg
    change 0 ≤ u - (u - x)
    simpa only [sub_sub_cancel] using hx.1.1
  have hzero : C 0 := by simpa only [sub_self] using hcompl hu
  have hadd {x y : V} (hx : C x) (hy : C y) (h : x + y ≤ u) : C (x + y) := by
    have he : orderEffect (x + y) := ⟨OrderUnitSpace.add_nonneg hx.1.1 hy.1.1, h⟩
    exact ⟨he, P.S6_sum b x y hb hx.1 hy.1 he hx.2 hy.2⟩
  have hdiff {x y : V} (hx : C x) (hy : C y) (h : 0 ≤ x - y) : C (x - y) := by
    have heq : y + (u - x) = u - (x - y) := by abel
    have hc := hadd hy (hcompl hx) (OrderUnitSpace.le_of_sub_nonneg (by rwa [heq, sub_sub_cancel]))
    rw [heq] at hc
    simpa only [sub_sub_cancel] using hcompl hc
  have hse {x : V} (hx : orderEffect x) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
      orderEffect (t • x) := by
    refine ⟨OrderUnitSpace.smul_nonneg' ht hx.1,
      (OrderUnitSpace.smul_nonneg_mono t ht hx.2).trans ?_⟩
    simpa only [one_smul] using
      OrderUnitSpace.smul_le_smul_of_le_of_nonneg ht' (OrderUnitSpace.ousUnit_nonneg (V := V))
  have hsc {x : V} (hx : orderEffect x) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
      compatible P b (t • x) ↔ t • P.sp b x = t • P.sp x b := by
    have he := hse hx ht ht'
    unfold compatible
    rw [← L.on_effects b _ hb he, ← L.on_effects _ b he hb, map_smul, hscale x hx t ht ht',
      LinearMap.smul_apply, L.on_effects b x hb hx, L.on_effects x b hx hb]
  have hsmul {x : V} (hx : C x) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : C (t • x) :=
    ⟨hse hx.1 ht ht', (hsc hx.1 ht ht').mpr (congrArg (t • ·) hx.2)⟩
  have hC : Convex ℝ {x | C x} := by
    intro x hx y hy r s hr hs hrs
    apply hadd (hsmul hx hr (by linarith)) (hsmul hy hs (by linarith))
    calc
      r • x + s • y ≤ r • u + s • y :=
        OrderUnitSpace.add_le_add_right' (OrderUnitSpace.smul_nonneg_mono r hr hx.1.2) _
      _ ≤ r • u + s • u :=
        OrderUnitSpace.add_le_add_left _ _ (OrderUnitSpace.smul_nonneg_mono s hs hy.1.2) _
      _ = u := by rw [← add_smul, hrs, one_smul]
  have hpow (n : ℕ) : C ((T ^ n) u) := by
    induction n with
    | zero => simpa only [pow_zero, Module.End.one_apply] using hu
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply]
      change C (L.map a ((T ^ n) u))
      rw [L.on_effects a _ ha ih.1]
      exact ⟨P.closed a _ ha ih.1, P.S7 b a _ hb ha ih.1 hab.symm ih.2⟩
  let A : Set V := Set.range fun n : ℕ => (T ^ n) u
  let ev (p : ℝ[X]) : V := Polynomial.aeval T p u
  have hmem (p : ℝ[X]) : ev p ∈ Submodule.span ℝ A := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simpa only [ev, Polynomial.aeval_add, LinearMap.add_apply] using
        (Submodule.span ℝ A).add_mem hp hq
    | monomial n c =>
      simpa only [ev, Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
        using (Submodule.span ℝ A).smul_mem c (Submodule.subset_span (Set.mem_range_self n))
  -- Select a finite basis of powers, all of which are compatible effects.
  obtain ⟨v, hv, hspan, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ A
  let n := Module.finrank ℝ (Submodule.span ℝ A)
  have hvC (i : Fin n) : C (v i) := by
    obtain ⟨j, hj⟩ := hv i
    rw [← hj]
    exact hpow j
  let D : Set V := Set.image2 (· - ·) {x | C x} {x | C x}
  have hD : Convex ℝ D := hC.sub hC
  have hD0 : (0 : V) ∈ D := ⟨0, hzero, 0, hzero, sub_self _⟩
  have hDsmul {x : V} (hx : C x) (c : ℝ) (hc : |c| ≤ 1) : c • x ∈ D := by
    have hs := hsmul hx (abs_nonneg c) hc
    by_cases h : 0 ≤ c
    · exact ⟨_, hs, 0, hzero, by simp only [sub_zero, abs_of_nonneg h]⟩
    · exact ⟨0, hzero, _, hs, by
        simp only [zero_sub, abs_of_neg (lt_of_not_ge h), neg_smul, neg_neg]⟩
  -- The unit coordinate cube, scaled by 1/(n+1), lies in the set of differences.
  let k : ℝ := (n : ℝ) + 1
  have hk1 : 1 ≤ k := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hk : 0 < k := zero_lt_one.trans_le hk1
  have hbox (d : Fin n → ℝ) (hd : ∀ i, |d i| ≤ 1) : k⁻¹ • (∑ i, d i • v i) ∈ D := by
    let z : Option (Fin n) → V := fun i => i.elim 0 (fun j => d j • v j)
    have hz (i : Option (Fin n)) : z i ∈ D := by
      cases i with
      | none => exact hD0
      | some i => exact hDsmul (hvC i) (d i) (hd i)
    have hweights : (∑ _i : Option (Fin n), (1 : ℝ)) = k := by simp [k]
    have hc := hD.centerMass_mem (t := Finset.univ) (w := fun (_ : Option (Fin n)) => (1 : ℝ))
      (z := z) (fun _ _ => zero_le_one) (by rwa [hweights]) (fun i _ => hz i)
    simpa [Finset.centerMass, hweights, Fintype.sum_option, z] using hc
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hspan ▸ hmem f)
  let r := max 1 ‖c‖
  have hr : 1 ≤ r := le_max_left _ _
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hcr (i : Fin n) : |r⁻¹ * c i| ≤ 1 := by
    have hi : |c i| ≤ ‖c‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm c i
    rw [abs_mul, abs_of_pos (inv_pos.mpr hr0), ← div_eq_inv_mul]
    exact (div_le_one₀ hr0).mpr (hi.trans (le_max_right _ _))
  let t := k⁻¹ * r⁻¹
  have ht : 0 < t := mul_pos (inv_pos.mpr hk) (inv_pos.mpr hr0)
  have ht' : t ≤ 1 := mul_le_one₀ ((inv_le_one₀ hk).mpr hk1)
    (inv_pos.mpr hr0).le ((inv_le_one₀ hr0).mpr hr)
  have hm : t • ev f ∈ D := by
    have hd := hbox (fun i => r⁻¹ * c i) hcr
    simp only [← smul_smul, ← Finset.smul_sum] at hd
    rw [hc] at hd
    simpa only [t, smul_smul] using hd
  change orderEffect (ev f) at hf
  obtain ⟨x, hx, y, hy, heq⟩ := hm
  change x - y = t • ev f at heq
  have hpos : 0 ≤ x - y := heq.symm ▸ (hse hf ht.le ht').1
  have hxy : compatible P b (t • ev f) := heq ▸ (hdiff hx hy hpos).2
  exact (smul_right_inj ht.ne').mp ((hsc hf ht.le ht').mp hxy)

/-- Van de Wetering Proposition 4. Apply S5 on
successive powers and extend the resulting left-map equality from effects.
On the commuting span use symmetry and linearity in the second argument.
There, 1 − T agrees with the positive left map of 1 − a by S1 and S6. -/
theorem cyclic_product_from_compatibility (P : OrderProduct V) (L : LeftMaps P)
    (hunit : L.map (orderUnit V) = 1)
    (hright : ∀ a, orderEffect a → L.map a (orderUnit V) = a)
    (a : V) (ha : orderEffect a)
    (hcompat : ∀ b, orderEffect b → compatible P a b → ∀ f : ℝ[X],
      orderEffect (Polynomial.aeval (L.map a) f (orderUnit V)) →
      compatible P b (Polynomial.aeval (L.map a) f (orderUnit V))) :
    CyclicProduct P a (L.map a) := by
  let u : V := orderUnit V
  let T : Module.End ℝ V := L.map a
  let A : ℝ[X] →ₐ[ℝ] Module.End ℝ V := Polynomial.aeval T
  -- S5 gives commutation of the left maps, first on effects and then everywhere.
  have hact (b : V) (hb : orderEffect b) (hab : P.sp a b = P.sp b a) (f : ℝ[X]) :
      L.map b (A f u) = A f b := by
    have hcomm : Commute (L.map b) T := by
      change L.map b * L.map a = L.map a * L.map b
      apply OrderUnitSpace.linearMap_eq_of_eq_on_effects
      intro c hc
      change L.map b (L.map a c) = L.map a (L.map b c)
      rw [L.on_effects a c ha hc, L.on_effects b c hb hc,
        L.on_effects b _ hb (P.closed a c ha hc), L.on_effects a _ ha (P.closed b c hb hc),
        P.S5 b a c hb ha hc hab.symm, P.S5 a b c ha hb hc hab, hab]
    -- In finite dimension, polynomial evaluations lie in the span of the
    -- powers below the degree of the minimal polynomial.
    let C : Subalgebra ℝ (Module.End ℝ V) := Subalgebra.centralizer ℝ {L.map b}
    have hspan : Submodule.span ℝ (Set.range fun i : Fin (minpoly ℝ T).natDegree => T ^ (i : ℕ)) ≤
        C.toSubmodule := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change T ^ (i : ℕ) ∈ C
      rw [Subalgebra.mem_centralizer_iff]
      rintro g rfl
      exact (hcomm.pow_right i).eq
    have hint : IsIntegral ℝ T := IsIntegral.of_finite ℝ T
    have hmem : A f ∈ C := hspan (hint.mem_span_pow ⟨f, rfl⟩)
    have hf : Commute (L.map b) (A f) :=
      (Subalgebra.mem_centralizer_iff ℝ).mp hmem _ (Set.mem_singleton _)
    have hbu : L.map b u = b := hright b hb
    simpa only [Module.End.mul_apply, hbu] using LinearMap.congr_fun hf.eq u
  have hAT : A Polynomial.X = T := Polynomial.aeval_X T
  have hX : A Polynomial.X u = a := by rw [hAT]; exact hright a ha
  refine ⟨fun x => L.positive a x ha, ?_, hX, ?_⟩
  · intro f hf
    change 0 ≤ A f u at hf
    change 0 ≤ A ((1 - Polynomial.X) * f) u
    have he : orderEffect (u - a) := by
      change 0 ≤ u - a ∧ u - a ≤ u
      exact ⟨OrderUnitSpace.sub_nonneg_of_le ha.2,
        OrderUnitSpace.le_of_sub_nonneg (by simpa only [sub_sub_cancel] using ha.1)⟩
    have hu : orderEffect u := ⟨OrderUnitSpace.ousUnit_nonneg, le_rfl⟩
    have hau : P.sp a u = P.sp u a :=
      (L.on_effects a u ha hu).symm.trans ((hright a ha).trans (P.S3 a ha).symm)
    have hdiff : (L.map u - T) (A f u) = L.map (u - a) (A f u) := by
      change L.map u (A f u) - L.map a (A f u) = L.map (u - a) (A f u)
      rw [hact u hu hau, hact a ha rfl, hact (u - a) he (P.S6_compl a a ha ha rfl), map_sub]
    have hpoly : A (1 - Polynomial.X) = L.map u - T := by
      rw [map_sub, (map_one A).trans hunit.symm, hAT]
    rw [map_mul, Module.End.mul_apply, hpoly, hdiff]
    exact L.positive (u - a) _ he hf
  · intro f g hf hg
    change P.sp (A f u) (A g u) = A (f * g) u
    rw [← L.on_effects (A f u) (A g u) hf hg, hact (A f u) hf (hcompat a ha rfl f hf),
      mul_comm f g, map_mul, Module.End.mul_apply]

/-- Finite-dimensional version of the positive
multiplication step in Van de Wetering Propositions 5–6. Use the falling
factorial identity for binomial coefficients, then the binomial theorem. -/
theorem bernstein_monomial_expansion (n m : ℕ) (hm : m ≤ n) :
    (Polynomial.X : ℝ[X]) ^ m =
      ∑ k : Fin (n + 1), bernsteinMonomialCoeff n k.val m • bernsteinPolynomial ℝ n k.val := by
  classical
  let f : ℕ → ℝ[X] := fun k => bernsteinMonomialCoeff n k m • bernsteinPolynomial ℝ n k
  have hlow : ∑ k ∈ Finset.range m, f k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    simp [f, bernsteinMonomialCoeff, Nat.descFactorial_eq_zero_iff_lt.mpr hkm]
  have hcoeff (i : ℕ) :
      bernsteinMonomialCoeff n (m + i) m * (Nat.choose n (m + i) : ℝ) =
        (Nat.choose (n - m) i : ℝ) := by
    have hc : (Nat.choose n (m + i) : ℝ) * (Nat.choose (m + i) m : ℝ) =
        (Nat.choose n m : ℝ) * (Nat.choose (n - m) i : ℝ) := by
      have h : n.choose (m + i) * (m + i).choose m =
          n.choose m * (n - m).choose ((m + i) - m) :=
        Nat.choose_mul (show m ≤ m + i by omega)
      rw [Nat.add_sub_cancel_left] at h
      exact_mod_cast h
    have hd₁ : ((m + i).descFactorial m : ℝ) =
        (m.factorial : ℝ) * (Nat.choose (m + i) m : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (m + i) m
    have hd₂ : (n.descFactorial m : ℝ) =
        (m.factorial : ℝ) * (Nat.choose n m : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n m
    have hden : (m.factorial : ℝ) * (Nat.choose n m : ℝ) ≠ 0 := by
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hm))
    have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hchoose : (Nat.choose n m : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hm)
    unfold bernsteinMonomialCoeff
    rw [hd₁, hd₂]
    calc
      ((m.factorial : ℝ) * (Nat.choose (m + i) m : ℝ) /
          ((m.factorial : ℝ) * (Nat.choose n m : ℝ))) *
          (Nat.choose n (m + i) : ℝ) =
          ((m.factorial : ℝ) * ((Nat.choose n (m + i) : ℝ) *
            (Nat.choose (m + i) m : ℝ))) /
            ((m.factorial : ℝ) * (Nat.choose n m : ℝ)) := by
              field_simp [hden]
      _ = ((m.factorial : ℝ) * ((Nat.choose n m : ℝ) *
            (Nat.choose (n - m) i : ℝ))) /
            ((m.factorial : ℝ) * (Nat.choose n m : ℝ)) := by rw [hc]
      _ = (Nat.choose (n - m) i : ℝ) := by
            field_simp [hfac, hchoose]
  have hterm (i : ℕ) (hi : i < n + 1 - m) :
      f (m + i) = (Polynomial.X : ℝ[X]) ^ m * bernsteinPolynomial ℝ (n - m) i := by
    have hci := hcoeff i
    have hexp : n - (m + i) = n - m - i := by omega
    simp only [f, Polynomial.smul_eq_C_mul, bernsteinPolynomial]
    change Polynomial.C (bernsteinMonomialCoeff n (m + i) m) *
      (Polynomial.C (Nat.choose n (m + i) : ℝ) *
        Polynomial.X ^ (m + i) * (1 - Polynomial.X) ^ (n - (m + i))) =
      Polynomial.X ^ m * (Polynomial.C (Nat.choose (n - m) i : ℝ) *
        Polynomial.X ^ i * (1 - Polynomial.X) ^ (n - m - i))
    calc
      _ = (Polynomial.C (bernsteinMonomialCoeff n (m + i) m) *
          Polynomial.C (Nat.choose n (m + i) : ℝ)) *
          Polynomial.X ^ (m + i) * (1 - Polynomial.X) ^ (n - (m + i)) := by ring
      _ = Polynomial.C (bernsteinMonomialCoeff n (m + i) m *
          (Nat.choose n (m + i) : ℝ)) *
          Polynomial.X ^ (m + i) * (1 - Polynomial.X) ^ (n - (m + i)) := by
            rw [← Polynomial.C_mul]
      _ = Polynomial.C (Nat.choose (n - m) i : ℝ) *
          Polynomial.X ^ (m + i) * (1 - Polynomial.X) ^ (n - (m + i)) := by rw [hci]
      _ = Polynomial.X ^ m * (Polynomial.C (Nat.choose (n - m) i : ℝ) *
          Polynomial.X ^ i * (1 - Polynomial.X) ^ (n - m - i)) := by
            rw [pow_add, hexp]
            ring
  rw [Fin.sum_univ_eq_sum_range f]
  symm
  change (∑ k ∈ Finset.range (n + 1), f k) = _
  rw [← Finset.sum_range_add_sum_Ico f (show m ≤ n + 1 by omega), hlow, zero_add,
    Finset.sum_Ico_eq_sum_range]
  have hlen : n + 1 - m = (n - m) + 1 := by omega
  rw [show (∑ i ∈ Finset.range (n + 1 - m), f (m + i)) =
      ∑ i ∈ Finset.range (n + 1 - m),
        (Polynomial.X : ℝ[X]) ^ m * bernsteinPolynomial ℝ (n - m) i by
        apply Finset.sum_congr rfl
        intro i hi
        exact hterm i (Finset.mem_range.mp hi)]
  rw [← Finset.mul_sum, hlen, bernsteinPolynomial.sum]
  simp

/-- For fixed m expand the two falling factorials
as products of m factors after dividing by nᵐ. Each factor differs from
k/n or 1 by at most (m−1)/n, uniformly for k between 0 and n. -/
theorem bernstein_monomial_coefficients_tendsto (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ k : Fin (n + 1),
      |bernsteinMonomialCoeff n k.val m - ((k.val : ℝ) / n) ^ m| < ε := by
  induction m generalizing ε with
  | zero =>
      filter_upwards [] with n
      intro k
      simpa [bernsteinMonomialCoeff] using hε
  | succ m ih =>
      let δ : ℝ := ε / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith
      have hi := ih δ hδ
      obtain ⟨N, hN⟩ := exists_nat_gt ((m : ℝ) + (m : ℝ) / δ)
      have hlarge : ∀ᶠ n : ℕ in atTop, (m : ℝ) + (m : ℝ) / δ < (n : ℝ) := by
        filter_upwards [eventually_ge_atTop N] with n hn
        exact lt_of_lt_of_le hN (by exact_mod_cast hn)
      filter_upwards [hi, hlarge] with n hi hnlarge
      intro k
      have hk : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
      have hnlt : m < n := by
        apply_mod_cast (lt_of_le_of_lt (le_add_of_nonneg_right
          (div_nonneg (Nat.cast_nonneg _) (le_of_lt hδ))) hnlarge)
      have hmle : m ≤ n := hnlt.le
      have hsubcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - m := Nat.cast_sub hmle
      have hdpos : 0 < ((n - m : ℕ) : ℝ) := by
        exact_mod_cast (Nat.sub_pos_of_lt hnlt)
      have hnpos : 0 < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : n ≠ 0))
      have hsmall : (m : ℝ) / ((n - m : ℕ) : ℝ) < δ := by
        apply (div_lt_iff₀ hdpos).2
        have hmd : (m : ℝ) / δ < ((n - m : ℕ) : ℝ) := by
          rw [hsubcast]
          linarith
        have h' := (div_lt_iff₀ hδ).1 hmd
        nlinarith [h']
      let y : ℝ := (k.val : ℝ) / n
      let b : ℝ := ((k.val - m : ℕ) : ℝ) / ((n - m : ℕ) : ℝ)
      have hy0 : 0 ≤ y := by
        dsimp [y]
        exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hnpos)
      have hy1 : y ≤ 1 := by
        apply (div_le_one hnpos).2
        change (k.val : ℝ) ≤ n
        exact_mod_cast hk
      have hbn0 : 0 ≤ ((k.val - m : ℕ) : ℝ) := Nat.cast_nonneg _
      have hb0 : 0 ≤ b := by
        dsimp [b]
        exact div_nonneg hbn0 (le_of_lt hdpos)
      have hb1 : b ≤ 1 := by
        apply (div_le_one hdpos).2
        change ((k.val - m : ℕ) : ℝ) ≤ ((n - m : ℕ) : ℝ)
        exact_mod_cast (Nat.sub_le_sub_right hk m)
      have hclose : |b - y| ≤ (m : ℝ) / ((n - m : ℕ) : ℝ) := by
        by_cases hmk : m ≤ k.val
        · have hkcast : ((k.val - m : ℕ) : ℝ) = (k.val : ℝ) - m := Nat.cast_sub hmk
          have hdiff : b - y = (m : ℝ) * ((k.val : ℝ) - n) /
              ((n : ℝ) * ((n - m : ℕ) : ℝ)) := by
            dsimp [b, y]
            rw [hkcast, hsubcast]
            have hdn : (n : ℝ) - m ≠ 0 := by
              rw [← hsubcast]
              exact ne_of_gt hdpos
            field_simp [ne_of_gt hnpos, hdn]; ring
          rw [abs_le]
          constructor
          · rw [hdiff]
            apply (le_div_iff₀ (mul_pos hnpos hdpos)).2
            field_simp [ne_of_gt hdpos]
            nlinarith [mul_nonneg (show (0 : ℝ) ≤ m by positivity)
              (show 0 ≤ (k.val : ℝ) by positivity)]
          · rw [hdiff]
            apply (div_le_iff₀ (mul_pos hnpos hdpos)).2
            field_simp [ne_of_gt hdpos]
            nlinarith [mul_nonneg (show (0 : ℝ) ≤ m by positivity)
              (show 0 ≤ (n : ℝ) - k.val by
                have hkreal : (k.val : ℝ) ≤ n := by exact_mod_cast hk
                linarith)]
        · have hkm : k.val < m := Nat.lt_of_not_ge hmk
          have hkcast : ((k.val - m : ℕ) : ℝ) = 0 := by simp [Nat.sub_eq_zero_of_le hkm.le]
          have hybound : y ≤ (m : ℝ) / ((n - m : ℕ) : ℝ) := by
            have hnum : (k.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm.le
            have hden : ((n - m : ℕ) : ℝ) ≤ (n : ℝ) := by
              rw [hsubcast]
              linarith
            apply (div_le_div_iff₀ hnpos hdpos).2
            calc
              (k.val : ℝ) * ((n - m : ℕ) : ℝ) ≤ (m : ℝ) * ((n - m : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_right hnum (le_of_lt hdpos)
              _ ≤ (m : ℝ) * n := mul_le_mul_of_nonneg_left hden (by positivity)
          have bzero : b = 0 := by simp [b, hkcast]
          rw [bzero]
          have hnonpos : (0 : ℝ) - y ≤ 0 := by linarith [hy0]
          rw [abs_of_nonpos hnonpos]
          simpa using hybound
      have hfactor : |b - y| < δ := lt_of_le_of_lt hclose hsmall
      have hrec : bernsteinMonomialCoeff n k.val (m + 1) =
          bernsteinMonomialCoeff n k.val m * b := by
        unfold bernsteinMonomialCoeff
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
        dsimp [b]
        push_cast
        have hden0 : (n.descFactorial m : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.ne_of_gt (Nat.descFactorial_pos.mpr hmle))
        field_simp [hden0, ne_of_gt hdpos]
      have hyPow0 : 0 ≤ y ^ m := pow_nonneg hy0 _
      have hyPow1 : y ^ m ≤ 1 := pow_le_one₀ hy0 hy1
      have htri : |bernsteinMonomialCoeff n k.val m * b - y ^ m * y| ≤
          |bernsteinMonomialCoeff n k.val m - y ^ m| + |b - y| := by
        calc
          _ = |(bernsteinMonomialCoeff n k.val m - y ^ m) * b +
              y ^ m * (b - y)| := by congr 1; ring
          _ ≤ |(bernsteinMonomialCoeff n k.val m - y ^ m) * b| +
              |y ^ m * (b - y)| := abs_add_le _ _
          _ = |bernsteinMonomialCoeff n k.val m - y ^ m| * b +
              y ^ m * |b - y| := by rw [abs_mul, abs_of_nonneg hb0, abs_mul, abs_of_nonneg hyPow0]
          _ ≤ |bernsteinMonomialCoeff n k.val m - y ^ m| + |b - y| := by
            nlinarith [mul_nonneg (abs_nonneg (bernsteinMonomialCoeff n k.val m - y ^ m))
              (sub_nonneg.mpr hb1),
              mul_nonneg (abs_nonneg (b - y)) (sub_nonneg.mpr hyPow1)]
      rw [hrec, pow_succ]
      calc
        |bernsteinMonomialCoeff n k.val m * b - y ^ m * y| ≤
            |bernsteinMonomialCoeff n k.val m - y ^ m| + |b - y| := htri
        _ < δ + δ := add_lt_add (hi k) hfactor
        _ = ε := by dsimp [δ]; ring

/-- Sum the exact Bernstein expansions of the
finitely many monomials. The uniform estimate for each monomial controls
the weighted coefficient error at every k/n. -/
theorem bernstein_coefficients_approximate (f : ℝ[X]) (ε : ℝ) (hε : 0 < ε)
    (hmon : ∀ n m : ℕ, m ≤ n → (Polynomial.X : ℝ[X]) ^ m =
      ∑ k : Fin (n + 1), bernsteinMonomialCoeff n k.val m • bernsteinPolynomial ℝ n k.val)
    (hlim : ∀ m : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ k : Fin (n + 1),
      |bernsteinMonomialCoeff n k.val m - ((k.val : ℝ) / n) ^ m| < δ) :
    ∃ n : ℕ, 0 < n ∧ ∃ c : Fin (n + 1) → ℝ,
      f = ∑ k, c k • bernsteinPolynomial ℝ n k.val ∧
      ∀ k, |c k - f.eval ((k.val : ℝ) / n)| < ε := by
  classical
  let A : ℝ := ∑ m ∈ f.support, |f.coeff m|
  let δ : ℝ := ε / (A + 1)
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hevent : ∀ᶠ N in atTop, ∀ m ∈ f.support, ∀ k : Fin (N + 1),
      |bernsteinMonomialCoeff N k.val m - ((k.val : ℝ) / N) ^ m| < δ := by
    rw [Filter.eventually_all_finset]
    intro m hm
    exact hlim m δ hδ
  obtain ⟨n, hn⟩ := (hevent.and (eventually_gt_atTop f.natDegree)).exists
  have hcoeff : ∀ m ∈ f.support, ∀ k : Fin (n + 1),
      |bernsteinMonomialCoeff n k.val m - ((k.val : ℝ) / n) ^ m| < δ := hn.1
  have hdegree : f.natDegree < n := hn.2
  have hnpos : 0 < n := by omega
  let c : Fin (n + 1) → ℝ := fun k =>
    ∑ m ∈ f.support, f.coeff m * bernsteinMonomialCoeff n k.val m
  have hexp : f = ∑ k : Fin (n + 1), c k • bernsteinPolynomial ℝ n k.val := by
    calc
      f = ∑ m ∈ f.support, Polynomial.C (f.coeff m) * (Polynomial.X : ℝ[X]) ^ m :=
        Polynomial.as_sum_support_C_mul_X_pow f
      _ = ∑ m ∈ f.support, ∑ k : Fin (n + 1),
          (f.coeff m * bernsteinMonomialCoeff n k.val m) • bernsteinPolynomial ℝ n k.val := by
        apply Finset.sum_congr rfl
        intro m hm
        rw [hmon n m (Nat.le_trans (Polynomial.le_natDegree_of_mem_supp m hm)
          (Nat.le_of_lt hdegree)), Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        rw [← Polynomial.smul_eq_C_mul, smul_smul]
      _ = ∑ k : Fin (n + 1), c k • bernsteinPolynomial ℝ n k.val := by
        rw [Finset.sum_comm]
        simp only [← Finset.sum_smul, c]
  have heval (x : ℝ) : f.eval x = ∑ m ∈ f.support, f.coeff m * x ^ m := by
    calc
      f.eval x = (∑ m ∈ f.support,
          Polynomial.C (f.coeff m) * (Polynomial.X : ℝ[X]) ^ m).eval x :=
        congrArg (fun p : ℝ[X] => p.eval x) (Polynomial.as_sum_support_C_mul_X_pow f)
      _ = _ := by
        rw [Polynomial.eval_finsetSum]
        simp
  have herr (k : Fin (n + 1)) :
      c k - f.eval ((k.val : ℝ) / n) =
        ∑ m ∈ f.support, f.coeff m *
          (bernsteinMonomialCoeff n k.val m - ((k.val : ℝ) / n) ^ m) := by
    dsimp [c]
    rw [heval, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    ring
  have hAdelta : A * δ < ε := by
    have hden : 0 < A + 1 := by linarith
    calc
      A * δ = (A * ε) / (A + 1) := by
        dsimp [δ]
        ring
      _ < ε := (div_lt_iff₀ hden).2 (by nlinarith [hε])
  refine ⟨n, hnpos, c, hexp, ?_⟩
  intro k
  have hbound : |c k - f.eval ((k.val : ℝ) / n)| ≤ A * δ := by
    rw [herr]
    calc
      |∑ m ∈ f.support, f.coeff m *
          (bernsteinMonomialCoeff n k.val m - ((k.val : ℝ) / n) ^ m)|
          ≤ ∑ m ∈ f.support, |f.coeff m *
            (bernsteinMonomialCoeff n k.val m - ((k.val : ℝ) / n) ^ m)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ m ∈ f.support, |f.coeff m| *
          |bernsteinMonomialCoeff n k.val m - ((k.val : ℝ) / n) ^ m| := by
        apply Finset.sum_congr rfl
        intro m hm
        rw [abs_mul]
      _ ≤ ∑ m ∈ f.support, |f.coeff m| * δ := by
        apply Finset.sum_le_sum
        intro m hm
        exact mul_le_mul_of_nonneg_left (le_of_lt (hcoeff m hm k)) (abs_nonneg _)
      _ = A * δ := by
        simp [A, Finset.sum_mul]
  exact lt_of_le_of_lt hbound hAdelta

omit [FiniteDimensional ℝ V] in
/-- The two positive cyclic actions send every Bernstein basis term at the unit into the cone. -/
theorem nonnegative_cyclic_evaluation_1 (P : OrderProduct V) {a : V} {T : Module.End ℝ V}
    (hT : CyclicProduct P a T) (n : ℕ) (k : Fin (n + 1)) :
    0 ≤ Polynomial.aeval T (bernsteinPolynomial ℝ n k.val) (orderUnit V) := by
  have hunit : 0 ≤ Polynomial.aeval T (1 : ℝ[X]) (orderUnit V) := by
    simpa using OrderUnitSpace.ousUnit_nonneg (V := V)
  have hcomp : ∀ m (f : ℝ[X]),
      0 ≤ Polynomial.aeval T f (orderUnit V) →
      0 ≤ Polynomial.aeval T ((1 - Polynomial.X) ^ m * f) (orderUnit V) := by
    intro m
    induction m with
    | zero =>
        intro f hf
        simpa using hf
    | succ m ih =>
        intro f hf
        simpa [pow_succ', mul_assoc] using
          hT.complement_preserves_positive_on_cyclic
            ((1 - Polynomial.X) ^ m * f) (ih f hf)
  have hX : ∀ m (f : ℝ[X]),
      0 ≤ Polynomial.aeval T f (orderUnit V) →
      0 ≤ Polynomial.aeval T (Polynomial.X ^ m * f) (orderUnit V) := by
    intro m
    induction m with
    | zero =>
        intro f hf
        simpa using hf
    | succ m ih =>
        intro f hf
        have hmul : Polynomial.aeval T
            (Polynomial.X * (Polynomial.X ^ m * f)) (orderUnit V) =
              T (Polynomial.aeval T (Polynomial.X ^ m * f) (orderUnit V)) := by
          simp
        rw [show Polynomial.X ^ (m + 1) * f = Polynomial.X * (Polynomial.X ^ m * f) by
          rw [pow_succ']; ring]
        rw [hmul]
        exact hT.preserves_positive _ (ih f hf)
  have hprod : 0 ≤ Polynomial.aeval T
      (Polynomial.X ^ k.val * ((1 : ℝ[X]) - Polynomial.X) ^ (n - k.val)) (orderUnit V) := by
    apply hX k.val _
    simpa using hcomp (n - k.val) (1 : ℝ[X]) hunit
  have hscale : 0 ≤ (Nat.choose n k.val : ℝ) •
      Polynomial.aeval T (Polynomial.X ^ k.val * ((1 : ℝ[X]) - Polynomial.X) ^ (n - k.val))
        (orderUnit V) :=
    OrderUnitSpace.smul_nonneg' (Nat.cast_nonneg _) hprod
  simpa [bernsteinPolynomial, mul_assoc, Nat.cast_smul_eq_nsmul] using hscale

/-- Every coefficient of the Bernstein expansion of a positively shifted polynomial is
nonnegative. -/
theorem nonnegative_cyclic_evaluation_2 (f : ℝ[X])
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f.eval t)
    (ε : ℝ) (n : ℕ) (hn : 0 < n) (c : Fin (n + 1) → ℝ)
    (hc : ∀ k, |c k - (f + Polynomial.C ε).eval ((k.val : ℝ) / n)| < ε) :
    ∀ k, 0 ≤ c k := by
  intro k
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk : (k.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  have ht : (k.val : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hn').mpr hk⟩
  have hd := (abs_lt.mp (hc k)).1
  rw [Polynomial.eval_add, Polynomial.eval_C] at hd
  linarith [hf _ ht]

omit [FiniteDimensional ℝ V] in
/-- Linearity of cyclic evaluation carries nonnegative Bernstein combinations into the cone. -/
theorem nonnegative_cyclic_evaluation_3 (T : Module.End ℝ V) (n : ℕ) (c : Fin (n + 1) → ℝ)
    (hc : ∀ k, 0 ≤ c k)
    (hb : ∀ k : Fin (n + 1),
      0 ≤ Polynomial.aeval T (bernsteinPolynomial ℝ n k.val) (orderUnit V))
    (f : ℝ[X]) (ε : ℝ) (hf : f + Polynomial.C (ε : ℝ) =
      ∑ k, c k • bernsteinPolynomial ℝ n k.val) :
    -(ε • orderUnit V) ≤ Polynomial.aeval T f (orderUnit V) := by
  have hsum : 0 ≤ ∑ k : Fin (n + 1),
      c k • Polynomial.aeval T (bernsteinPolynomial ℝ n k.val) (orderUnit V) := by
    have haux (s : Finset (Fin (n + 1))) :
        0 ≤ ∑ k ∈ s, c k • Polynomial.aeval T
          (bernsteinPolynomial ℝ n k.val) (orderUnit V) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact OrderUnitSpace.add_nonneg
            (OrderUnitSpace.smul_nonneg' (hc a) (hb a)) ih
    simpa using haux Finset.univ
  have hcomb :
      Polynomial.aeval T
        (∑ k : Fin (n + 1), c k • bernsteinPolynomial ℝ n k.val) (orderUnit V) =
        ∑ k : Fin (n + 1),
          c k • Polynomial.aeval T (bernsteinPolynomial ℝ n k.val) (orderUnit V) := by
    simp
  have hrel := congrArg (fun p : ℝ[X] => Polynomial.aeval T p (orderUnit V)) hf
  simp only [map_add, Polynomial.aeval_C, LinearMap.add_apply,
    Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply] at hrel
  rw [hcomb] at hrel
  have hbound : 0 ≤ ε • orderUnit V + Polynomial.aeval T f (orderUnit V) := by
    have h' : 0 ≤ Polynomial.aeval T f (orderUnit V) + ε • orderUnit V := by
      rw [hrel]
      exact hsum
    simpa [add_comm] using h'
  apply OrderUnitSpace.le_of_sub_nonneg
  simpa [sub_eq_add_neg, neg_neg, add_comm] using hbound

/-- Apply a Bernstein expansion to f + ε.
Successive application of T and of the positive complement action on the
cyclic span makes every basis term positive at the order unit. Use Archimedeanness to remove ε. -/
theorem nonnegative_cyclic_evaluation (P : OrderProduct V) {a : V} {T : Module.End ℝ V}
    (hT : CyclicProduct P a T) (harch : ArchimedeanCone V)
    (happrox : ∀ (f : ℝ[X]) (ε : ℝ), 0 < ε →
      ∃ n : ℕ, 0 < n ∧ ∃ c : Fin (n + 1) → ℝ,
        f = ∑ k, c k • bernsteinPolynomial ℝ n k.val ∧
        ∀ k, |c k - f.eval ((k.val : ℝ) / n)| < ε)
    (f : ℝ[X]) (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f.eval t) :
    0 ≤ Polynomial.aeval T f (orderUnit V) := by
  apply harch
  intro ε hε
  obtain ⟨n, hn, c, hc, hbound⟩ := happrox (f + Polynomial.C ε) ε hε
  exact nonnegative_cyclic_evaluation_3 T n c
    (nonnegative_cyclic_evaluation_2 f hf ε n hn c hbound)
    (nonnegative_cyclic_evaluation_1 P hT n) f ε hc

end TwoCopies.Selectors.Reconstruction
