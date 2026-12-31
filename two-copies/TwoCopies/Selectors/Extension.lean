module

public import TwoCopies.PhysicsDefinitions

@[expose] public section

/-! Extend an effect map by the integer rescaling argument from TwoCopies.Definitions.
Here the order norm, rather than self-duality of a Jordan cone, gives continuity. -/

namespace TwoCopies.Selectors

variable {V : Type} [OrderUnitSpace V]

theorem exists_pos_sub (x : V) : ∃ u v : V, 0 ≤ u ∧ 0 ≤ v ∧ x = u - v := by
  obtain ⟨r, hr, h⟩ := OrderUnitSpace.archimedean (-x)
  have hv := OrderUnitSpace.smul_nonneg' hr (OrderUnitSpace.ousUnit_nonneg (V := V))
  have hu := OrderUnitSpace.add_le_add_left _ _ h x
  rw [add_neg_cancel] at hu
  exact ⟨_, _, hu, hv, by abel⟩

theorem additive_extension (P : OrderProduct V) (a : V) (ha : orderEffect a) :
    ∃ T : V →+ V, (∀ b, orderEffect b → T b = P.sp a b) ∧ (∀ b, 0 ≤ b → 0 ≤ T b) := by
  classical
  let f := P.sp a
  let e : V := orderUnit V
  let E : V → Prop := orderEffect
  have addEffect {u v : V} (hu : E u) (hv : E v) (hs : E (u + v)) :
      f (u + v) = f u + f v := P.S1 a u v ha hu hv hs
  have fpos {x : V} (hx : E x) : 0 ≤ f x := (P.closed a x ha hx).1
  have hz : E 0 := OrderUnitSpace.isEffect_zero
  have fzero : f 0 = 0 := by
    have h := addEffect hz hz (by simpa only [add_zero] using hz)
    rw [add_zero] at h
    exact add_left_cancel (show f 0 + f 0 = f 0 + 0 by simpa only [add_zero] using h.symm)
  have natEffect (n : ℕ) {x : V} (hx : 0 ≤ x) :
      E (n • x) → f (n • x) = n • f x := by
    induction n with
    | zero => intro _; simpa using fzero
    | succ n ih =>
      rw [succ_nsmul, succ_nsmul]
      intro h
      have hnp : 0 ≤ n • x := by
        rw [← Nat.cast_smul_eq_nsmul ℝ]
        exact OrderUnitSpace.smul_nonneg' (by positivity) hx
      have hn : E (n • x) :=
        ⟨hnp, (OrderUnitSpace.le_add_of_nonneg_right hx).trans h.2⟩
      have hxe : E x :=
        ⟨hx, (by
          apply le_trans (OrderUnitSpace.le_add_of_nonneg_right hnp)
          rw [add_comm]
          exact h.2)⟩
      rw [addEffect hn hxe h, ih hn]
  have scale {x : V} (hx : 0 ≤ x) : ∃ n : ℕ, 0 < n ∧ E ((n : ℝ)⁻¹ • x) := by
    obtain ⟨r, hr, hb⟩ := OrderUnitSpace.archimedean x
    obtain ⟨n, hn⟩ := exists_nat_gt r
    have hnp : 0 < (n : ℝ) := hr.trans_lt hn
    have hne : (n : ℝ) ≠ 0 := hnp.ne'
    have hle : x ≤ (n : ℝ) • e := hb.trans
      (OrderUnitSpace.smul_le_smul_of_le_of_nonneg hn.le OrderUnitSpace.ousUnit_nonneg)
    refine ⟨n, by exact_mod_cast hnp, OrderUnitSpace.smul_nonneg' (by positivity) hx, ?_⟩
    have h := OrderUnitSpace.smul_nonneg_mono ((n : ℝ)⁻¹) (by positivity) hle
    rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h
  have common (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (x : V) :
      m • (((n : ℝ) * m)⁻¹ • x) = (n : ℝ)⁻¹ • x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp [show (n : ℝ) ≠ 0 by positivity, show (m : ℝ) ≠ 0 by positivity]
  have independent {x : V} (hx : 0 ≤ x) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
      (hne : E ((n : ℝ)⁻¹ • x)) (hme : E ((m : ℝ)⁻¹ • x)) :
      n • f ((n : ℝ)⁻¹ • x) = m • f ((m : ℝ)⁻¹ • x) := by
    let y := ((n : ℝ) * m)⁻¹ • x
    have hy : 0 ≤ y := OrderUnitSpace.smul_nonneg' (by positivity) hx
    have h₁ : m • y = (n : ℝ)⁻¹ • x := common n m hn hm x
    have h₂ : n • y = (m : ℝ)⁻¹ • x := by
      simpa only [mul_comm (m : ℝ) (n : ℝ)] using common m n hm hn x
    have hme' : E (m • y) := h₁ ▸ hne
    have hne' : E (n • y) := h₂ ▸ hme
    rw [← h₁, ← h₂, natEffect m hy hme', natEffect n hy hne',
      smul_smul, smul_smul, Nat.mul_comm]
  let g : (x : V) → 0 ≤ x → V := fun x hx => (scale hx).choose •
    f (((scale hx).choose : ℝ)⁻¹ • x)
  have g_eq {x : V} (hx : 0 ≤ x) (n : ℕ) (hn : 0 < n)
      (he : E ((n : ℝ)⁻¹ • x)) : g x hx = n • f ((n : ℝ)⁻¹ • x) :=
    independent hx (scale hx).choose_spec.1 hn (scale hx).choose_spec.2 he
  have gpos {x : V} (hx : 0 ≤ x) : 0 ≤ g x hx := by
    dsimp [g]
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact OrderUnitSpace.smul_nonneg' (by positivity) (fpos (scale hx).choose_spec.2)
  have g_add {x y : V} (hx : 0 ≤ x) (hy : 0 ≤ y) :
      g (x + y) (OrderUnitSpace.add_nonneg hx hy) = g x hx + g y hy := by
    obtain ⟨n, hn, he⟩ := scale (OrderUnitSpace.add_nonneg hx hy)
    let c : ℝ := (n : ℝ)⁻¹
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hcx : 0 ≤ c • x := OrderUnitSpace.smul_nonneg' hc hx
    have hcy : 0 ≤ c • y := OrderUnitSpace.smul_nonneg' hc hy
    have he' : E (c • x + c • y) := by rwa [← smul_add]
    have hex : E (c • x) := ⟨hcx, (OrderUnitSpace.le_add_of_nonneg_right hcy).trans he'.2⟩
    have hey : E (c • y) := ⟨hcy, (by
      apply le_trans (OrderUnitSpace.le_add_of_nonneg_right hcx)
      rw [add_comm]
      exact he'.2)⟩
    rw [g_eq (OrderUnitSpace.add_nonneg hx hy) n hn he, g_eq hx n hn hex, g_eq hy n hn hey,
      smul_add, addEffect hex hey he', nsmul_add]
  have gzero : g 0 le_rfl = 0 := by
    rw [g_eq le_rfl 1 Nat.zero_lt_one (by simpa using hz)]
    simp [fzero]
  let decomp (x : V) := exists_pos_sub x
  let F (x : V) := g (decomp x).choose (decomp x).choose_spec.choose_spec.1 -
    g (decomp x).choose_spec.choose (decomp x).choose_spec.choose_spec.2.1
  have rep {x u v : V} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : x = u - v) :
      F x = g u hu - g v hv := by
    dsimp only [F]
    have hu'' := (decomp x).choose_spec.choose_spec.1
    have hv'' := (decomp x).choose_spec.choose_spec.2.1
    have h' : x = (decomp x).choose - (decomp x).choose_spec.choose :=
      (decomp x).choose_spec.choose_spec.2.2
    have ht : (decomp x).choose + v = u + (decomp x).choose_spec.choose :=
      sub_eq_sub_iff_add_eq_add.mp (h'.symm.trans h)
    have heq : g ((decomp x).choose + v) (OrderUnitSpace.add_nonneg hu'' hv) =
        g (u + (decomp x).choose_spec.choose) (OrderUnitSpace.add_nonneg hu hv'') := by
      generalize_proofs
      congr 1
    rw [g_add hu'' hv, g_add hu hv''] at heq
    exact sub_eq_sub_iff_add_eq_add.mpr heq
  let T : V →+ V :=
    { toFun := F
      map_zero' := by rw [rep le_rfl le_rfl (sub_zero (0 : V)).symm, sub_self]
      map_add' := by
        intro x y
        obtain ⟨u, v, hu, hv, h⟩ := decomp x
        obtain ⟨s, t, hs, ht, k⟩ := decomp y
        change F (x + y) = F x + F y
        have hsum : x + y = (u + s) - (v + t) := by rw [h, k]; abel
        rw [rep hu hv h, rep hs ht k,
          rep (OrderUnitSpace.add_nonneg hu hs) (OrderUnitSpace.add_nonneg hv ht) hsum,
          g_add hu hs, g_add hv ht]
        abel }
  have T_pos {x : V} (hx : 0 ≤ x) : T x = g x hx := by
    change F x = _
    rw [rep hx le_rfl (sub_zero x).symm, gzero, sub_zero]
  refine ⟨T, ?_, fun x hx => by rw [T_pos hx]; exact gpos hx⟩
  intro b hb
  change T b = f b
  rw [T_pos hb.1, g_eq hb.1 1 Nat.zero_lt_one (by simpa using hb)]
  simp

/-- The order norm bounds every positive additive extension on the unit ball. -/
theorem positive_left_extensions_of_orderNorm
    (hnorm : ∀ x : V, ∀ r : ℝ, 0 ≤ r →
      (‖x‖ ≤ r ↔ -(r • orderUnit V) ≤ x ∧ x ≤ r • orderUnit V))
    (P : OrderProduct V) (a : V) (ha : orderEffect a) :
    ∃ f : V →ₗ[ℝ] V, (∀ b, orderEffect b → f b = P.sp a b) ∧ (∀ b, 0 ≤ b → 0 ≤ f b) := by
  obtain ⟨T, hT, hpos⟩ := additive_extension P a ha
  have mono : Monotone T := by
    intro x y h
    apply OrderUnitSpace.le_of_sub_nonneg
    rw [← map_sub]
    exact hpos _ (OrderUnitSpace.sub_nonneg_of_le h)
  have hu : T (orderUnit V) ≤ orderUnit V := by
    rw [hT _ OrderUnitSpace.isEffect_unit]
    exact (P.closed _ _ ha OrderUnitSpace.isEffect_unit).2
  have hball (x : V) : ‖x‖ ≤ 1 ↔ -(orderUnit V) ≤ x ∧ x ≤ orderUnit V := by
    simpa only [one_smul] using hnorm x 1 zero_le_one
  have hc : Continuous T := by
    apply T.continuous_of_isBounded_nhds_zero (Metric.ball_mem_nhds 0 zero_lt_one)
    apply Bornology.IsBounded.subset (Metric.isBounded_closedBall (x := (0 : V)) (r := 1))
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at hx
    rw [Metric.mem_closedBall, dist_zero_right, hball]
    obtain ⟨hl, hr⟩ := (hball x).mp hx.le
    refine ⟨(OrderUnitSpace.neg_le_neg hu).trans ?_, (mono hr).trans hu⟩
    rw [← map_neg]
    exact mono hl
  exact ⟨{ toFun := T, map_add' := T.map_add, map_smul' := map_real_smul T hc }, hT, hpos⟩

end TwoCopies.Selectors
