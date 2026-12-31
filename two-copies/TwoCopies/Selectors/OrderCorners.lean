module

public import TwoCopies.Selectors.OrderCone

@[expose] public section

/-! Reduce the corner spanned by two distinct atoms to two spectral coordinates. -/

noncomputable section
open scoped BigOperators Polynomial Topology
open Filter EuclideanJordan

namespace TwoCopies.Selectors.Reconstruction

variable {V : Type} [OrderUnitSpace V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- Zero compression characterizes being below the original sharp. -/
theorem join_atom_covers_1 (P : OrderProduct V) (p : SharpEffect P) (q : Atom P)
    (hc : sharp P (orderUnit V - p.val)) :
    P.sp (orderUnit V - p.val) q.val = 0 → q.val ≤ p.val := by
  intro h
  have hunit : orderEffect (orderUnit V) := by
    change 0 ≤ OrderUnitSpace.ousUnit ∧ OrderUnitSpace.ousUnit ≤ OrderUnitSpace.ousUnit
    exact ⟨OrderUnitSpace.ousUnit_nonneg, le_rfl⟩
  have hzero : orderEffect (0 : V) := by
    change 0 ≤ (0 : V) ∧ (0 : V) ≤ OrderUnitSpace.ousUnit
    exact ⟨le_rfl, OrderUnitSpace.ousUnit_nonneg⟩
  have hz (x : V) (hx : orderEffect x) : P.sp x 0 = 0 := by
    have hsum : orderEffect ((0 : V) + 0) := by simpa using hzero
    have h := P.S1 x 0 0 hx hzero hzero hsum
    have hh : P.sp x 0 + P.sp x 0 = P.sp x 0 + 0 := by simpa using h.symm
    exact add_left_cancel hh
  have hzleft (x : V) (hx : orderEffect x) : P.sp 0 x = 0 :=
    P.S4 x 0 hx hzero (hz x hx)
  have hright (x : V) (hx : orderEffect x) : P.sp x (orderUnit V) = x := by
    have hcomm : P.sp x 0 = P.sp 0 x := by rw [hz x hx, hzleft x hx]
    have hunitcomm : P.sp x (orderUnit V) = P.sp (orderUnit V) x := by
      simpa [orderUnit] using P.S6_compl x 0 hx hzero hcomm
    rw [hunitcomm]
    exact P.S3 x hx
  have hbelow (x y : V) (hx : orderEffect x) (hy : orderEffect y) :
      P.sp x y ≤ x := by
    have hyc : orderEffect (orderUnit V - y) := by
      change 0 ≤ orderUnit V - y ∧ orderUnit V - y ≤ orderUnit V
      constructor
      · exact OrderUnitSpace.sub_nonneg_of_le hy.2
      · apply OrderUnitSpace.le_of_sub_nonneg
        rw [show orderUnit V - (orderUnit V - y) = y by abel]
        exact hy.1
    have hsum : y + (orderUnit V - y) = orderUnit V := by abel
    have hsumE : orderEffect (y + (orderUnit V - y)) := by rw [hsum]; exact hunit
    have hadd := P.S1 x y (orderUnit V - y) hx hy hyc hsumE
    rw [hsum, hright x hx] at hadd
    have hdiff : x - P.sp x y = P.sp x (orderUnit V - y) := by
      calc
        x - P.sp x y = (P.sp x y + P.sp x (orderUnit V - y)) - P.sp x y :=
          congrArg (fun z : V => z - P.sp x y) hadd
        _ = P.sp x (orderUnit V - y) := by abel
    apply OrderUnitSpace.le_of_sub_nonneg
    rw [hdiff]
    exact (P.closed x (orderUnit V - y) hx hyc).1
  have hp : orderEffect p.val := p.property.1
  have hq : orderEffect q.val := q.property.1
  let c : V := orderUnit V - p.val
  have hcE : orderEffect c := by simpa [c] using hc.1
  have h0 : P.sp c q.val = 0 := by simpa [c] using h
  have hrev : P.sp q.val c = 0 := P.S4 c q.val hcE hq h0
  have hcomm : P.sp q.val c = P.sp c q.val := by rw [hrev, h0]
  have hcomp := P.S6_compl q.val c hq hcE hcomm
  have hcomp' : P.sp q.val p.val = P.sp p.val q.val := by
    simpa [c] using hcomp
  have hsum : p.val + c = orderUnit V := by dsimp [c]; abel
  have hsumE : orderEffect (p.val + c) := by rw [hsum]; exact hunit
  have hadd := P.S1 q.val p.val c hq hp hcE hsumE
  rw [hsum, hright q.val hq] at hadd
  rw [hrev, add_zero] at hadd
  have hqeq : q.val = P.sp p.val q.val := hadd.trans hcomp'
  rw [hqeq]
  exact hbelow p.val q.val hp hq

omit [FiniteDimensional ℝ V] in
/-- A sharp ceiling contained in a sharp bounds each lower ceiling. -/
theorem join_atom_covers_2 (P : OrderProduct V) {a b r : V}
    (h : sharpCeiling P a r) (hb : sharp P b) (hab : a ≤ b) : r ≤ b := by
  exact h.2.2 b hb hab

omit [FiniteDimensional ℝ V] in
/-- A join whose sharp difference is an atom is a cover, by subtracting the lower sharp. -/
theorem join_atom_covers_3 (P : OrderProduct V) (p j : SharpEffect P)
    (hpj : p.val ≤ j.val)
    (hdiff : ∀ p q, sharp P p → sharp P q → q ≤ p → sharp P (p - q))
    (ha : atomicSharp P (j.val - p.val)) :
    Covers p j := by
  have hne : p.val ≠ j.val := by
    intro h
    apply ha.2.2.1
    rw [h]
    simp
  refine ⟨lt_of_le_of_ne hpj hne, ?_⟩
  intro r hpr hrj
  have hsr : sharp P (r.val - p.val) :=
    hdiff r.val p.val r.property p.property hpr
  have hle : r.val - p.val ≤ j.val - p.val := by
    simpa [sub_eq_add_neg] using (OrderUnitSpace.add_le_add_right' hrj (-p.val))
  rcases ha.2.2.2 (r.val - p.val) hsr.1 hsr.2 hle with hz | heq
  · left
    apply Subtype.ext
    exact sub_eq_zero.mp hz
  · right
    apply Subtype.ext
    simpa using congrArg (fun x => x + p.val) heq

/-- Van de Wetering Proposition 22. A nonzero
compressed atom has atomic ceiling by the preceding compression result.
Any intermediate sharp would have a proper nonzero sharp difference. -/
theorem join_atom_covers (P : OrderProduct V)
    (join : SharpEffect P → SharpEffect P → SharpEffect P)
    (hjoin : ∀ p q, p.val ≤ (join p q).val ∧ q.val ≤ (join p q).val ∧
      ∀ s : SharpEffect P, p.val ≤ s.val → q.val ≤ s.val → (join p q).val ≤ s.val)
    (hdiff : ∀ p q, sharp P p → sharp P q → q ≤ p → sharp P (p - q))
    (hcompress : ∀ a, orderEffect a → ∀ q : Atom P,
      P.sp a q.val = 0 ∨ ∃ r : Atom P, sharpCeiling P (P.sp a q.val) r.val)
    (hcompceil : ∀ p q : SharpEffect P, sharp P (orderUnit V - p.val) ∧
      sharpCeiling P (P.sp (orderUnit V - p.val) q.val) ((join p q).val - p.val)) :
    ∀ (p : SharpEffect P) (q : Atom P), ¬ q.val ≤ p.val →
      let qSharp : SharpEffect P := ⟨q.val, q.property.1, q.property.2.1⟩
      Covers p (join p qSharp) ∧ atomicSharp P ((join p qSharp).val - p.val) := by
  intro p q hn
  let qSharp : SharpEffect P := ⟨q.val, q.property.1, q.property.2.1⟩
  change Covers p (join p qSharp) ∧ atomicSharp P ((join p qSharp).val - p.val)
  obtain ⟨hc, hceil⟩ := hcompceil p qSharp
  have hcompressed := hcompress _ hc.1 q
  have ha : atomicSharp P ((join p qSharp).val - p.val) := by
    rcases hcompressed with hz | ⟨r, hr⟩
    · exact (hn (join_atom_covers_1 P p q hc hz)).elim
    · have heq : (join p qSharp).val - p.val = r.val :=
        le_antisymm (join_atom_covers_2 P hceil hr.1 hr.2.1)
          (join_atom_covers_2 P hr hceil.1 hceil.2.1)
      exact heq ▸ r.property
  exact ⟨join_atom_covers_3 P p (join p qSharp) (hjoin p qSharp).1 hdiff ha, ha⟩

/-- Van de Wetering Proposition 23. The covering
law gives the exchange property for the atoms below a sharp: adjacent
partial joins differ by a cover. Exchange the two generating frames
one atom at a time; orthogonality makes each frame irredundant. -/
theorem atomic_frame_cardinality (P : OrderProduct V)
    (join : SharpEffect P → SharpEffect P → SharpEffect P)
    (hjoin : ∀ p q, p.val ≤ (join p q).val ∧ q.val ≤ (join p q).val ∧
      ∀ s : SharpEffect P, p.val ≤ s.val → q.val ≤ s.val → (join p q).val ≤ s.val)
    (hcover : ∀ (p : SharpEffect P) (q : Atom P), ¬ q.val ≤ p.val →
      Covers p (join p ⟨q.val, q.property.1, q.property.2.1⟩))
    (hzero : ∀ p a, sharp P p → orderEffect a → (P.sp p a = 0 ↔ a ≤ orderUnit V - p))
    (hadd : ∀ p q, sharp P p → sharp P q → P.sp p q = 0 → sharp P (p + q)) :
    ∀ (u : SharpEffect P) {n m : ℕ} {p : Fin n → V} {q : Fin m → V},
      AtomFrame P u.val p → AtomFrame P u.val q → n = m := by
  classical
  have : IsOrderedAddMonoid V :=
    { add_le_add_left := fun _ _ h c => OrderUnitSpace.add_le_add_right' h c }
  have he : orderEffect (orderUnit V) := OrderUnitSpace.isEffect_unit
  have he0 : orderEffect (0 : V) := ⟨le_rfl, he.1⟩
  have sp_zero (a : V) (ha : orderEffect a) : P.sp a 0 = 0 := by
    have h := P.S1 a 0 0 ha he0 he0 (by simpa only [zero_add] using he0)
    apply add_left_cancel (a := P.sp a 0)
    simpa only [zero_add, add_zero] using h.symm
  have sp_unit (a : V) (ha : orderEffect a) : P.sp a (orderUnit V) = a := by
    have h := sp_zero a ha
    have hc := P.S6_compl a 0 ha he0 (h.trans (P.S4 a 0 ha he0 h).symm)
    simpa only [sub_zero, P.S3 a ha] using hc
  have sharp_compl (a : V) (ha : sharp P a) : sharp P (orderUnit V - a) := by
    have hb : orderEffect (orderUnit V - a) :=
      ⟨sub_nonneg_of_le ha.1.2, sub_le_self _ ha.1.1⟩
    have hab := (hzero a (orderUnit V - a) ha hb).2 le_rfl
    have hba := P.S4 a (orderUnit V - a) ha.1 hb hab
    have h := P.S1 (orderUnit V - a) (orderUnit V - a) a hb hb ha.1
      (by simpa only [sub_add_cancel] using he)
    rw [sub_add_cancel, sp_unit _ hb, hba, add_zero] at h
    exact ⟨hb, h.symm⟩
  have add_below (p : SharpEffect P) {x y : V} (hx : orderEffect x) (hy : orderEffect y)
      (hxy : orderEffect (x + y)) (hxp : x ≤ p.val) (hyp : y ≤ p.val) : x + y ≤ p.val := by
    have hc := sharp_compl p.val p.property
    have hz (z : V) (hz : orderEffect z) :
        P.sp (orderUnit V - p.val) z = 0 ↔ z ≤ p.val := by
      simpa only [sub_sub_cancel] using hzero _ z hc hz
    apply (hz _ hxy).1
    rw [P.S1 _ _ _ hc.1 hx hy hxy, (hz _ hx).2 hxp, (hz _ hy).2 hyp, add_zero]
  have join_sum (x a : SharpEffect P) (horth : P.sp a.val x.val = 0) :
      (join x a).val = a.val + x.val := by
    have hw := hjoin x a
    have hs := hadd _ _ a.property x.property horth
    exact le_antisymm
      (hw.2.2 ⟨_, hs⟩ (le_add_of_nonneg_left a.property.1.1)
        (le_add_of_nonneg_right x.property.1.1))
      (add_below (join x a) a.property.1 x.property.1 hs.1 hw.2.1 hw.1)
  -- An effect dominated by a multiple of a sharp is already below that sharp.
  have below_smul (p : SharpEffect P) (x : V) (hx : orderEffect x) {r : ℝ}
      (h : x ≤ r • p.val) : x ≤ p.val := by
    obtain ⟨N, hN⟩ := exists_nat_gt (max r 0)
    have hrN : r ≤ (N : ℝ) := (le_max_left _ _).trans hN.le
    have hn : (0 : ℝ) < N := (le_max_right _ _).trans_lt hN
    let b : V := (N : ℝ)⁻¹ • x
    have hb0 : 0 ≤ b := OrderUnitSpace.smul_nonneg' (inv_nonneg.mpr hn.le) hx.1
    have hbp : b ≤ p.val := calc
      b ≤ (N : ℝ)⁻¹ • ((N : ℝ) • p.val) :=
        OrderUnitSpace.smul_nonneg_mono _ (inv_nonneg.mpr hn.le)
          (h.trans (OrderUnitSpace.smul_le_smul_of_le_of_nonneg hrN p.property.1.1))
      _ = _ := by rw [smul_smul, inv_mul_cancel₀ hn.ne', one_smul]
    have hb : orderEffect b := ⟨hb0, hbp.trans p.property.1.2⟩
    have nsmul_below (n : ℕ) (he_n : orderEffect (n • b)) : n • b ≤ p.val := by
      induction n with
      | zero => simpa only [zero_nsmul] using p.property.1.1
      | succ n ih =>
        rw [succ_nsmul] at he_n ⊢
        have hs : orderEffect (n • b) :=
          ⟨nsmul_nonneg hb0 _, (le_add_of_nonneg_right hb0).trans he_n.2⟩
        exact add_below p hs hb he_n (ih hs) hbp
    have hNx : N • b = x := by
      change N • ((N : ℝ)⁻¹ • x) = x
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    simpa only [hNx] using nsmul_below N (hNx.symm ▸ hx)
  -- Embed strict chains of sharps into strict chains of order-bounded subspaces.
  let corner (p : SharpEffect P) : Submodule ℝ V :=
    { carrier := {x | ∃ r : ℝ, 0 ≤ r ∧ x ≤ r • p.val ∧ -x ≤ r • p.val}
      zero_mem' := ⟨0, le_rfl, by simp, by simp⟩
      add_mem' := by
        intro x y hx hy
        obtain ⟨r, hr, hx, hx'⟩ := hx
        obtain ⟨s, hs, hy, hy'⟩ := hy
        exact ⟨r + s, add_nonneg hr hs, by simpa only [add_smul] using add_le_add hx hy,
          by simpa only [add_smul, neg_add] using add_le_add hx' hy'⟩
      smul_mem' := by
        intro c x hx
        obtain ⟨r, hr, hx, hx'⟩ := hx
        by_cases hc : 0 ≤ c
        · refine ⟨c * r, mul_nonneg hc hr, ?_, ?_⟩
          · simpa only [mul_smul] using OrderUnitSpace.smul_nonneg_mono c hc hx
          · simpa only [mul_smul, smul_neg] using OrderUnitSpace.smul_nonneg_mono c hc hx'
        · have hc' : 0 ≤ -c := neg_nonneg.mpr (le_of_not_ge hc)
          refine ⟨-c * r, mul_nonneg hc' hr, ?_, ?_⟩
          · simpa only [mul_smul, neg_smul, smul_neg, neg_neg] using
              OrderUnitSpace.smul_nonneg_mono (-c) hc' hx'
          · simpa only [mul_smul, neg_smul] using OrderUnitSpace.smul_nonneg_mono (-c) hc' hx }
  have strict_corner : StrictMono corner := by
    intro p q hpq
    refine lt_of_le_not_ge ?_ ?_
    · intro x hx
      obtain ⟨r, hr, hx, hx'⟩ := hx
      have h := OrderUnitSpace.smul_nonneg_mono r hr (show p.val ≤ q.val from hpq.le)
      exact ⟨r, hr, hx.trans h, hx'.trans h⟩
    · intro h
      have hq : q.val ∈ corner q :=
        ⟨1, zero_le_one, by simp, by simpa only [one_smul] using
          (neg_nonpos.mpr q.property.1.1).trans q.property.1.1⟩
      obtain ⟨r, _, hr, _⟩ := h hq
      exact (not_le_of_gt hpq) (below_smul p q.val q.property.1 hr)
  let dim (p : SharpEffect P) := Module.finrank ℝ (corner p)
  have strict_dim : StrictMono dim := Submodule.finrank_strictMono.comp strict_corner
  let : SemilatticeSup (SharpEffect P) :=
    { (inferInstance : PartialOrder (SharpEffect P)) with
      sup := join
      le_sup_left := fun a b => (hjoin a b).1
      le_sup_right := fun a b => (hjoin a b).2.1
      sup_le := fun a b c => (hjoin a b).2.2 c }
  let asSharp (a : Atom P) : SharpEffect P := ⟨a.val, a.property.1, a.property.2.1⟩
  let adjoin (x : SharpEffect P) (a : Atom P) : SharpEffect P := x ⊔ asSharp a
  let bot : SharpEffect P := ⟨0, he0, sp_zero 0 he0⟩
  intro u n m p q hp hq
  let chainFrom (xs : List (SharpEffect P)) : SharpEffect P → Prop :=
    xs.foldr (fun y rest x => x < y ∧ rest y) (fun x => x ≤ u)
  have chain_bound (xs : List (SharpEffect P)) (x : SharpEffect P) (h : chainFrom xs x) :
      xs.length + dim x ≤ dim u := by
    induction xs generalizing x with
    | nil => simpa only [List.length_nil, zero_add] using strict_dim.monotone (show x ≤ u from h)
    | cons y xs ih =>
      change x < y ∧ chainFrom xs y at h
      have hlen := ih y h.2
      have hdim := strict_dim h.1
      simp only [List.length_cons]
      omega
  let admitsChain (x : SharpEffect P) (k : ℕ) :=
    ∃ xs : List (SharpEffect P), xs.length = k ∧ chainFrom xs x
  -- The longest chain above x and below u has finitely many steps.
  let corank (x : SharpEffect P) := Nat.findGreatest (admitsChain x) (dim u)
  have corank_spec (x : SharpEffect P) (hx : x ≤ u) : admitsChain x (corank x) :=
    Nat.findGreatest_spec (P := admitsChain x) (Nat.zero_le _) ⟨[], rfl, hx⟩
  have le_corank (xs : List (SharpEffect P)) (x : SharpEffect P) (h : chainFrom xs x) :
      xs.length ≤ corank x :=
    Nat.le_findGreatest (P := admitsChain x)
      ((Nat.le_add_right _ _).trans (chain_bound xs x h)) ⟨xs, rfl, h⟩
  have corank_top : corank u = 0 := by
    obtain ⟨xs, hlen, h⟩ := corank_spec u le_rfl
    have hle := chain_bound xs u h
    omega
  -- Joining with one atom can collapse at most one step of a strict chain:
  -- at that step, the upper endpoint must already contain the atom.
  have lift_chain (a : Atom P) (ha : asSharp a ≤ u) (xs : List (SharpEffect P))
      (x : SharpEffect P) (h : chainFrom xs x) :
      ∃ ys : List (SharpEffect P), chainFrom ys (adjoin x a) ∧ xs.length ≤ ys.length + 1 := by
    induction xs generalizing x with
    | nil => exact ⟨[], sup_le (show x ≤ u from h) ha, Nat.zero_le _⟩
    | cons y xs ih =>
      change x < y ∧ chainFrom xs y at h
      have hxy : adjoin x a ≤ adjoin y a := sup_le_sup_right h.1.le _
      rcases lt_or_eq_of_le hxy with hlt | heq
      · obtain ⟨ys, hys, hlen⟩ := ih y h.2
        exact ⟨adjoin y a :: ys, ⟨hlt, hys⟩, Nat.succ_le_succ hlen⟩
      · have hy : y ≤ adjoin x a := by rw [heq]; exact le_sup_left
        have hn : ¬ asSharp a ≤ x := fun hax =>
          (not_le_of_gt h.1) (hy.trans (sup_le le_rfl hax))
        have hy_eq : y = adjoin x a := ((hcover x a hn).2 y h.1.le hy).resolve_left h.1.ne'
        exact ⟨xs, hy_eq ▸ h.2, le_rfl⟩
  have corank_adjoin (x : SharpEffect P) (a : Atom P) (hx : x ≤ u)
      (ha : asSharp a ≤ u) (hn : ¬ asSharp a ≤ x) : corank x = corank (adjoin x a) + 1 := by
    apply le_antisymm
    · obtain ⟨xs, hlen, hxs⟩ := corank_spec x hx
      obtain ⟨ys, hys, hle⟩ := lift_chain a ha xs x hxs
      rw [← hlen]
      exact hle.trans (Nat.succ_le_succ (le_corank ys _ hys))
    · obtain ⟨ys, hlen, hys⟩ := corank_spec (adjoin x a) (sup_le hx ha)
      have hs : chainFrom (adjoin x a :: ys) x := ⟨(hcover x a hn).1, hys⟩
      simpa only [List.length_cons, hlen] using le_corank _ _ hs
  -- Each partial sum advances the chain by one atomic cover.
  have frame_rank {k : ℕ} (f : Fin k → V) (hf : AtomFrame P u.val f) : corank bot = k := by
    let atom (i : Fin k) : Atom P := ⟨f i, hf.2 i⟩
    have effect_f (i : Fin k) : orderEffect (f i) := (hf.2 i).1
    have sum_le_u (s : Finset (Fin k)) : (∑ i ∈ s, f i) ≤ u.val := by
      rw [← hf.1.total]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        (fun i _ _ => (effect_f i).1)
    have effect_sum (s : Finset (Fin k)) : orderEffect (∑ i ∈ s, f i) :=
      ⟨Finset.sum_nonneg (fun i _ => (effect_f i).1), (sum_le_u s).trans u.property.1.2⟩
    have orth_sum (i : Fin k) (s : Finset (Fin k)) (his : i ∉ s) :
        P.sp (f i) (∑ j ∈ s, f j) = 0 := by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty, sp_zero _ (effect_f i)]
      | @insert j s hjs ih =>
        have hij : i ≠ j := fun h => his (Finset.mem_insert.mpr (Or.inl h))
        have his' : i ∉ s := fun hi => his (Finset.mem_insert_of_mem hi)
        have hs := effect_sum (insert j s)
        rw [Finset.sum_insert hjs] at hs ⊢
        rw [P.S1 _ _ _ (effect_f i) (effect_f j) (effect_sum s) hs,
          hf.1.orthogonal i j hij, ih his', add_zero]
    have partial_rank (s : Finset (Fin k)) :
        ∃ x : SharpEffect P, x.val = ∑ i ∈ s, f i ∧ corank bot = corank x + s.card := by
      induction s using Finset.induction_on with
      | empty => exact ⟨bot, by simp [bot], by simp⟩
      | @insert i s his ih =>
        obtain ⟨x, hx, hr⟩ := ih
        have hz : P.sp (f i) x.val = 0 := by rw [hx]; exact orth_sum i s his
        have hna : ¬ asSharp (atom i) ≤ x := by
          intro hle
          change f i ≤ x.val at hle
          have h := (hzero _ _ (asSharp (atom i)).property x.property.1).1 hz
          have hself := (hzero _ _ (asSharp (atom i)).property (effect_f i)).2 (hle.trans h)
          exact (hf.2 i).2.2.1 ((hf.2 i).2.1.symm.trans hself)
        refine ⟨adjoin x (atom i), ?_, ?_⟩
        · rw [Finset.sum_insert his]
          exact (join_sum x (asSharp (atom i)) hz).trans (congrArg (f i + ·) hx)
        · have hxu : x ≤ u := show x.val ≤ u.val from hx.symm ▸ sum_le_u s
          have hai : asSharp (atom i) ≤ u := by
            change f i ≤ u.val
            simpa only [Finset.sum_singleton] using sum_le_u {i}
          rw [hr, corank_adjoin x (atom i) hxu hai hna, Finset.card_insert_of_notMem his]
          omega
    obtain ⟨x, hx, hr⟩ := partial_rank Finset.univ
    have hxu : x = u := Subtype.ext (hx.trans hf.1.total)
    simpa [hxu, corank_top] using hr
  exact (frame_rank p hp).symm.trans (frame_rank q hq)

/-- Van de Wetering Corollary 24. Normalize a
vector into the corner effect interval. Each nonzero spectral term
lies below the corner by the ceiling formula. Add a frame of the sharp
remainder and use frame cardinality to obtain two atoms. -/
theorem two_atom_corner_spectra (P : OrderProduct V) (L : LeftMaps P)
    (hresolution : ∀ x : V, atomicResolution P x)
    (hbelow : ∀ p a, sharp P p → orderEffect a →
      (a ≤ p ↔ P.sp p a = a ∧ P.sp a p = a))
    (hdiff : ∀ p q, sharp P p → sharp P q → q ≤ p → sharp P (p - q))
    (hzero : ∀ p a, sharp P p → orderEffect a → (P.sp p a = 0 ↔ a ≤ orderUnit V - p))
    (hadd : ∀ p q, sharp P p → sharp P q → P.sp p q = 0 → sharp P (p + q))
    (hcard : ∀ (u : SharpEffect P) {n m : ℕ} {p : Fin n → V} {q : Fin m → V},
      AtomFrame P u.val p → AtomFrame P u.val q → n = m)
    (u : SharpEffect P) (p₀ : Fin 2 → V) (hp₀ : AtomFrame P u.val p₀) (K : OrderedCorner V u.val) :
    ∀ x : K.space, ∃ (p q : K.space) (a b : ℝ),
      atomicSharp P (p : V) ∧ atomicSharp P (q : V) ∧ P.sp p q = 0 ∧ p + q = K.unit ∧
      x = a • p + b • q ∧ (∀ t : ℝ, t • K.unit + x ∈ CornerCone K ↔ 0 ≤ t + a ∧ 0 ≤ t + b) := by
  classical
  let _ : IsOrderedAddMonoid V :=
    { add_le_add_left := fun _ _ h z => OrderUnitSpace.add_le_add_right' h z }
  have hmono {a : V} (ha : orderEffect a) : Monotone (L.map a) := by
    intro b c hbc
    exact OrderUnitSpace.le_of_sub_nonneg (by
      rw [← map_sub]
      exact L.positive a (c - b) ha (OrderUnitSpace.sub_nonneg_of_le hbc))
  have hread {n : ℕ} {p : Fin n → V} (hp : ∀ i, atomicSharp P (p i))
      (ho : ∀ i j, i ≠ j → P.sp (p i) (p j) = 0) (d : Fin n → ℝ) (i : Fin n) :
      L.map (p i) (∑ j, d j • p j) = d i • p i := by
    rw [map_sum, Finset.sum_eq_single i]
    · rw [map_smul, L.on_effects _ _ (hp i).1 (hp i).1, (hp i).2.1]
    · intro j _ hji
      rw [map_smul, L.on_effects _ _ (hp i).1 (hp j).1, ho i j hji.symm, smul_zero]
    · simp
  have hunit : sharp P (orderUnit V) :=
    ⟨OrderUnitSpace.isEffect_unit, P.S3 _ OrderUnitSpace.isEffect_unit⟩
  -- A positive vector bounded by a multiple of a sharp has its support below that sharp.
  have hlocal {b z : V} {R : ℝ} (hb : sharp P b) (hz : 0 ≤ z) (hzle : z ≤ R • b) :
      ∃ (n : ℕ) (p : Fin n → V) (c : Fin n → ℝ),
        (∀ i, atomicSharp P (p i)) ∧ (∀ i j, i ≠ j → P.sp (p i) (p j) = 0) ∧
        (∀ i, p i ≤ b) ∧ z = ∑ i, c i • p i := by
    let w := orderUnit V - b
    have hw : sharp P w := hdiff _ _ hunit hb hb.1.2
    have hwb : L.map w b = 0 := by
      rw [L.on_effects _ _ hw.1 hb.1, (hzero _ _ hw hb.1).2]
      simp [w]
    obtain ⟨n, p, c, hp, ho, _, hzsum, hc, _⟩ := hresolution z
    have hpos (i : Fin n) : 0 ≤ c i • p i :=
      OrderUnitSpace.smul_nonneg' (hc.1 hz i) (hp i).1.1
    have hple (i : Fin n) (hi : c i ≠ 0) : p i ≤ b := by
      have hterm : c i • p i ≤ z := by
        rw [hzsum]
        exact Finset.single_le_sum (fun j _ => hpos j) (Finset.mem_univ i)
      have hbound : L.map w (c i • p i) ≤ 0 := calc
        L.map w (c i • p i) ≤ L.map w z := hmono hw.1 hterm
        _ ≤ L.map w (R • b) := hmono hw.1 hzle
        _ = 0 := by rw [map_smul, hwb, smul_zero]
      have heq := le_antisymm hbound (L.positive _ _ hw.1 (hpos i))
      rw [map_smul, smul_eq_zero, L.on_effects _ _ hw.1 (hp i).1] at heq
      simpa [w] using (hzero _ _ hw (hp i).1).1 (heq.resolve_left hi)
    let I := {i : Fin n // c i ≠ 0}
    let m := Fintype.card I
    let e : Fin m ≃ I := (Fintype.equivFin I).symm
    refine ⟨m, fun i => p (e i).val, fun i => c (e i).val, fun i => hp (e i).val,
      fun i j hij => ho _ _ (fun h => hij (e.injective (Subtype.ext h))),
      fun i => hple _ (e i).property, ?_⟩
    calc
      z = ∑ i, c i • p i := hzsum
      _ = ∑ i ∈ Finset.univ.filter (fun i => c i ≠ 0), c i • p i :=
        (Finset.sum_filter_of_ne (p := fun i => c i ≠ 0) (f := fun i => c i • p i)
          (fun _ _ hi h => hi (by rw [h, zero_smul]))).symm
      _ = ∑ i : I, c i.val • p i.val := Finset.sum_subtype _ (by simp) _
      _ = _ := (e.sum_comp (fun i : I => c i.val • p i.val)).symm
  intro x
  have hu : orderEffect u.val := u.property.1
  obtain ⟨r, _, hlo, hhi⟩ := (K.membership (x : V)).1 x.property
  let y : V := (x : V) + r • u.val
  have hy : 0 ≤ y := by
    simpa only [neg_add_cancel] using OrderUnitSpace.add_le_add_right' hlo (r • u.val)
  have hyu : y ≤ (r + r) • u.val := by
    rw [add_smul]
    exact OrderUnitSpace.add_le_add_right' hhi _
  -- Choose a longest orthogonal family below u that represents y. Its length is bounded
  -- by the dimension because the left maps extract the coefficients of any linear relation.
  let Good (n : ℕ) := ∃ (p : Fin n → V) (c : Fin n → ℝ),
    (∀ i, atomicSharp P (p i)) ∧ (∀ i j, i ≠ j → P.sp (p i) (p j) = 0) ∧
    (∀ i, p i ≤ u.val) ∧ y = ∑ i, c i • p i
  obtain ⟨n, hn⟩ : ∃ n, Good n := hlocal u.property hy hyu
  have hbound (k : ℕ) (hk : Good k) : k ≤ Module.finrank ℝ V := by
    obtain ⟨p, _, hp, ho, _, _⟩ := hk
    have hli : LinearIndependent ℝ p := Fintype.linearIndependent_iff.2 (by
      intro d hd i
      have h := hread hp ho d i
      rw [hd, map_zero] at h
      exact (smul_eq_zero.mp h.symm).resolve_right (hp i).2.2.1)
    simpa only [Fintype.card_fin] using hli.fintype_card_le_finrank
  have hframe : ∃ (m : ℕ) (v : Fin m → V) (d : Fin m → ℝ),
      AtomFrame P u.val v ∧ (∀ i, v i ≤ u.val) ∧ (x : V) = ∑ i, d i • v i := by
    let m := Nat.findGreatest Good (Module.finrank ℝ V)
    have hm : Good m := Nat.findGreatest_spec (hbound n hn) hn
    obtain ⟨v, d, hv, ho, hle, hrep⟩ := hm
    have hsum (s : Finset (Fin m)) : sharp P (∑ i ∈ s, v i) ∧ (∑ i ∈ s, v i) ≤ u.val := by
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty]
        have h0 := OrderUnitSpace.isEffect_zero (V := V)
        exact ⟨⟨h0, (L.on_effects _ _ h0 h0).symm.trans (map_zero _)⟩, hu.1⟩
      | @insert i s his ih =>
        rw [Finset.sum_insert his]
        have hi := hv i
        have hz : P.sp (v i) (∑ j ∈ s, v j) = 0 := by
          rw [← L.on_effects _ _ hi.1 ih.1.1, map_sum]
          apply Finset.sum_eq_zero
          intro j hj
          rw [L.on_effects _ _ hi.1 (hv j).1, ho i j (fun hij => his (hij.symm ▸ hj))]
        have hs := hadd _ _ ⟨hi.1, hi.2.1⟩ ih.1 hz
        have hiu := (hbelow _ _ u.property hi.1).1 (hle i)
        have hsu := (hbelow _ _ u.property ih.1.1).1 ih.2
        have heq : P.sp u.val (v i + ∑ j ∈ s, v j) = v i + ∑ j ∈ s, v j := by
          rw [← L.on_effects _ _ hu hs.1, map_add, L.on_effects _ _ hu hi.1,
            L.on_effects _ _ hu ih.1.1, hiu.1, hsu.1]
        have hcomm := P.S6_sum _ _ _ hu hi.1 ih.1.1 hs.1
          (hiu.1.trans hiu.2.symm) (hsu.1.trans hsu.2.symm)
        exact ⟨hs, (hbelow _ _ u.property hs.1).2 ⟨heq, hcomm.symm.trans heq⟩⟩
    have htotal : (∑ i, v i) = u.val := by
      by_contra hne
      let z := u.val - ∑ i, v i
      have hs := hsum Finset.univ
      have hz := hdiff _ _ u.property hs.1 hs.2
      have hz0 : z ≠ 0 := fun h => hne (sub_eq_zero.mp h).symm
      have hex : ∃ q, atomicSharp P q ∧ q ≤ z := by
        obtain ⟨k, q, c, hq, _, hql, hzrep⟩ := hlocal hz hz.1.1
          (show z ≤ (1 : ℝ) • z by rw [one_smul])
        cases k with
        | zero => exact (hz0 (by simpa using hzrep)).elim
        | succ k => exact ⟨q 0, hq 0, hql 0⟩
      obtain ⟨q, hq, hql⟩ := hex
      have hqu : q ≤ u.val := hql.trans (sub_le_self _ hs.1.1.1)
      have hqorth (i : Fin m) : P.sp q (v i) = 0 := by
        have hvi : v i ≤ ∑ j, v j :=
          Finset.single_le_sum (fun j _ => (hv j).1.1) (Finset.mem_univ i)
        apply (hzero _ _ ⟨hq.1, hq.2.1⟩ (hv i).1).2
        apply le_sub_iff_add_le.mpr
        calc
          v i + q ≤ (∑ j, v j) + z := add_le_add hvi hql
          _ = u.val := add_sub_cancel _ _
          _ ≤ orderUnit V := hu.2
      have hnext : Good (m + 1) := by
        refine ⟨Fin.cons q v, Fin.cons 0 d, ?_, ?_, ?_, ?_⟩
        · simpa only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ] using And.intro hq hv
        · intro i j hij
          cases i using Fin.cases <;> cases j using Fin.cases
          · exact (hij rfl).elim
          · simpa only [Fin.cons_zero, Fin.cons_succ] using hqorth _
          · simpa only [Fin.cons_zero, Fin.cons_succ] using P.S4 _ _ hq.1 (hv _).1 (hqorth _)
          · simpa only [Fin.cons_succ] using ho _ _ (fun h => hij (congrArg Fin.succ h))
        · simpa only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ] using And.intro hqu hle
        · simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_smul, zero_add]
            using hrep
      exact Nat.not_succ_le_self m (Nat.le_findGreatest (hbound _ hnext) hnext)
    refine ⟨m, v, fun i => d i - r,
      ⟨⟨fun i => ⟨⟨(hv i).1, (hv i).2.1⟩, (hv i).2.2.1⟩, ho, htotal⟩, hv⟩, hle, ?_⟩
    calc
      (x : V) = y - r • u.val := by simp [y]
      _ = _ := by simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, htotal, ← hrep]
  obtain ⟨m, v, d, hv, hle, hres⟩ := hframe
  have hm := hcard u hv hp₀
  subst m
  let q (i : Fin 2) : K.space :=
    ⟨v i, (K.membership (v i)).2 ⟨1, zero_le_one, by
      rw [one_smul]
      exact (neg_nonpos.mpr hu.1).trans (hv.2 i).1.1,
      by simpa only [one_smul] using hle i⟩⟩
  refine ⟨q 0, q 1, d 0, d 1, hv.2 0, hv.2 1, hv.1.orthogonal 0 1 (by decide), ?_, ?_, ?_⟩
  · apply Subtype.ext
    change v 0 + v 1 = (K.unit : V)
    rw [K.unit_eq]
    simpa only [Fin.sum_univ_two] using hv.1.total
  · apply Subtype.ext
    change (x : V) = d 0 • v 0 + d 1 • v 1
    simpa only [Fin.sum_univ_two] using hres
  · intro t
    change 0 ≤ t • (K.unit : V) + (x : V) ↔ _
    rw [K.unit_eq]
    have hshift : t • u.val + (x : V) = ∑ i, (t + d i) • v i := by
      simp only [add_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hv.1.total, ← hres]
    rw [hshift]
    constructor
    · intro h
      have hcoeff (i : Fin 2) : 0 ≤ t + d i := by
        have hs := L.positive (v i) _ (hv.2 i).1 h
        rw [hread hv.2 hv.1.orthogonal (fun i => t + d i)] at hs
        by_contra! hn
        have hneg : (t + d i) • v i ≤ 0 := neg_nonneg.mp (by
          rw [← neg_smul]
          exact OrderUnitSpace.smul_nonneg' (neg_nonneg.mpr hn.le) (hv.2 i).1.1)
        exact (hv.2 i).2.2.1 ((smul_eq_zero.mp (le_antisymm hneg hs)).resolve_left (ne_of_lt hn))
      exact ⟨hcoeff 0, hcoeff 1⟩
    · rintro ⟨h0, h1⟩
      rw [Fin.sum_univ_two]
      exact OrderUnitSpace.add_nonneg (OrderUnitSpace.smul_nonneg' h0 (hv.2 0).1.1)
        (OrderUnitSpace.smul_nonneg' h1 (hv.2 1).1.1)

omit [FiniteDimensional ℝ V] in
/-- The vectors order-bounded by multiples of the corner unit form a real submodule. -/
theorem corner_positive_cone_1 (u : V) (hu : 0 ≤ u) :
    Nonempty (OrderedCorner V u) := by
  let S : Submodule ℝ V := {
    carrier := {x | ∃ r : ℝ, 0 ≤ r ∧ -(r • u) ≤ x ∧ x ≤ r • u}
    zero_mem' := by
      exact ⟨0, le_rfl, by simp, by simp⟩
    add_mem' := by
      rintro x y ⟨r, hr, hxr, hxr'⟩ ⟨s, hs, hys, hys'⟩
      refine ⟨r + s, add_nonneg hr hs, ?_, ?_⟩
      · have h : (-(r • u) + -(s • u)) ≤ x + y := by
          calc
            -(r • u) + -(s • u) ≤ x + -(s • u) :=
              OrderUnitSpace.add_le_add_right' hxr _
            _ ≤ x + y := OrderUnitSpace.add_le_add_left _ _ hys x
        simpa [add_smul, neg_add, add_comm] using h
      · have h : x + y ≤ r • u + s • u := by
          calc
            x + y ≤ r • u + y := OrderUnitSpace.add_le_add_right' hxr' _
            _ ≤ r • u + s • u := OrderUnitSpace.add_le_add_left _ _ hys' _
        simpa [add_smul] using h
    smul_mem' := by
      intro c x hx
      rcases hx with ⟨r, hr, hlow, hupp⟩
      by_cases hc : 0 ≤ c
      · refine ⟨c * r, mul_nonneg hc hr, ?_, ?_⟩
        · have h := OrderUnitSpace.smul_nonneg_mono c hc hlow
          simpa [smul_smul, smul_neg] using h
        · have h := OrderUnitSpace.smul_nonneg_mono c hc hupp
          simpa [smul_smul] using h
      · have hc' : c ≤ 0 := le_of_lt (lt_of_not_ge hc)
        have ht : 0 ≤ -c := neg_nonneg.mpr hc'
        have hlow' : -(r • u) ≤ -x := by
          have h := OrderUnitSpace.sub_nonneg_of_le hupp
          apply OrderUnitSpace.le_of_sub_nonneg
          simpa [sub_eq_add_neg, neg_neg, add_comm] using h
        have hupp' : -x ≤ r • u := by
          have h := OrderUnitSpace.sub_nonneg_of_le hlow
          apply OrderUnitSpace.le_of_sub_nonneg
          simpa [sub_eq_add_neg, neg_neg, add_comm] using h
        refine ⟨(-c) * r, mul_nonneg ht hr, ?_, ?_⟩
        · have h := OrderUnitSpace.smul_nonneg_mono (-c) ht hlow'
          simpa [smul_smul, smul_neg, neg_smul] using h
        · have h := OrderUnitSpace.smul_nonneg_mono (-c) ht hupp'
          simpa [smul_smul, neg_smul] using h
  }
  have hu' : -(u : V) ≤ u := by
    have h : -(u : V) ≤ 0 := by
      have h := OrderUnitSpace.add_le_add_left (0 : V) u hu (-u)
      simpa using h
    exact h.trans hu
  refine ⟨⟨S, ?_, ⟨u, 1, by norm_num, ?_, by simp⟩, rfl⟩⟩
  · intro x
    rfl
  · simpa using hu'

omit [FiniteDimensional ℝ V] in
/-- The corner cone inherits closure and the algebraic cone laws from ambient order. -/
theorem corner_positive_cone_2 (harch : ArchimedeanCone V) (hnorm : OrderNorm V)
    {u : V} (K : OrderedCorner V u) :
    IsClosed (CornerCone K) ∧ (0 : K.space) ∈ CornerCone K ∧
    (∀ x ∈ CornerCone K, ∀ y ∈ CornerCone K, x + y ∈ CornerCone K) ∧
    (∀ (t : ℝ), 0 ≤ t → ∀ x ∈ CornerCone K, t • x ∈ CornerCone K) ∧
    (∀ x ∈ CornerCone K, -x ∈ CornerCone K → x = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← isOpen_compl_iff]
    apply Metric.isOpen_iff.mpr
    intro x hx
    change ¬ 0 ≤ (x : V) at hx
    have hex : ∃ r : ℝ, 0 < r ∧ ¬ (-(r • orderUnit V) ≤ (x : V)) := by
      by_contra h
      apply hx
      apply harch
      intro r hr
      by_contra hle
      exact h ⟨r, hr, hle⟩
    rcases hex with ⟨r, hr, hnot⟩
    refine ⟨r, hr, ?_⟩
    intro y hy
    change dist y x < r at hy
    have hyV : ‖(y : V) - (x : V)‖ < r := by
      simpa [dist_eq_norm] using hy
    change ¬ 0 ≤ (y : V)
    intro hypos
    have hdist : ‖(x : V) - (y : V)‖ ≤ r :=
      le_of_lt (by simpa [norm_sub_rev] using hyV)
    have hbound := (hnorm ((x : V) - (y : V)) r hr.le).mp hdist
    have hxlower : -(r • orderUnit V) ≤ (x : V) := by
      have hstep := OrderUnitSpace.add_le_add_left _ _ hbound.1 (y : V)
      have hstep' : -(r • orderUnit V) + (y : V) ≤ (x : V) := by
        convert hstep using 1 <;> abel
      exact le_trans (OrderUnitSpace.le_add_of_nonneg_right hypos) hstep'
    exact hnot hxlower
  · change 0 ≤ (0 : V)
    exact le_rfl
  · intro x hx y hy
    change 0 ≤ (x : V) at hx
    change 0 ≤ (y : V) at hy
    change 0 ≤ (x : V) + (y : V)
    exact OrderUnitSpace.add_nonneg hx hy
  · intro t ht x hx
    change 0 ≤ (x : V) at hx
    change 0 ≤ t • (x : V)
    exact OrderUnitSpace.smul_nonneg' ht hx
  · intro x hx hneg
    change 0 ≤ (x : V) at hx
    change 0 ≤ -(x : V) at hneg
    have hle : (x : V) ≤ 0 := OrderUnitSpace.le_of_sub_nonneg (by simpa using hneg)
    apply Subtype.ext
    exact le_antisymm hle hx

/-- A finite basis of order-bounded corner vectors gives an ambient norm ball of positive
vectors around the corner unit. -/
theorem corner_positive_cone_3 (u : V) (K : OrderedCorner V u) :
    K.unit ∈ interior (CornerCone K) := by
  classical
  let b : Module.Basis (Fin (Module.finrank ℝ K.space)) ℝ K.space :=
    Module.finBasis ℝ K.space
  let r : Fin (Module.finrank ℝ K.space) → ℝ := fun i =>
    Classical.choose ((K.membership (b i : V)).mp (b i).property)
  have hr (i : Fin (Module.finrank ℝ K.space)) :
      0 ≤ r i ∧ -(r i • u) ≤ (b i : V) ∧ (b i : V) ≤ r i • u := by
    dsimp [r]
    exact Classical.choose_spec ((K.membership (b i : V)).mp (b i).property)
  have huMem : (u : V) ∈ K.space := by
    simpa only [K.unit_eq] using K.unit.property
  obtain ⟨s, hs, hsu, _⟩ := (K.membership u).mp huMem
  have hsum : 0 ≤ s • u + u := by
    have h := OrderUnitSpace.add_le_add_left (-(s • u)) u hsu (s • u)
    simpa [add_comm] using h
  have hspos : 0 < s + 1 := by linarith
  have hsum' : 0 ≤ (s + 1) • u := by
    simpa [add_smul] using hsum
  have hu : 0 ≤ u := by
    have h := OrderUnitSpace.smul_nonneg_mono ((s + 1)⁻¹)
      (by positivity) hsum'
    simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt hspos)] using h
  have sumNonnegAux (f : Fin (Module.finrank ℝ K.space) → V)
      (s : Finset (Fin (Module.finrank ℝ K.space)))
      (hf : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∑ i ∈ s, f i := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact OrderUnitSpace.add_nonneg (hf a (by simp))
          (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
  have sumLeAux (f g : Fin (Module.finrank ℝ K.space) → V)
      (hfg : ∀ i, f i ≤ g i) : (∑ i, f i) ≤ ∑ i, g i := by
    apply OrderUnitSpace.le_of_sub_nonneg
    rw [← Finset.sum_sub_distrib]
    apply sumNonnegAux (fun i => g i - f i) Finset.univ
    intro i hi
    exact OrderUnitSpace.sub_nonneg_of_le (hfg i)
  have negLeNegCustom {a b : V} (h : a ≤ b) : -b ≤ -a := by
    calc
      -b = (-a + -b) + a := by abel
      _ ≤ (-a + -b) + b := OrderUnitSpace.add_le_add_left a b h (-a + -b)
      _ = -a := by abel
  let gauge : K.space → ℝ := fun x =>
    ∑ i, |b.repr x i| * r i
  have hreprCont : Continuous
    (fun x : K.space => (b.repr x : Fin (Module.finrank ℝ K.space) → ℝ)) :=
    b.continuous_coe_repr
  have hcoord : ∀ i, Continuous (fun x : K.space => b.repr x i) := by
    intro i
    exact (continuous_apply i).comp hreprCont
  have hgauge : Continuous gauge := by
    dsimp [gauge]
    exact continuous_finsetSum Finset.univ (fun i hi =>
      (continuous_abs.comp (hcoord i)).mul continuous_const)
  let U : Set K.space := {x | gauge (x - K.unit) < 1}
  have hUopen : IsOpen U := by
    change IsOpen ((fun x : K.space => gauge (x - K.unit)) ⁻¹' Set.Iio 1)
    exact (hgauge.comp (continuous_id.sub continuous_const)).isOpen_preimage _ isOpen_Iio
  have hUcenter : K.unit ∈ U := by
    simp [U, gauge]
  have hUs : U ⊆ CornerCone K := by
    intro x hx
    change 0 ≤ (x : V)
    let d : K.space := x - K.unit
    have hsmall : gauge d < 1 := by
      simpa [d, U] using hx
    have hgNonneg : 0 ≤ gauge d := by
      dsimp [gauge]
      apply Finset.sum_nonneg
      intro i hi
      exact mul_nonneg (abs_nonneg _) (hr i).1
    have hlowTerm (i : Fin (Module.finrank ℝ K.space)) :
        -((|b.repr d i| * r i) • u) ≤ (b.repr d i) • (b i : V) := by
      by_cases hc : 0 ≤ b.repr d i
      · have h := OrderUnitSpace.smul_nonneg_mono (b.repr d i) hc (hr i).2.1
        simpa [abs_of_nonneg hc, smul_smul, mul_assoc] using h
      · have hc' : b.repr d i < 0 := lt_of_not_ge hc
        have h := OrderUnitSpace.smul_nonneg_mono (-(b.repr d i))
          (le_of_lt (neg_pos.mpr hc')) (hr i).2.2
        have hn := negLeNegCustom h
        simpa [abs_of_neg hc', smul_smul, mul_assoc] using hn
    have hrepr : (∑ i, (b.repr d i) • (b i : V)) = (d : V) := by
      have h := congrArg (fun y : K.space => (y : V)) (b.sum_repr d)
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using h
    have hlow : -((gauge d) • u) ≤ (d : V) := by
      calc
        -((gauge d) • u) = ∑ i, -((|b.repr d i| * r i) • u) := by
          rw [show gauge d = ∑ i, |b.repr d i| * r i from rfl,
            Finset.sum_smul, ← Finset.sum_neg_distrib]
        _ ≤ ∑ i, (b.repr d i) • (b i : V) :=
          sumLeAux _ _ hlowTerm
        _ = (d : V) := hrepr
    have hrem : 0 ≤ (1 - gauge d) • u :=
      OrderUnitSpace.smul_nonneg' (by linarith) hu
    have hleft : 0 ≤ -((gauge d) • u) + u := by
      have heq : (1 - gauge d) • u = -((gauge d) • u) + u := by
        rw [sub_smul, one_smul]
        abel
      rw [← heq]
      exact hrem
    have hadd := OrderUnitSpace.add_le_add_right' hlow u
    have hpos : 0 ≤ (d : V) + u := hleft.trans hadd
    have hxval : (x : V) = u + (d : V) := by
      change (x : V) = u + ((x : V) - (K.unit : V))
      rw [K.unit_eq]
      abel
    rw [hxval]
    simpa [add_comm] using hpos
  exact (interior_maximal hUs hUopen) hUcenter

/-- Van de Wetering Definition 14 and Lemma 26.
The two-sided interval bounds define a submodule, and Archimedeanness
makes the positive cone closed. A small ambient order-norm perturbation
in the submodule is bounded in the corner order norm by finite-dimensional
norm equivalence. -/
theorem corner_positive_cone (harch : ArchimedeanCone V) (hnorm : OrderNorm V)
    (u : V) (hu : 0 ≤ u) : ∃ K : OrderedCorner V u, ProperCone (CornerCone K) K.unit := by
  obtain ⟨K⟩ := corner_positive_cone_1 u hu
  obtain ⟨hc, hz, ha, hs, hp⟩ := corner_positive_cone_2 harch hnorm K
  exact ⟨K, ⟨hc, hz, ha, hs, hp, corner_positive_cone_3 u K⟩⟩

/-- Van de Wetering Proposition 8 restricted to a
corner. For positive a,b scale a p + b q to an effect, use S5 with its
rescaled reciprocal in the corner, and extend the restrictions by linearity.
Continuity of the determinant of the one-parameter restriction follows
from S2 on a basis of effects. -/
theorem corner_frame_rescalings (P : OrderProduct V) (L : LeftMaps P)
    (hright : ∀ a, orderEffect a → L.map a (orderUnit V) = a)
    (hscale : ∀ a, orderEffect a → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → L.map (t • a) = t • L.map a)
    (u : SharpEffect P) (K : OrderedCorner V u.val) (p q : K.space)
    (hp : sharp P (p : V)) (hq : sharp P (q : V)) (hpq : P.sp p q = 0) (hsum : p + q = K.unit) :
    Nonempty (FrameRescalings (CornerCone K) p q) := by
  classical
  have hu : orderEffect u.val := u.property.1
  have hpqu : (p : V) + (q : V) = u.val :=
    (congrArg (fun x : K.space => (x : V)) hsum).trans K.unit_eq
  have hneg {x y : V} (h : x ≤ y) : -y ≤ -x := by
    have h₁ := OrderUnitSpace.add_le_add_left x y h (-y)
    have h₂ := OrderUnitSpace.add_le_add_right' h₁ (-x)
    simpa [add_assoc] using h₂
  have hadd {x y z w : V} (h₁ : x ≤ y) (h₂ : z ≤ w) : x + z ≤ y + w :=
    (OrderUnitSpace.add_le_add_right' h₁ z).trans
      (OrderUnitSpace.add_le_add_left z w h₂ y)
  have hmono {a : V} (ha : orderEffect a) : Monotone (L.map a) := by
    intro x y hxy
    have hn : 0 ≤ y - x := by
      simpa [sub_eq_add_neg] using OrderUnitSpace.add_le_add_right' hxy (-x)
    have h := L.positive a (y - x) ha hn
    rw [map_sub] at h
    simpa [sub_eq_add_neg, add_assoc] using
      OrderUnitSpace.add_le_add_right' h (L.map a x)
  -- Every corner vector is a linear combination of effects below its unit.
  have hdecomp (x : K.space) : ∃ (r s : ℝ) (y : V),
      0 ≤ y ∧ y ≤ u.val ∧ (x : V) = r • y - s • u.val := by
    obtain ⟨s, hs, hlo, hhi⟩ := (K.membership _).mp x.property
    let r : ℝ := s + s + 1
    have hr : 0 < r := by dsimp [r]; positivity
    have hn : 0 ≤ (x : V) + s • u.val := by
      simpa using OrderUnitSpace.add_le_add_right' hlo (s • u.val)
    have hb : (x : V) + s • u.val ≤ r • u.val := calc
      _ ≤ s • u.val + s • u.val := OrderUnitSpace.add_le_add_right' hhi _
      _ = (s + s) • u.val := (add_smul _ _ _).symm
      _ ≤ r • u.val := OrderUnitSpace.smul_le_smul_of_le_of_nonneg
        (by dsimp [r]; linarith) hu.1
    refine ⟨r, s, r⁻¹ • ((x : V) + s • u.val),
      OrderUnitSpace.smul_nonneg' (inv_pos.mpr hr).le hn, ?_, ?_⟩
    · simpa [smul_smul, hr.ne'] using OrderUnitSpace.smul_nonneg_mono r⁻¹ (inv_pos.mpr hr).le hb
    · simp [smul_smul, hr.ne']
  have hagree {F G : V →ₗ[ℝ] V}
      (h : ∀ y : V, 0 ≤ y → y ≤ u.val → F y = G y) (x : K.space) :
      F (x : V) = G (x : V) := by
    obtain ⟨r, s, y, hy, hyu, hx⟩ := hdecomp x
    simp only [hx, map_sub, map_smul, h y hy hyu, h u.val hu.1 le_rfl]
  -- The left map of the corner unit fixes all effects below it.
  have hcompl : orderEffect (orderUnit V - u.val) := by
    constructor
    · simpa [sub_eq_add_neg] using OrderUnitSpace.add_le_add_right' hu.2 (-u.val)
    · simpa [sub_eq_add_neg] using
        OrderUnitSpace.add_le_add_left (-u.val) 0 (by simpa using hneg hu.1) (orderUnit V)
  have huu : L.map u.val u.val = u.val := (L.on_effects _ _ hu hu).trans u.property.2
  have huc : P.sp (orderUnit V - u.val) u.val = 0 := by
    rw [← P.S6_compl _ _ hu hu rfl, ← L.on_effects _ _ hu hcompl,
      map_sub, hright _ hu, huu, sub_self]
  have hfix (x : K.space) : L.map u.val (x : V) = (x : V) := by
    change L.map u.val (x : V) = (LinearMap.id : V →ₗ[ℝ] V) (x : V)
    apply hagree _ x
    intro y hy hyu
    have hye : orderEffect y := ⟨hy, hyu.trans hu.2⟩
    have h₁ : P.sp (orderUnit V - u.val) y = 0 := by
      rw [← L.on_effects _ _ hcompl hye]
      apply le_antisymm _ (L.positive _ _ hcompl hy)
      simpa only [L.on_effects _ _ hcompl hu, huc] using hmono hcompl hyu
    have h₂ := P.S4 _ _ hcompl hye h₁
    have hc := P.S6_compl _ _ hye hcompl (h₂.trans h₁.symm)
    have he : orderUnit V - (orderUnit V - u.val) = u.val := by abel
    rw [he] at hc
    rw [L.on_effects _ _ hu hye, ← hc, ← L.on_effects _ _ hye hu]
    have h := L.on_effects _ _ hye hcompl
    rw [h₂, map_sub, hright _ hye] at h
    exact (sub_eq_zero.mp h).symm
  let D (a b : ℝ) : V := a • (p : V) + b • (q : V)
  let I := Set.Icc (0 : ℝ) 1
  have hle_one {t : ℝ} {x : V} (ht : t ≤ 1) (hx : 0 ≤ x) : t • x ≤ x := by
    simpa using OrderUnitSpace.smul_le_smul_of_le_of_nonneg ht hx
  have hD_bounds {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) : 0 ≤ D a b ∧ D a b ≤ u.val := by
    constructor
    · simpa only [D, zero_add] using
        hadd (OrderUnitSpace.smul_nonneg' ha.1 hp.1.1) (OrderUnitSpace.smul_nonneg' hb.1 hq.1.1)
    · rw [← hpqu]
      exact hadd (hle_one ha.2 hp.1.1) (hle_one hb.2 hq.1.1)
  have hD {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) : orderEffect (D a b) :=
    ⟨(hD_bounds ha hb).1, (hD_bounds ha hb).2.trans hu.2⟩
  have heff_smul {t : ℝ} {x : V} (ht : t ∈ I) (hx : orderEffect x) : orderEffect (t • x) :=
    ⟨OrderUnitSpace.smul_nonneg' ht.1 hx.1, (hle_one ht.2 hx.1).trans hx.2⟩
  have hcomm_smul {x y : V} (hx : orderEffect x) (hy : orderEffect y)
      (hxy : P.sp x y = P.sp y x) {t : ℝ} (ht : t ∈ I) :
      P.sp x (t • y) = P.sp (t • y) x := by
    have hty := heff_smul ht hy
    rw [← L.on_effects _ _ hx hty, ← L.on_effects _ _ hty hx,
      hscale _ hy t ht.1 ht.2, LinearMap.smul_apply, map_smul,
      L.on_effects _ _ hx hy, L.on_effects _ _ hy hx, hxy]
  have hcomm {x : V} (hx : orderEffect x) (hxp : P.sp x p = P.sp p x)
      (hxq : P.sp x q = P.sp q x) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
      P.sp x (D a b) = P.sp (D a b) x :=
    P.S6_sum _ _ _ hx (heff_smul ha hp.1) (heff_smul hb hq.1) (hD ha hb)
      (hcomm_smul hx hp.1 hxp ha) (hcomm_smul hx hq.1 hxq hb)
  have hqp : P.sp q p = 0 := P.S4 _ _ hp.1 hq.1 hpq
  have hcomm_p {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) : P.sp p (D a b) = P.sp (D a b) p :=
    hcomm hp.1 rfl (hpq.trans hqp.symm) ha hb
  have hcomm_q {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) : P.sp q (D a b) = P.sp (D a b) q :=
    hcomm hq.1 (hqp.trans hpq.symm) rfl ha hb
  have hD_left {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) : L.map (D a b) p = a • (p : V) := by
    rw [L.on_effects _ _ (hD ha hb) hp.1, ← hcomm_p ha hb,
      ← L.on_effects _ _ hp.1 (hD ha hb)]
    simp [D, L.on_effects _ _ hp.1 hp.1, L.on_effects _ _ hp.1 hq.1, hp.2, hpq]
  have hD_right {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) : L.map (D a b) q = b • (q : V) := by
    rw [L.on_effects _ _ (hD ha hb) hq.1, ← hcomm_q ha hb,
      ← L.on_effects _ _ hq.1 (hD ha hb)]
    simp [D, L.on_effects _ _ hq.1 hp.1, L.on_effects _ _ hq.1 hq.1, hq.2, hqp]
  have hD_unit {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) : L.map (D a b) u.val = D a b := by
    rw [← hpqu, map_add, hD_left ha hb, hD_right ha hb]
  have hD_comp {a b c d : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) (hd : d ∈ I)
      (x : K.space) : L.map (D a b) (L.map (D c d) (x : V)) =
        L.map (D (a * c) (b * d)) (x : V) := by
    have he₁ := hD ha hb
    have he₂ := hD hc hd
    have hcomm' := hcomm he₁ (hcomm_p ha hb).symm (hcomm_q ha hb).symm hc hd
    have hprod : P.sp (D a b) (D c d) = D (a * c) (b * d) := by
      rw [← L.on_effects _ _ he₁ he₂]
      change L.map (D a b) (c • (p : V) + d • (q : V)) = D (a * c) (b * d)
      simp only [map_add, map_smul, hD_left ha hb, hD_right ha hb, smul_smul, D,
        mul_comm c a, mul_comm d b]
    change ((L.map (D a b)).comp (L.map (D c d))) (x : V) = _
    apply hagree _ x
    intro y hy hyu
    have he : orderEffect y := ⟨hy, hyu.trans hu.2⟩
    change L.map (D a b) (L.map (D c d) y) = _
    rw [L.on_effects _ _ he₂ he, L.on_effects _ _ he₁ (P.closed _ _ he₂ he),
      P.S5 _ _ _ he₁ he₂ he hcomm', ← L.on_effects _ _ (P.closed _ _ he₁ he₂) he, hprod]
  -- Normalize the two coefficients into the effect interval. The resulting
  -- scaled map is unchanged if a larger normalizing constant is used.
  let A (a b : ℝ) : V →ₗ[ℝ] V :=
    max a b • L.map (D (a / max a b) (b / max a b))
  have hmpos {a b : ℝ} (ha : 0 < a) : 0 < max a b := ha.trans_le (le_max_left a b)
  have hratio {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (har : a ≤ r) : a / r ∈ I :=
    ⟨div_nonneg ha hr.le, (div_le_one₀ hr).mpr har⟩
  have hratios {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      a / max a b ∈ I ∧ b / max a b ∈ I :=
    ⟨hratio ha.le (hmpos ha) (le_max_left a b), hratio hb.le (hmpos ha) (le_max_right a b)⟩
  have hnormalize {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hmr : max a b ≤ r) :
      A a b = r • L.map (D (a / r) (b / r)) := by
    have hm : 0 < max a b := hmpos ha
    have hr := hm.trans_le hmr
    obtain ⟨ha', hb'⟩ := hratios ha hb
    have ht := hratio hm.le hr hmr
    have hcancel (z : ℝ) : (max a b / r) * (z / max a b) = z / r := by
      rw [div_mul_div_comm, mul_comm (max a b) z, mul_div_mul_right _ _ hm.ne']
    have hDscale : (max a b / r) • D (a / max a b) (b / max a b) = D (a / r) (b / r) := by
      simp only [D, smul_add, smul_smul, hcancel]
    rw [← hDscale, hscale _ (hD ha' hb') _ ht.1 ht.2, smul_smul,
      mul_comm r (max a b / r), div_mul_cancel₀ _ hr.ne']
  have hA_comp {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
      (x : K.space) : A a b (A c d (x : V)) = A (a * c) (b * d) (x : V) := by
    obtain ⟨ha', hb'⟩ := hratios ha hb
    obtain ⟨hc', hd'⟩ := hratios hc hd
    have hle : max (a * c) (b * d) ≤ max a b * max c d := max_le
      (mul_le_mul (le_max_left a b) (le_max_left c d) hc.le (hmpos ha).le)
      (mul_le_mul (le_max_right a b) (le_max_right c d) hd.le (hmpos ha).le)
    change max a b • L.map (D (a / max a b) (b / max a b))
      (max c d • L.map (D (c / max c d) (d / max c d)) (x : V)) = _
    rw [map_smul, smul_smul, hD_comp ha' hb' hc' hd' x,
      hnormalize (mul_pos ha hc) (mul_pos hb hd) hle, div_mul_div_comm, div_mul_div_comm]
    rfl
  have hA_mem {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : K.space) : A a b (x : V) ∈ K.space := by
    obtain ⟨ha', hb'⟩ := hratios ha hb
    obtain ⟨r, hr, hxlo, hxhi⟩ := (K.membership _).mp x.property
    let z := D (a / max a b) (b / max a b)
    have hzu : L.map z u.val = z := hD_unit ha' hb'
    have hrz : r • z ≤ r • u.val := OrderUnitSpace.smul_nonneg_mono r hr (hD_bounds ha' hb').2
    have hm := hmono (hD ha' hb')
    change max a b • L.map z (x : V) ∈ K.space
    apply K.space.smul_mem
    refine (K.membership _).mpr ⟨r, hr, ?_, ?_⟩
    · calc
        -(r • u.val) ≤ -(r • z) := hneg hrz
        _ = L.map z (-(r • u.val)) := by rw [map_neg, map_smul, hzu]
        _ ≤ L.map z (x : V) := hm hxlo
    · calc
        L.map z (x : V) ≤ L.map z (r • u.val) := hm hxhi
        _ = r • z := by rw [map_smul, hzu]
        _ ≤ r • u.val := hrz
  have hA_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x : V} (hx : 0 ≤ x) : 0 ≤ A a b x := by
    obtain ⟨ha', hb'⟩ := hratios ha hb
    exact OrderUnitSpace.smul_nonneg' (hmpos ha).le (L.positive _ _ (hD ha' hb') hx)
  have hA_scalar {a : ℝ} (ha : 0 < a) (x : K.space) : A a a (x : V) = a • (x : V) := by
    have hD11 : D 1 1 = u.val := by simpa [D] using hpqu
    simp [A, ha.ne', hD11, hfix x]
  -- The reciprocal coefficients give the inverse on the corner.
  have hA_cancel {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
      (hac : a * c = 1) (hbd : b * d = 1) (x : K.space) : A a b (A c d (x : V)) = (x : V) := by
    rw [hA_comp ha hb hc hd x, hac, hbd, hA_scalar zero_lt_one x, one_smul]
  let B (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : K.space →ₗ[ℝ] K.space :=
    LinearMap.codRestrict K.space ((A a b).domRestrict K.space) (hA_mem ha hb)
  let G (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : K.space ≃ₗ[ℝ] K.space :=
    LinearEquiv.ofLinearMap (B a b ha hb) (B a⁻¹ b⁻¹ (inv_pos.mpr ha) (inv_pos.mpr hb))
      (by
        ext x
        exact hA_cancel ha hb (inv_pos.mpr ha) (inv_pos.mpr hb)
          (mul_inv_cancel₀ ha.ne') (mul_inv_cancel₀ hb.ne') x)
      (by
        ext x
        exact hA_cancel (inv_pos.mpr ha) (inv_pos.mpr hb) ha hb
          (inv_mul_cancel₀ ha.ne') (inv_mul_cancel₀ hb.ne') x)
  let act (a b : ℝ) : K.space ≃ₗ[ℝ] K.space :=
    if h : 0 < a ∧ 0 < b then G a b h.1 h.2 else LinearEquiv.refl ℝ K.space
  have hact {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : K.space) :
      ((act a b x : K.space) : V) = A a b (x : V) := by
    have hab : 0 < a ∧ 0 < b := ⟨ha, hb⟩
    simpa only [act, dif_pos hab] using
      (show ((G a b ha hb x : K.space) : V) = A a b (x : V) from rfl)
  refine ⟨{
    act := act
    preserves := ?_
    on_left := ?_
    on_right := ?_
    scalar := ?_
    cont_det := ?_
    comp := ?_ }⟩
  · intro a b ha hb x
    change 0 ≤ ((act a b x : K.space) : V) ↔ 0 ≤ (x : V)
    rw [hact ha hb]
    refine ⟨fun hx => ?_, hA_pos ha hb⟩
    have h := hA_pos (inv_pos.mpr ha) (inv_pos.mpr hb) hx
    rwa [hA_cancel (inv_pos.mpr ha) (inv_pos.mpr hb) ha hb
      (inv_mul_cancel₀ ha.ne') (inv_mul_cancel₀ hb.ne') x] at h
  · intro a b ha hb
    apply Subtype.ext
    obtain ⟨ha', hb'⟩ := hratios ha hb
    rw [hact ha hb]
    change max a b • L.map (D (a / max a b) (b / max a b)) p = a • (p : V)
    rw [hD_left ha' hb', smul_smul, mul_comm (max a b), div_mul_cancel₀ _ (hmpos ha).ne']
  · intro a b ha hb
    apply Subtype.ext
    obtain ⟨ha', hb'⟩ := hratios ha hb
    rw [hact ha hb]
    change max a b • L.map (D (a / max a b) (b / max a b)) q = b • (q : V)
    rw [hD_right ha' hb', smul_smul, mul_comm (max a b), div_mul_cancel₀ _ (hmpos ha).ne']
  · intro a ha x
    apply Subtype.ext
    rw [hact ha ha]
    exact hA_scalar ha x
  · -- S2 gives continuity on effects; linearity extends it to each column
    -- of the matrix of the restriction to the corner.
    let m (t : ℝ) := max (Real.exp t) 1
    let z (t : ℝ) := D (Real.exp t / m t) (1 / m t)
    have hm : Continuous m := Real.continuous_exp.max continuous_const
    have hne (t : ℝ) : m t ≠ 0 := (hmpos (b := 1) (Real.exp_pos t)).ne'
    have hz : Continuous z :=
      ((Real.continuous_exp.div hm hne).smul continuous_const).add
        ((continuous_const.div hm hne).smul continuous_const)
    have he (t : ℝ) : orderEffect (z t) :=
      let h := hratios (Real.exp_pos t) zero_lt_one
      hD h.1 h.2
    have hAy (y : V) (hy : orderEffect y) : Continuous (fun t : ℝ => A (Real.exp t) 1 y) := by
      have hf : Continuous (fun t : ℝ => P.sp (z t) y) := (P.S2 y hy).comp_continuous hz he
      have h (t : ℝ) : L.map (z t) y = P.sp (z t) y := L.on_effects _ _ (he t) hy
      change Continuous (fun t : ℝ => m t • L.map (z t) y)
      simp_rw [h]
      exact hm.smul hf
    have hvec (x : K.space) : Continuous (fun t : ℝ => act (Real.exp t) 1 x) := by
      have hw : Continuous (fun t : ℝ => ((act (Real.exp t) 1 x : K.space) : V)) := by
        have ha (t : ℝ) := hact (Real.exp_pos t) zero_lt_one x
        obtain ⟨r, s, y, hy, hyu, hx⟩ := hdecomp x
        simp_rw [ha, hx, map_sub, map_smul]
        exact ((hAy y ⟨hy, hyu.trans hu.2⟩).const_smul r).sub ((hAy u.val hu).const_smul s)
      exact hw.subtype_mk (fun t => (act (Real.exp t) 1 x).property)
    let basis := Module.finBasis ℝ K.space
    simp_rw [← LinearMap.det_toMatrix basis]
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    simp only [LinearMap.toMatrix_apply]
    exact (basis.coord i).continuous_of_finiteDimensional.comp (hvec (basis j))
  · intro a b c d ha hb hc hd x
    apply Subtype.ext
    rw [hact ha hb, hact hc hd, hact (mul_pos ha hc) (mul_pos hb hd)]
    exact hA_comp ha hb hc hd x

end TwoCopies.Selectors.Reconstruction
