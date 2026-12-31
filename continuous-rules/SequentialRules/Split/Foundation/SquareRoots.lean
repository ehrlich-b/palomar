module

public import SequentialRules.Lib.Established

@[expose] public section


noncomputable section
open scoped BigOperators
open EuclideanJordan
namespace SequentialRules.Split

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

/-- sec:eja. Compute the positive square root in resolve a. -/
theorem sqrt_spec (a : J) (ha : Positive a) : Positive (sqrt a) ∧ sqrt a*sqrt a = a := by
  classical
  let R := resolve a
  have hso : IsSoS (jmulₗ J) a := by
    obtain ⟨x, hx⟩ := ha
    have h := isSoS_iff_exists_sq (jmulₗ_comm (J := J)) jmulₗ_jordan
      jmulₗ_formallyReal jmulₗ_inner_assoc (1 : J) jmulₗ_one_mul a
    exact h.mpr ⟨x, hx.symm⟩
  have heigNonneg (i : Fin R.n) : 0 ≤ R.eigenvalue i :=
    nonneg_coeff_of_isSoS (jmulₗ_comm (J := J)) jmulₗ_jordan
      jmulₗ_inner_assoc (fun j => R.frame.orthIdem.idem j)
      (fun j k hjk => R.frame.orthIdem.orth j k hjk) R.equation hso
      (R.frame.primitive i).ne_zero
  have hsqrt : sqrt a = ∑ i, Real.sqrt (R.eigenvalue i) • R.frame.p i := by
    rfl
  have mul_add (x y z : J) : x * (y + z) = x * y + x * z := by
    rw [EuclideanJordanAlgebra.mul_comm x (y + z), EuclideanJordanAlgebra.add_mul,
      EuclideanJordanAlgebra.mul_comm y x, EuclideanJordanAlgebra.mul_comm z x]
  have mul_smul (r : ℝ) (x y : J) : x * (r • y) = r • (x * y) := by
    rw [EuclideanJordanAlgebra.mul_comm x (r • y), EuclideanJordanAlgebra.smul_mul,
      EuclideanJordanAlgebra.mul_comm y x]
  have mul_zero (x : J) : x * 0 = 0 := by
    simpa only [zero_smul] using mul_smul 0 x (0 : J)
  have mul_sum {ι : Type} (s : Finset ι) (x : J) (q : ι → J) :
      x * (∑ i ∈ s, q i) = ∑ i ∈ s, x * q i := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [mul_zero]
    | @insert i s hi ih => simp only [Finset.sum_insert hi, mul_add, ih]
  have sum_mul {ι : Type} (s : Finset ι) (q : ι → J) (x : J) :
      (∑ i ∈ s, q i) * x = ∑ i ∈ s, q i * x := by
    calc
      (∑ i ∈ s, q i) * x = x * (∑ i ∈ s, q i) := EuclideanJordanAlgebra.mul_comm _ _
      _ = ∑ i ∈ s, x * q i := mul_sum s x q
      _ = ∑ i ∈ s, q i * x := Finset.sum_congr rfl fun i _ => EuclideanJordanAlgebra.mul_comm _ _
  let f : Fin R.n → J := fun i => Real.sqrt (R.eigenvalue i) • R.frame.p i
  have hdiag (i : Fin R.n) : f i * f i = (Real.sqrt (R.eigenvalue i))^2 • R.frame.p i := by
    dsimp [f]
    rw [EuclideanJordanAlgebra.smul_mul, mul_smul, R.frame.orthIdem.idem i, smul_smul]
    simp [pow_two]
  have hoff (i j : Fin R.n) (hij : j ≠ i) : f i * f j = 0 := by
    dsimp [f]
    simp [EuclideanJordanAlgebra.smul_mul, mul_smul,
      R.frame.orthIdem.orth i j (Ne.symm hij)]
  have hcross (i : Fin R.n) : ∑ j, f i * f j =
      (Real.sqrt (R.eigenvalue i))^2 • R.frame.p i := by
    rw [Finset.sum_eq_single i]
    · exact hdiag i
    · intro j _ hji
      exact hoff i j hji
    · simp
  have hdouble : (∑ i, f i) * (∑ j, f j) =
      ∑ i, (Real.sqrt (R.eigenvalue i))^2 • R.frame.p i := by
    calc
      (∑ i, f i) * (∑ j, f j) = ∑ i, ∑ j, f i * f j := by
        rw [sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        exact mul_sum Finset.univ (f i) f
      _ = ∑ i, (Real.sqrt (R.eigenvalue i))^2 • R.frame.p i := by
        apply Finset.sum_congr rfl
        intro i _
        exact hcross i
  have hpos : Positive (sqrt a) := by
    apply (SequentialRules.square_cone_selfdual (sqrt a)).2
    intro b hb
    rw [hsqrt, sum_inner]
    apply Finset.sum_nonneg
    intro i _
    rw [real_inner_smul_left]
    apply mul_nonneg (Real.sqrt_nonneg _)
    have hp : Positive (R.frame.p i) := ⟨R.frame.p i, R.frame.orthIdem.idem i⟩
    rw [real_inner_comm]
    exact (SequentialRules.square_cone_selfdual b).1 hb _ hp
  refine ⟨hpos, ?_⟩
  calc
    sqrt a * sqrt a = (∑ i, f i) * (∑ j, f j) := by rw [hsqrt]
    _ = ∑ i, (Real.sqrt (R.eigenvalue i))^2 • R.frame.p i := hdouble
    _ = ∑ i, R.eigenvalue i • R.frame.p i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.sq_sqrt (heigNonneg i)]
    _ = a := R.equation.symm

/-- sec:eja. The nonnegative coefficients invert squaring. -/
theorem unique_positive_square (x y : J) (hx : Positive x) (hy : Positive y)
    (hxy : x * x = y * y) : x = y := by
  let d : J := x - y
  have hfactor : (x + y) * (x - y) = 0 := by
    calc
      (x + y) * (x - y) = x * x - y * y := by
        simp only [mul_sub, add_mul]
        rw [EuclideanJordanAlgebra.mul_comm y x]
        abel
      _ = 0 := sub_eq_zero.mpr hxy
  have hpair : inner ℝ x (d * d) + inner ℝ y (d * d) = 0 := by
    calc
      _ = inner ℝ (x + y) (d * d) := by rw [← inner_add_left]
      _ = inner ℝ ((x + y) * d) d := by rw [← EuclideanJordanAlgebra.inner_assoc']
      _ = 0 := by rw [hfactor]; simp
  have hnonnegX : 0 ≤ inner ℝ x (d * d) :=
    (square_cone_selfdual x).mp hx (d * d) ⟨d, rfl⟩
  have hnonnegY : 0 ≤ inner ℝ y (d * d) :=
    (square_cone_selfdual y).mp hy (d * d) ⟨d, rfl⟩
  have hxd : inner ℝ x (d * d) = 0 := by linarith
  have hyd : inner ℝ y (d * d) = 0 := by linarith
  have hkernel (a : J) (ha : Positive a) (hzero : inner ℝ a (d * d) = 0) :
      a * d = 0 := by
    have hcross (w : J) : inner ℝ a (d * w) = 0 := by
      let c : ℝ := inner ℝ a (d * w)
      let q : ℝ := inner ℝ a (w * w)
      have hq : 0 ≤ q := by
        dsimp [q]
        exact (square_cone_selfdual a).mp ha (w * w) ⟨w, rfl⟩
      have hsquare (t : ℝ) :
          (d + t • w) * (d + t • w) = d * d + (2 * t) • (d * w) + t ^ 2 • (w * w) := by
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_comm w d]
        module
      have hquad (t : ℝ) :
          inner ℝ a ((d + t • w) * (d + t • w)) =
            inner ℝ a (d * d) + (2 * t) * c + t ^ 2 * q := by
        rw [hsquare, inner_add_right, inner_add_right, real_inner_smul_right,
          real_inner_smul_right]
      let t : ℝ := -c / (q + 1)
      have hden : q + 1 ≠ 0 := ne_of_gt (by linarith)
      have hnonneg : 0 ≤ (2 * t) * c + t ^ 2 * q := by
        have h := (square_cone_selfdual a).mp ha
          ((d + t • w) * (d + t • w)) ⟨d + t • w, rfl⟩
        rw [hquad t, hzero] at h
        simpa using h
      have hrel : (2 * t) * c + t ^ 2 * q = -(t ^ 2 * (q + 2)) := by
        dsimp [t]
        field_simp [hden]
        ring
      have hpos : 0 < q + 2 := by linarith
      have hprodle : t ^ 2 * (q + 2) ≤ 0 := by
        rw [hrel] at hnonneg
        linarith
      have hprodge : 0 ≤ t ^ 2 * (q + 2) :=
        mul_nonneg (sq_nonneg t) (le_of_lt hpos)
      have hprod : t ^ 2 * (q + 2) = 0 := le_antisymm hprodle hprodge
      have ht2 : t ^ 2 = 0 := (mul_eq_zero.mp hprod).resolve_right (ne_of_gt hpos)
      have ht : t = 0 := by nlinarith [sq_nonneg t]
      have hc : c = 0 := by
        dsimp [t] at ht
        field_simp [hden] at ht
        linarith
      exact hc
    have hself : inner ℝ (a * d) (a * d) = 0 := by
      rw [EuclideanJordanAlgebra.inner_assoc']
      exact hcross (a * d)
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp hself
  have hxm : x * d = 0 := hkernel x hx hxd
  have hym : y * d = 0 := hkernel y hy hyd
  have hxsub : x * (x - y) = 0 := by simpa [d] using hxm
  have hysub : y * (x - y) = 0 := by simpa [d] using hym
  have hd2 : d * d = 0 := by
    calc
      d * d = (x - y) * (x - y) := by rfl
      _ = x * (x - y) - y * (x - y) := by rw [sub_mul]
      _ = 0 := by rw [hxsub, hysub]; simp
  have hdinner : inner ℝ d d = 0 := by
    calc
      inner ℝ d d = inner ℝ d (d * (1 : J)) := by
        rw [EuclideanJordanAlgebra.mul_comm d 1, EuclideanJordanAlgebra.one_mul]
      _ = inner ℝ (d * d) (1 : J) := (EuclideanJordanAlgebra.inner_assoc d d 1).symm
      _ = 0 := by rw [hd2]; simp
  have hd : d = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp hdinner
  exact sub_eq_zero.mp (by simpa [d] using hd)

/-- prop:singular. The spectral root graph is the closed positive square relation. -/
theorem positive_square_graph_closed (r : J → J)
    (hr : ∀ a, Positive a → Positive (r a) ∧ r a * r a = a)
    (hu : ∀ x y : J, Positive x → Positive y → x * x = y * y → x = y) :
    IsClosed {p : J × J | Positive p.1 ∧ p.2 = r p.1} := by
  have hposClosed : IsClosed {x : J | Positive x} := by
    have heq : {x : J | Positive x} =
        ⋂ b : {y : J // Positive y}, {x : J | 0 ≤ inner ℝ x b.1} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro hx b
        exact (SequentialRules.square_cone_selfdual x).mp hx b.1 b.2
      · intro hx
        apply (SequentialRules.square_cone_selfdual x).mpr
        intro b hb
        exact hx ⟨b, hb⟩
    rw [heq]
    apply isClosed_iInter
    intro b
    change IsClosed ((fun x : J => inner ℝ x b.1) ⁻¹' Set.Ici (0 : ℝ))
    exact isClosed_Ici.preimage
      (continuous_inner.comp (continuous_id.prodMk continuous_const))
  have hgraph : {p : J × J | Positive p.1 ∧ p.2 = r p.1} =
      {p : J × J | Positive p.1 ∧ Positive p.2 ∧ p.2 * p.2 = p.1} := by
    ext p
    constructor
    · rintro ⟨hp, hpr⟩
      rcases hr p.1 hp with ⟨hroot, hsquare⟩
      exact ⟨hp, hpr ▸ hroot, by rw [hpr]; exact hsquare⟩
    · rintro ⟨hp, hp2, hsquare⟩
      refine ⟨hp, ?_⟩
      exact hu p.2 (r p.1) hp2 (hr p.1 hp).1
        (hsquare.trans (hr p.1 hp).2.symm)
  have hposFst : IsClosed {p : J × J | Positive p.1} :=
    hposClosed.preimage continuous_fst
  have hposSnd : IsClosed {p : J × J | Positive p.2} :=
    hposClosed.preimage continuous_snd
  let B : J →L[ℝ] J →L[ℝ] J :=
    ((LinearMap.toContinuousLinearMap : (J →ₗ[ℝ] J) ≃ₗ[ℝ] (J →L[ℝ] J)).toLinearMap.comp
      (jmulₗ J)).toContinuousLinearMap
  have hB (x y : J) : B x y = x * y := rfl
  have hmulB : Continuous (fun p : J × J => B p.1 p.2) := B.continuous₂
  have hmul : Continuous (fun p : J × J => p.2 * p.2) := by
    have hmul' : Continuous (fun p : J × J => B p.2 p.2) := by
      convert hmulB.comp (continuous_snd.prodMk continuous_snd) using 1
      rfl
    simpa only [hB] using hmul'
  have hsquare : IsClosed {p : J × J | p.2 * p.2 = p.1} :=
    isClosed_eq hmul continuous_fst
  rw [hgraph]
  exact hposFst.inter (hposSnd.inter hsquare)

/-- prop:singular. Bound square roots by the pairing of the input with the unit. -/
theorem positive_square_bounded (r : J → J)
    (hr : ∀ a, Positive a → Positive (r a) ∧ r a * r a = a)
    (K : Set J) (hK : Bornology.IsBounded K) :
    Bornology.IsBounded (r '' (K ∩ {a | Positive a})) := by
  have hcont : Continuous (fun a : J => inner ℝ a (1 : J)) :=
    continuous_id.inner continuous_const
  obtain ⟨C, hC⟩ := (hK.isCompact_closure.image hcont).bddAbove
  refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt C, ?_⟩
  rintro _ ⟨a, ⟨haK, ha⟩, rfl⟩
  apply Real.le_sqrt_of_sq_le
  have hle : inner ℝ a (1 : J) ≤ C := hC ⟨a, subset_closure haK, rfl⟩
  rwa [← (hr a ha).2, EuclideanJordanAlgebra.inner_assoc,
    EuclideanJordanAlgebra.mul_comm (r a) (1 : J), EuclideanJordanAlgebra.one_mul,
    real_inner_self_eq_norm_sq] at hle

/-- prop:singular. Compactness gives relative continuity on the closed cone. -/
theorem positive_section_continuous (r : J → J)
    (hg : IsClosed {p : J × J | Positive p.1 ∧ p.2 = r p.1})
    (hb : ∀ K : Set J, Bornology.IsBounded K →
      Bornology.IsBounded (r '' (K ∩ {a | Positive a}))) :
    ContinuousOn r {a | Positive a} := by
  rw [Metric.continuousOn_iff]
  intro a ha ε hε
  by_contra hδ
  have hbad : ∀ n : ℕ, ∃ b : J,
      Positive b ∧ dist b a < 1 / ((n : ℝ) + 1) ∧ ε ≤ dist (r b) (r a) := by
    intro n
    by_contra hnone
    apply hδ
    refine ⟨1 / ((n : ℝ) + 1), by positivity, ?_⟩
    intro b hb hba
    by_contra hnot
    exact hnone ⟨b, hb, hba, le_of_not_gt hnot⟩
  choose u hu using hbad
  have hdist : Filter.Tendsto (fun n => dist (u n) a) Filter.atTop (nhds 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => dist_nonneg)
      (fun n => (hu n).2.1.le)
  have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds a) :=
    tendsto_iff_dist_tendsto_zero.mpr hdist
  let K : Set J := Metric.closedBall a 1
  have hK : Bornology.IsBounded K := Metric.isBounded_closedBall
  let T : Set J := r '' (K ∩ {b : J | Positive b})
  have hT : Bornology.IsBounded T := hb K hK
  have hval : ∀ n, r (u n) ∈ T := by
    intro n
    change r (u n) ∈ r '' (K ∩ {b : J | Positive b})
    refine ⟨u n, ⟨Metric.mem_closedBall.mpr ?_, (hu n).1⟩, rfl⟩
    apply (hu n).2.1.le.trans
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).2
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hcompact : IsCompact (closure T) := hT.isCompact_closure
  obtain ⟨y, -, φ, hφ, hφtend⟩ :=
    hcompact.tendsto_subseq (fun n => subset_closure (hval n))
  have huseq : Filter.Tendsto (u ∘ φ) Filter.atTop (nhds a) :=
    hu_tendsto.comp hφ.tendsto_atTop
  have hpair : Filter.Tendsto (fun n => (u (φ n), r (u (φ n)))) Filter.atTop (nhds (a, y)) := by
    exact Filter.Tendsto.prodMk_nhds huseq hφtend
  have hgraph : Positive a ∧ y = r a := by
    have hm : (a, y) ∈ {p : J × J | Positive p.1 ∧ p.2 = r p.1} :=
      hg.mem_of_tendsto hpair (Filter.Eventually.of_forall fun n => ⟨(hu (φ n)).1, rfl⟩)
    exact hm
  have hclose : ∀ᶠ n : ℕ in Filter.atTop, dist (r (u (φ n))) (r a) < ε := by
    filter_upwards [hφtend.eventually (Metric.ball_mem_nhds y hε)] with n hn
    simpa [Metric.mem_ball, hgraph.2] using hn
  obtain ⟨n, hn⟩ := hclose.exists
  exact (not_lt_of_ge (hu (φ n)).2.2) hn

/-- prop:singular. Continuity includes zero and singular effects. -/
theorem sqrt_continuous : ContinuousOn (sqrt : J → J) {a | Positive a} := by
  have hr (a : J) (ha : Positive a) := sqrt_spec a ha
  exact positive_section_continuous sqrt
    (positive_square_graph_closed sqrt hr unique_positive_square)
    (fun K hK => positive_square_bounded sqrt hr K hK)


end SequentialRules.Split
