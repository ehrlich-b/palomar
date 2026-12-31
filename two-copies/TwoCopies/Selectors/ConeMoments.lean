module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import TwoCopies.Selectors.OrderCone

@[expose] public section

/-! Derive the two-point moment laws from the Laplace transform of the dual cone. -/

noncomputable section
open scoped BigOperators Polynomial Topology
open Filter EuclideanJordan

namespace TwoCopies.Selectors.Reconstruction

/-- Rank-two reduction. Finite-dimensional cone
separation gives a dual with nonempty interior when C is pointed. An
interior ball about x, shrunk to half its radius, yields the uniform bound
φ(y) ≥ r‖φ‖ for dual φ and y in the smaller ball. -/
theorem dual_cone_local_exponential_bound
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} {u : E} (hC : ProperCone C u) :
    (interior (ConeDual C)).Nonempty ∧
    ∀ x ∈ interior C, ∃ r : ℝ, 0 < r ∧
      ∀ y ∈ Metric.ball x r, ∀ φ ∈ ConeDual C, r * ‖φ‖ ≤ φ y := by
  classical
  constructor
  · have hconv : Convex ℝ C := by
      intro x hx y hy a b ha hb _
      exact hC.add_mem _ (hC.smul_mem a ha _ hx) _ (hC.smul_mem b hb _ hy)
    have hsep (x : E) (hx : x ∈ C) (hx0 : x ≠ 0) :
        ∃ φ ∈ ConeDual C, 0 < φ x := by
      have hx' : -x ∉ C := fun hn => hx0 (hC.pointed x hx hn)
      obtain ⟨φ, a, hφx, hφC⟩ := geometric_hahn_banach_point_closed hconv hC.closed hx'
      have ha : a < 0 := by simpa using hφC 0 hC.zero_mem
      refine ⟨φ, ?_, by simpa using hφx.trans ha⟩
      intro z hz
      by_contra! hneg
      have h := hφC ((a / φ z) • z) (hC.smul_mem _ (div_nonneg_of_nonpos ha.le hneg.le) _ hz)
      simp [map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne] at h
    -- On the compact unit slice, the positive half-spaces form a directed cover.
    let K := C ∩ Metric.sphere (0 : E) 1
    have hK : IsCompact (Set.univ : Set K) := isCompact_iff_isCompact_univ.mp
      ((isCompact_sphere (0 : E) 1).inter_left hC.closed)
    let _ : Nonempty (ConeDual C) := ⟨⟨0, by intro z _; simp⟩⟩
    let U (φ : ConeDual C) : Set K := {z | (1 : ℝ) < φ.val z.val}
    have hU (φ : ConeDual C) : IsOpen (U φ) :=
      isOpen_lt continuous_const (φ.val.continuous.comp continuous_subtype_val)
    have hcover : (Set.univ : Set K) ⊆ ⋃ φ, U φ := by
      intro z _
      have hz : z.val ≠ 0 := by
        have hn : ‖z.val‖ = 1 := mem_sphere_zero_iff_norm.mp z.property.2
        intro heq
        simp [heq] at hn
      obtain ⟨φ, hφ, hp⟩ := hsep z.val z.property.1 hz
      let ψ : ConeDual C := ⟨(2 / φ z.val) • φ, by
        intro w hw
        change 0 ≤ (2 / φ z.val) * φ w
        exact mul_nonneg (by positivity) (hφ w hw)⟩
      refine Set.mem_iUnion.mpr ⟨ψ, ?_⟩
      change (1 : ℝ) < (2 / φ z.val) * φ z.val
      rw [div_mul_cancel₀ _ hp.ne']
      norm_num
    have hd : Directed (· ⊆ ·) U := by
      intro φ ψ
      refine ⟨⟨φ.val + ψ.val, fun z hz => add_nonneg (φ.property z hz) (ψ.property z hz)⟩, ?_, ?_⟩
      · intro z hz
        exact lt_of_lt_of_le hz (le_add_of_nonneg_right (ψ.property z.val z.property.1))
      · intro z hz
        exact lt_of_lt_of_le hz (le_add_of_nonneg_left (φ.property z.val z.property.1))
    obtain ⟨φ, hφ⟩ := hK.elim_directed_cover U hU hcover hd
    have hbound (z : E) (hz : z ∈ C) : ‖z‖ ≤ φ.val z := by
      by_cases hz0 : z = 0
      · simp [hz0]
      have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      let w : K := ⟨‖z‖⁻¹ • z, hC.smul_mem _ (inv_nonneg.mpr hn.le) _ hz,
        mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne'])⟩
      have hw : (1 : ℝ) < φ.val (‖z‖⁻¹ • z) := hφ (Set.mem_univ w)
      rw [map_smul, smul_eq_mul, ← div_eq_inv_mul] at hw
      simpa using ((lt_div_iff₀ hn).mp hw).le
    refine ⟨φ.val, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨1, zero_lt_one, ?_⟩)⟩
    intro ψ hψ z hz
    rw [Metric.mem_ball, dist_eq_norm] at hψ
    have hle := (ψ - φ.val).le_of_opNorm_le hψ.le z
    rw [sub_apply, one_mul, Real.norm_eq_abs] at hle
    linarith [hbound z hz, (abs_le.mp hle).1]
  · intro x hx
    obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    let r := R / 2
    have hr : 0 < r := half_pos hR
    refine ⟨r, hr, ?_⟩
    intro y hy φ hφ
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hpos (z : E) (hz : ‖z‖ ≤ 1) : 0 ≤ φ (y + r • z) := by
      apply hφ _ (hball ?_)
      rw [Metric.mem_ball, dist_eq_norm, add_sub_right_comm]
      have hn : ‖r • z‖ ≤ r := by
        rw [norm_smul, Real.norm_of_nonneg hr.le]
        exact mul_le_of_le_one_right hr.le hz
      exact (norm_add_le _ _).trans_lt ((add_lt_add_of_lt_of_le hy hn).trans_le (add_halves R).le)
    rw [← Real.norm_of_nonneg hr.le, ← norm_smul]
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by simpa using hpos 0 (by simp))
    intro z hz
    have h1 := hpos z hz.le
    have h2 := hpos (-z) (by simpa using hz.le)
    simp only [map_add, map_smul, smul_eq_mul, map_neg] at h1 h2
    change ‖r * φ z‖ ≤ φ y
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩

/-- Polynomial growth times radial exponential decay is integrable in finite dimension. -/
theorem cone_laplace_differentiate_1
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (C : Set E) (r : ℝ) (hr : 0 < r) (k : ℕ) :
    MeasureTheory.Integrable (fun φ : E →L[ℝ] ℝ => ‖φ‖ ^ k * Real.exp (-r * ‖φ‖))
      (coneDualMeasure C) := by
  let V := E →L[ℝ] ℝ
  let μ := (Module.finBasis ℝ V).addHaar
  let f (x : V) := ‖x‖ ^ k * Real.exp (-r * ‖x‖)
  change MeasureTheory.Integrable f (μ.restrict (ConeDual C))
  apply MeasureTheory.Integrable.integrableOn
  have hf : Continuous f := by dsimp [f]; fun_prop
  refine ⟨hf.aestronglyMeasurable, (MeasureTheory.hasFiniteIntegral_iff_ofReal ?_).2 ?_⟩
  · exact MeasureTheory.ae_of_all μ (fun x =>
      mul_nonneg (pow_nonneg (norm_nonneg x) _) (Real.exp_pos _).le)
  -- Bound the integral on each unit-width shell by a uniform estimate times the ball measure.
  let S (n : ℕ) : Set V := {x | (n : ℝ) ≤ ‖x‖ ∧ ‖x‖ < (n : ℝ) + 1}
  have hcover : (⋃ n, S n) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    exact Set.mem_iUnion.2 ⟨⌊‖x‖⌋₊, Nat.floor_le (norm_nonneg x), Nat.lt_floor_add_one _⟩
  let d := Module.finrank ℝ V
  let a (n : ℕ) := ((n : ℝ) + 1) ^ (k + d) * Real.exp (-r * n)
  have hs : Summable a := by
    have hq : ‖Real.exp (-r)‖ < 1 := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
      exact neg_lt_zero.mpr hr
    have h := summable_pow_mul_geometric_of_norm_lt_one (k + d) hq
    refine (((summable_nat_add_iff 1).2 h).mul_right (Real.exp r)).congr fun n => ?_
    dsimp [a]
    rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_add, Nat.cast_one]
    rw [show ((n : ℝ) + 1) * (-r) + r = -r * (n : ℝ) by ring]
  have hbound (n : ℕ) : (∫⁻ x in S n, ENNReal.ofReal (f x) ∂μ) ≤
      ENNReal.ofReal (a n) * μ (Metric.ball 0 1) := by
    let b := ((n : ℝ) + 1) ^ k * Real.exp (-r * n)
    have hb : 0 ≤ b := by dsimp [b]; positivity
    calc
      _ ≤ ∫⁻ _ in S n, ENNReal.ofReal b ∂μ := by
        apply MeasureTheory.setLIntegral_mono measurable_const
        intro x hx
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg x) hx.2.le _)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx.1 (neg_nonpos.mpr hr.le)))
          (Real.exp_pos _).le (by positivity)
      _ = ENNReal.ofReal b * μ (S n) := MeasureTheory.setLIntegral_const _ _
      _ ≤ ENNReal.ofReal b * μ (Metric.ball 0 ((n : ℝ) + 1)) := by
        gcongr
        intro x hx
        simpa [Metric.mem_ball, dist_eq_norm] using hx.2
      _ = ENNReal.ofReal (a n) * μ (Metric.ball 0 1) := by
        rw [μ.addHaar_ball_of_pos 0 (by positivity : 0 < (n : ℝ) + 1), ← mul_assoc,
          ← ENNReal.ofReal_mul hb]
        simp only [a, b, d, pow_add, mul_right_comm]
  calc
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ∑' n, ∫⁻ x in S n, ENNReal.ofReal (f x) ∂μ := by
      simpa only [hcover, MeasureTheory.Measure.restrict_univ] using
        MeasureTheory.lintegral_iUnion_le S (fun x => ENNReal.ofReal (f x)) (μ := μ)
    _ ≤ ∑' n, ENNReal.ofReal (a n) * μ (Metric.ball 0 1) := ENNReal.tsum_le_tsum hbound
    _ < ⊤ := by
      rw [ENNReal.tsum_mul_right]
      exact ENNReal.mul_lt_top hs.tsum_ofReal_lt_top MeasureTheory.measure_ball_lt_top

/-- A local integrable bound through order four permits differentiating the Laplace integral
to order four. -/
theorem cone_laplace_differentiate_2
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} {x : E} (r : ℝ) (hr : 0 < r)
    (hbound : ∀ y ∈ Metric.ball x r, ∀ φ ∈ ConeDual C, r * ‖φ‖ ≤ φ y)
    (hint : ∀ k : ℕ, MeasureTheory.Integrable
      (fun φ : E →L[ℝ] ℝ => ‖φ‖ ^ k * Real.exp (-r * ‖φ‖)) (coneDualMeasure C)) :
    ContDiffOn ℝ 4 (coneLaplace C) (Metric.ball x r) := by
  let D := E →L[ℝ] ℝ
  let s := Metric.closedBall x r
  let μ := coneDualMeasure C
  let K : E → D → ℝ := fun y φ => Real.exp (-φ y)
  let B : D → ℝ := fun φ => Real.exp (-r * ‖φ‖)
  let m : ℕ → D → ℝ := fun k φ => ‖φ‖ ^ k * B φ
  have hm (k : ℕ) : MeasureTheory.Integrable (m k) μ := hint k
  have hcs : Convex ℝ s := convex_closedBall x r
  have hsUnique : UniqueDiffOn ℝ s := by
    apply uniqueDiffOn_convex hcs
    exact ⟨x, mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (Metric.ball_mem_nhds x hr) Metric.ball_subset_closedBall)⟩
  have hmem : ∀ᵐ φ ∂μ, φ ∈ ConeDual C := by
    refine MeasureTheory.ae_restrict_mem (IsClosed.measurableSet ?_)
    change IsClosed {φ : D | ∀ v ∈ C, 0 ≤ φ v}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_le continuous_const (ContinuousLinearMap.apply ℝ ℝ v).continuous
  have hpos (y : E) (φ : D) : 0 ≤ K y φ := (Real.exp_pos _).le
  -- The kernel bound extends to the closed ball by continuity.
  have hK (y : E) (hy : y ∈ s) (φ : D) (hφ : φ ∈ ConeDual C) : K y φ ≤ B φ := by
    have hclosed : IsClosed {w : E | K w φ ≤ B φ} :=
      isClosed_le (Real.continuous_exp.comp φ.continuous.neg) continuous_const
    have hsub : Metric.ball x r ⊆ {w : E | K w φ ≤ B φ} := fun w hw =>
      Real.exp_le_exp.mpr (by simpa only [neg_mul] using neg_le_neg (hbound w hw φ hφ))
    have hy' : y ∈ closure (Metric.ball x r) := by
      rwa [closure_ball x hr.ne']
    exact closure_minimal hsub hclosed hy'
  have hcont (y : E) : Continuous (K y) :=
    Real.continuous_exp.comp (ContinuousLinearMap.apply ℝ ℝ y).continuous.neg
  have hKd (φ : D) (y : E) : HasFDerivAt (K · φ) (K y φ • (-φ)) y := by
    simpa only [K, Function.comp_def, neg_apply] using
      (Real.hasDerivAt_exp ((-φ) y)).comp_hasFDerivAt y (-φ).hasFDerivAt
  have hLip (φ : D) (hφ : φ ∈ ConeDual C) {y z : E} (hy : y ∈ s) (hz : z ∈ s) :
      ‖K z φ - K y φ‖ ≤ (B φ * ‖φ‖) * ‖z - y‖ := by
    refine hcs.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun w _ => (hKd φ w).hasFDerivWithinAt) (fun w hw => ?_) hy hz
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (hpos w φ)]
    exact mul_le_mul_of_nonneg_right (hK w hw φ hφ) (norm_nonneg _)
  have hRem (φ : D) (hφ : φ ∈ ConeDual C) {y z : E} (hy : y ∈ s) (hz : z ∈ s) :
      ‖K z φ - K y φ - (K y φ • (-φ)) (z - y)‖ ≤ m 2 φ * ‖z - y‖ ^ 2 := by
    let L : E →L[ℝ] ℝ := K y φ • (-φ)
    have h := (convex_segment (𝕜 := ℝ) y z).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun w => K w φ - L w) (f' := fun w => K w φ • (-φ) - L)
      (C := B φ * ‖φ‖ * ‖z - y‖ * ‖φ‖)
      (fun w _ => ((hKd φ w).sub L.hasFDerivAt).hasFDerivWithinAt)
      (fun w hw => by
        change ‖K w φ • (-φ) - K y φ • (-φ)‖ ≤ _
        rw [← sub_smul (K w φ) (K y φ) (-φ), norm_smul, norm_neg]
        exact mul_le_mul_of_nonneg_right
          ((hLip φ hφ hy (hcs.segment_subset hy hz hw)).trans
            (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hw)
              (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)))) (norm_nonneg _))
      (left_mem_segment ℝ y z) (right_mem_segment ℝ y z)
    calc
      _ = ‖(K z φ - L z) - (K y φ - L y)‖ := by
        change ‖K z φ - K y φ - L (z - y)‖ = _
        rw [map_sub]
        congr 1
        abel
      _ ≤ _ := h.trans_eq (by dsimp [m]; ring)
  -- Differentiation adds one factor of the covector to the weight.
  let I {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (W : D → F) (y : E) : F := ∫ φ, K y φ • W φ ∂μ
  let next {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (W : D → F) (φ : D) : E →L[ℝ] F := (-φ).smulRight (W φ)
  have hnext {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {W : D → F}
      (hW : Continuous W) : Continuous (next W) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E F).continuous₂.comp (continuous_id.neg.prodMk hW)
  have hnextNorm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {W : D → F}
      (hWn : ∀ φ, ‖W φ‖ ≤ ‖φ‖ ^ k) (φ : D) : ‖next W φ‖ ≤ ‖φ‖ ^ (k + 1) := by
    change ‖(-φ).smulRight (W φ)‖ ≤ _
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_neg, pow_succ']
    exact mul_le_mul_of_nonneg_left (hWn φ) (norm_nonneg _)
  have hInt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) {W : D → F}
      (hW : Continuous W) (hWn : ∀ φ, ‖W φ‖ ≤ ‖φ‖ ^ k) (y : E) (hy : y ∈ s) :
      MeasureTheory.Integrable (fun φ => K y φ • W φ) μ := by
    refine (hm k).mono' ((hcont y).smul hW).aestronglyMeasurable ?_
    filter_upwards [hmem] with φ hφ
    rw [norm_smul, Real.norm_of_nonneg (hpos y φ)]
    calc
      _ ≤ B φ * ‖φ‖ ^ k := mul_le_mul (hK y hy φ hφ) (hWn φ) (norm_nonneg _)
        (Real.exp_pos _).le
      _ = m k φ := mul_comm _ _
  have hdiff {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (k : ℕ) {W : D → F} (hW : Continuous W) (hWn : ∀ φ, ‖W φ‖ ≤ ‖φ‖ ^ k)
      (y : E) (hy : y ∈ s) : HasFDerivWithinAt (I W) (I (next W) y) s y := by
    have hIy := hInt k hW hWn y hy
    have hIL := hInt (k + 1) (hnext hW) (hnextNorm hWn) y hy
    apply hasFDerivWithinAt_iff_isLittleO.mpr
    refine Asymptotics.IsBigO.trans_isLittleO ?_
      ((Asymptotics.isLittleO_pow_sub_sub y (m := 2) (by decide)).mono nhdsWithin_le_nhds)
    refine Asymptotics.isBigO_iff.mpr ⟨∫ φ, m (k + 2) φ ∂μ, ?_⟩
    filter_upwards [eventually_mem_nhdsWithin (a := y) (s := s)] with z hz
    have hIz := hInt k hW hWn z hz
    let L : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F (z - y)
    have hL : MeasureTheory.Integrable (fun φ => L (K y φ • next W φ)) μ :=
      L.integrable_comp hIL
    rw [Real.norm_of_nonneg (sq_nonneg ‖z - y‖)]
    change ‖(∫ φ, K z φ • W φ ∂μ) - (∫ φ, K y φ • W φ ∂μ) -
      L (∫ φ, K y φ • next W φ ∂μ)‖ ≤ _
    rw [← L.integral_comp_comm hIL, ← MeasureTheory.integral_sub hIz hIy,
      ← MeasureTheory.integral_sub (hIz.sub' hIy) hL]
    calc
      _ ≤ ∫ φ, ‖z - y‖ ^ 2 * m (k + 2) φ ∂μ := by
        apply MeasureTheory.norm_integral_le_of_norm_le ((hm (k + 2)).const_mul _)
        filter_upwards [hmem] with φ hφ
        change ‖K z φ • W φ - K y φ • W φ - K y φ • ((-φ) (z - y) • W φ)‖ ≤ _
        calc
          _ = ‖(K z φ - K y φ - (K y φ • (-φ)) (z - y)) • W φ‖ := by
            simp only [sub_smul, smul_smul, smul_apply, smul_eq_mul]
          _ ≤ (m 2 φ * ‖z - y‖ ^ 2) * ‖φ‖ ^ k := by
            rw [norm_smul]
            exact mul_le_mul (hRem φ hφ hy hz) (hWn φ) (norm_nonneg _) (by dsimp [m]; positivity)
          _ = ‖z - y‖ ^ 2 * m (k + 2) φ := by dsimp [m]; rw [pow_add]; ring
      _ = _ := by
        change (∫ φ, ‖z - y‖ ^ 2 • m (k + 2) φ ∂μ) = _
        rw [MeasureTheory.integral_smul, smul_eq_mul, mul_comm]
  have smooth : ∀ (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
      [CompleteSpace F] (k : ℕ) (W : D → F), Continuous W →
      (∀ φ, ‖W φ‖ ≤ ‖φ‖ ^ k) → ContDiffOn ℝ n (I W) s := by
    intro n
    induction n with
    | zero =>
        intro F _ _ _ k W hW hWn
        exact contDiffOn_zero.mpr fun y hy => (hdiff k hW hWn y hy).continuousWithinAt
    | succ n ih =>
        intro F _ _ _ k W hW hWn
        rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hsUnique]
        exact ⟨by simp, I (next W),
          ih (E →L[ℝ] F) (k + 1) (next W) (hnext hW) (hnextNorm hWn), hdiff k hW hWn⟩
  unfold coneLaplace
  simpa [I, K, μ] using
    (smooth 4 ℝ 0 (fun _ => 1) continuous_const (by simp)).mono Metric.ball_subset_closedBall

/-- Pull the first Fréchet derivative through the integral and apply it to a direction. -/
theorem cone_laplace_differentiate_3
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} {x : E} (r : ℝ) (hr : 0 < r)
    (hbound : ∀ y ∈ Metric.ball x r, ∀ φ ∈ ConeDual C, r * ‖φ‖ ≤ φ y)
    (hint : ∀ k : ℕ, MeasureTheory.Integrable
      (fun φ : E →L[ℝ] ℝ => ‖φ‖ ^ k * Real.exp (-r * ‖φ‖)) (coneDualMeasure C)) (v : E) :
    fderiv ℝ (coneLaplace C) x v = -coneLaplaceMoment C x v 1 := by
  let μ := coneDualMeasure C
  let F (y : E) (φ : E →L[ℝ] ℝ) := Real.exp (-φ y)
  let D (y : E) (φ : E →L[ℝ] ℝ) : E →L[ℝ] ℝ := F y φ • (-φ)
  let W (k : ℕ) (φ : E →L[ℝ] ℝ) := ‖φ‖ ^ k * Real.exp (-r * ‖φ‖)
  have hclosed : IsClosed (ConeDual C) := by
    rw [show ConeDual C = ⋂ z ∈ C, {φ : E →L[ℝ] ℝ | 0 ≤ φ z} by
      ext φ
      simp [ConeDual]]
    exact isClosed_biInter fun z _ =>
      isClosed_le continuous_const (ContinuousLinearMap.apply ℝ ℝ z).continuous
  have hμ : ∀ᵐ φ ∂μ, φ ∈ ConeDual C := MeasureTheory.ae_restrict_mem hclosed.measurableSet
  have hx : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  have hFcont (y : E) : Continuous (F y) :=
    Real.continuous_exp.comp (ContinuousLinearMap.apply ℝ ℝ y).continuous.neg
  have hFbound (y : E) (hy : y ∈ Metric.ball x r) (φ : E →L[ℝ] ℝ) (hφ : φ ∈ ConeDual C) :
      F y φ ≤ Real.exp (-r * ‖φ‖) := by
    apply Real.exp_le_exp.mpr
    simpa only [neg_mul] using neg_le_neg (hbound y hy φ hφ)
  have hFint (y : E) (hy : y ∈ Metric.ball x r) : MeasureTheory.Integrable (F y) μ := by
    refine (hint 0).mono' (hFcont y).aestronglyMeasurable (hμ.mono fun φ hφ => ?_)
    simpa only [F, Real.norm_of_nonneg (Real.exp_nonneg _), pow_zero, one_mul]
      using hFbound y hy φ hφ
  have hD (y : E) (φ : E →L[ℝ] ℝ) : HasFDerivAt (fun z => F z φ) (D y φ) y :=
    (φ.hasFDerivAt (x := y)).neg.exp
  have hDnorm (y : E) (hy : y ∈ Metric.ball x r) (φ : E →L[ℝ] ℝ) (hφ : φ ∈ ConeDual C) :
      ‖D y φ‖ ≤ W 1 φ := by
    calc
      ‖D y φ‖ = F y φ * ‖φ‖ := by
        simpa only [D, norm_neg] using norm_smul_of_nonneg (Real.exp_nonneg (-φ y)) (-φ)
      _ ≤ W 1 φ := by
        simpa only [W, pow_one, mul_comm] using
          mul_le_mul_of_nonneg_right (hFbound y hy φ hφ) (norm_nonneg φ)
  have hDint : MeasureTheory.Integrable (D x) μ := by
    have hc : Continuous (D x) := (hFcont x).smul continuous_id.neg
    exact (hint 1).mono' hc.aestronglyMeasurable (hμ.mono fun φ hφ => hDnorm x hx φ hφ)
  -- Bound the integrand's first-order remainder on the segment from `x` to `y`.
  have hrem (y : E) (hy : y ∈ Metric.ball x r) (φ : E →L[ℝ] ℝ) (hφ : φ ∈ ConeDual C) :
      ‖F y φ - F x φ - D x φ (y - x)‖ ≤ W 2 φ * ‖y - x‖ ^ 2 := by
    have hseg := (convex_ball x r).segment_subset hx hy
    have hL (z : E) (hz : z ∈ segment ℝ x y) : ‖D z φ - D x φ‖ ≤ W 2 φ * ‖y - x‖ := by
      have hLip : ‖F z φ - F x φ‖ ≤ W 1 φ * ‖z - x‖ :=
        (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun t _ => (hD t φ).hasFDerivWithinAt) (fun t ht => hDnorm t ht φ hφ) hx (hseg hz)
      change ‖F z φ • (-φ) - F x φ • (-φ)‖ ≤ _
      rw [← sub_smul (F z φ) (F x φ) (-φ), norm_smul, norm_neg]
      calc
        _ ≤ (W 1 φ * ‖y - x‖) * ‖φ‖ := by
          refine mul_le_mul_of_nonneg_right (hLip.trans ?_) (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) (by dsimp [W]; positivity)
        _ = _ := by simp only [W, pow_one, pow_two]; ring
    have hm := (convex_segment (𝕜 := ℝ) x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun z => F z φ - D x φ z) (f' := fun z => D z φ - D x φ)
      (fun z _ => ((hD z φ).sub (D x φ).hasFDerivAt).hasFDerivWithinAt)
      hL (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
    have heq : (F y φ - D x φ y) - (F x φ - D x φ x) = F y φ - F x φ - D x φ (y - x) := by
      rw [map_sub]
      abel
    simpa only [heq, pow_two, mul_assoc] using hm
  let L := ∫ φ, D x φ ∂μ
  -- The integrated quadratic bound implies the little-o estimate for `L`.
  have hLap : HasFDerivAt (coneLaplace C) L x := by
    apply hasFDerivAt_iff_isLittleO.mpr
    refine Asymptotics.IsBigO.trans_isLittleO ?_
      (Asymptotics.isLittleO_pow_sub_sub x (m := 2) (by decide))
    refine Asymptotics.isBigO_iff.mpr ⟨∫ φ, W 2 φ ∂μ, ?_⟩
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg ‖y - x‖)]
    change ‖(∫ φ, F y φ ∂μ) - (∫ φ, F x φ ∂μ) - (∫ φ, D x φ ∂μ) (y - x)‖ ≤ _
    rw [ContinuousLinearMap.integral_apply hDint,
      ← MeasureTheory.integral_sub (hFint y hy) (hFint x hx),
      ← MeasureTheory.integral_sub ((hFint y hy).sub' (hFint x hx))
        (hDint.apply_continuousLinearMap (y - x))]
    calc
      _ ≤ ∫ φ, W 2 φ * ‖y - x‖ ^ 2 ∂μ :=
        MeasureTheory.norm_integral_le_of_norm_le ((hint 2).mul_const _)
          (hμ.mono fun φ hφ => hrem y hy φ hφ)
      _ = _ := MeasureTheory.integral_mul_const _ _
  rw [hLap.fderiv]
  change (∫ φ, D x φ ∂μ) v = -coneLaplaceMoment C x v 1
  rw [ContinuousLinearMap.integral_apply hDint, coneLaplaceMoment, ← MeasureTheory.integral_neg]
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall fun φ => by
    change F x φ * (-φ v) = -((φ v) ^ 1 * F x φ)
    rw [pow_one, mul_neg, mul_comm (F x φ) (φ v)]

/-- Differentiate the first-derivative kernel once more and evaluate on two copies of the
direction. -/
theorem cone_laplace_differentiate_4
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} {x : E} (r : ℝ) (hr : 0 < r)
    (hbound : ∀ y ∈ Metric.ball x r, ∀ φ ∈ ConeDual C, r * ‖φ‖ ≤ φ y)
    (hint : ∀ k : ℕ, MeasureTheory.Integrable
      (fun φ : E →L[ℝ] ℝ => ‖φ‖ ^ k * Real.exp (-r * ‖φ‖)) (coneDualMeasure C)) (v : E) :
    iteratedFDeriv ℝ 2 (coneLaplace C) x (fun _ => v) = coneLaplaceMoment C x v 2 := by
  let D := E →L[ℝ] ℝ
  let μ : MeasureTheory.Measure D := coneDualMeasure C
  let e (y : E) (φ : D) := Real.exp (-φ y)
  let de (y : E) (φ : D) : D := e y φ • (-φ)
  let B (φ : D) := Real.exp (-r * ‖φ‖)
  have hmeas : MeasurableSet (ConeDual C) := by
    have hset : ConeDual C = ⋂ y ∈ C, {φ : D | 0 ≤ φ y} := by
      ext φ
      simp only [Set.mem_iInter]
      rfl
    rw [hset]
    refine (isClosed_biInter fun y _ => ?_).measurableSet
    exact isClosed_le continuous_const (ContinuousLinearMap.apply ℝ ℝ y).continuous
  have hae : ∀ᵐ φ ∂μ, φ ∈ ConeDual C := MeasureTheory.ae_restrict_mem hmeas
  have hecont (y : E) : Continuous (e y) :=
    Real.continuous_exp.comp (ContinuousLinearMap.apply ℝ ℝ y).continuous.neg
  have he (y : E) (φ : D) : HasFDerivAt (fun z => e z φ) (de y φ) y :=
    (φ.hasFDerivAt.neg).exp
  have heb {y : E} (hy : y ∈ Metric.ball x r) {φ : D} (hφ : φ ∈ ConeDual C) :
      ‖e y φ‖ ≤ B φ := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by simpa only [neg_mul] using neg_le_neg (hbound y hy φ hφ))
  -- Two applications of the mean value inequality give an integrable quadratic remainder.
  have hrem {y z : E} (hy : y ∈ Metric.ball x r) (hz : z ∈ Metric.ball x r)
      {φ : D} (hφ : φ ∈ ConeDual C) :
      ‖e z φ - e y φ - de y φ (z - y)‖ ≤ ‖φ‖ ^ 2 * B φ * ‖z - y‖ ^ 2 := by
    have hLip {w : E} (hw : w ∈ Metric.ball x r) :
        ‖e w φ - e y φ‖ ≤ (B φ * ‖φ‖) * ‖w - y‖ := by
      refine (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun u _ => (he u φ).hasFDerivWithinAt) (fun u hu => ?_) hy hw
      simpa only [de, norm_smul, norm_neg] using
        mul_le_mul_of_nonneg_right (heb hu hφ) (norm_nonneg φ)
    have hs := (convex_ball x r).segment_subset hy hz
    refine le_trans ((convex_segment y z).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (C := ‖φ‖ ^ 2 * B φ * ‖z - y‖) (fun u _ => (he u φ).hasFDerivWithinAt) ?_
      (left_mem_segment ℝ y z) (right_mem_segment ℝ y z)) ?_
    · intro w hw
      change ‖e w φ • (-φ) - e y φ • (-φ)‖ ≤ ‖φ‖ ^ 2 * B φ * ‖z - y‖
      rw [← sub_smul (e w φ) (e y φ) (-φ : D), norm_smul, norm_neg]
      calc
        ‖e w φ - e y φ‖ * ‖φ‖ ≤ B φ * ‖φ‖ * ‖w - y‖ * ‖φ‖ :=
          mul_le_mul_of_nonneg_right (hLip (hs hw)) (norm_nonneg _)
        _ = ‖φ‖ ^ 2 * B φ * ‖w - y‖ := by ring
        _ ≤ ‖φ‖ ^ 2 * B φ * ‖z - y‖ :=
          mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hw) (by positivity)
    · rw [pow_two ‖z - y‖, mul_assoc]
  -- Differentiate an integral with a fixed continuous, polynomially bounded weight.
  have h_int {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (W : D → F)
      (k : ℕ) (hW : Continuous W) (hWb : ∀ φ, ‖W φ‖ ≤ ‖φ‖ ^ k)
      {y : E} (hy : y ∈ Metric.ball x r) :
      MeasureTheory.Integrable (fun φ => e y φ • W φ) μ := by
    refine (hint k).mono' ((hecont y).smul hW).aestronglyMeasurable ?_
    filter_upwards [hae] with φ hφ
    rw [norm_smul, mul_comm (‖φ‖ ^ k)]
    exact mul_le_mul (heb hy hφ) (hWb φ) (norm_nonneg _) (Real.exp_pos _).le
  let A {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (W : D → F) (y : E) (φ : D) : E →L[ℝ] F := e y φ • (-φ).smulRight (W φ)
  have hdiff {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (W : D → F)
      (k : ℕ) (hW : Continuous W) (hWb : ∀ φ, ‖W φ‖ ≤ ‖φ‖ ^ k)
      {y : E} (hy : y ∈ Metric.ball x r) :
      MeasureTheory.Integrable (A W y) μ ∧
        HasFDerivAt (fun z => ∫ φ, e z φ • W φ ∂μ) (∫ φ, A W y φ ∂μ) y := by
    have hA : MeasureTheory.Integrable (A W y) μ := by
      refine h_int (fun φ => (-φ).smulRight (W φ)) (k + 1) ?_ ?_ hy
      · exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E F).continuous.comp
          continuous_id.neg).clm_apply hW
      · intro φ
        rw [ContinuousLinearMap.norm_smulRight_apply, norm_neg, pow_succ, mul_comm _ ‖φ‖]
        exact mul_le_mul_of_nonneg_left (hWb φ) (norm_nonneg _)
    refine ⟨hA, hasFDerivAt_iff_isLittleO.mpr ?_⟩
    apply Asymptotics.IsBigO.trans_isLittleO _
      (Asymptotics.isLittleO_pow_sub_sub y (m := 2) (by decide))
    refine Asymptotics.isBigO_iff.mpr ⟨∫ φ : D, ‖φ‖ ^ (k + 2) * B φ ∂μ, ?_⟩
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
    have hz_int := h_int W k hW hWb hz
    have hy_int := h_int W k hW hWb hy
    have h_eval : MeasureTheory.Integrable (fun φ => (A W y φ) (z - y)) μ :=
      (ContinuousLinearMap.apply ℝ F (z - y)).integrable_comp hA
    have hzy_int : MeasureTheory.Integrable (fun φ => e z φ • W φ - e y φ • W φ) μ :=
      hz_int.sub hy_int
    simp only [norm_pow, norm_norm]
    rw [ContinuousLinearMap.integral_apply hA, ← MeasureTheory.integral_sub hz_int hy_int,
      ← MeasureTheory.integral_sub hzy_int h_eval, ← MeasureTheory.integral_mul_const]
    refine MeasureTheory.norm_integral_le_of_norm_le ((hint (k + 2)).mul_const _) ?_
    filter_upwards [hae] with φ hφ
    change ‖e z φ • W φ - e y φ • W φ - (A W y φ) (z - y)‖ ≤
      (‖φ‖ ^ (k + 2) * B φ) * ‖z - y‖ ^ 2
    have hEq : (A W y φ) (z - y) = de y φ (z - y) • W φ := by
      change e y φ • ((-φ) (z - y) • W φ) = (e y φ • (-φ)) (z - y) • W φ
      rw [smul_smul]
      rfl
    rw [hEq, ← sub_smul, ← sub_smul, norm_smul]
    calc
      _ ≤ (‖φ‖ ^ 2 * B φ * ‖z - y‖ ^ 2) * ‖φ‖ ^ k :=
        mul_le_mul (hrem hy hz hφ) (hWb φ) (norm_nonneg _) (by positivity)
      _ = _ := by rw [pow_add]; ring
  -- Apply the weighted derivative formula first with weight 1 and then with weight −φ.
  have hnear : fderiv ℝ (coneLaplace C) =ᶠ[𝓝 x]
      (fun y => ∫ φ : D, de y φ ∂μ) := by
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    have h := (hdiff (fun _ => (1 : ℝ)) 0 continuous_const (by intro φ; simp) hy).2
    have hEq : A (fun _ => (1 : ℝ)) y = de y := by
      funext φ
      ext w
      change e y φ * ((-φ) w * 1) = e y φ * (-φ) w
      rw [mul_one]
    rw [hEq] at h
    change fderiv ℝ (fun z => ∫ φ : D, e z φ ∂μ) y = _
    simpa only [smul_eq_mul, mul_one] using h.fderiv
  have hsecond := hdiff (fun φ : D => -φ) 1 continuous_id.neg
    (by intro φ; simp) (Metric.mem_ball_self hr : x ∈ Metric.ball x r)
  have hv_int : MeasureTheory.Integrable (fun φ => (A (fun φ : D => -φ) x φ) v) μ :=
    (ContinuousLinearMap.apply ℝ D v).integrable_comp hsecond.1
  rw [iteratedFDeriv_two_apply, (hsecond.2.congr_of_eventuallyEq hnear).fderiv,
    ContinuousLinearMap.integral_apply hsecond.1 v, ContinuousLinearMap.integral_apply hv_int v,
    coneLaplaceMoment]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun φ => ?_)
  change e x φ * ((-φ) v * (-φ) v) = (φ v) ^ 2 * Real.exp (-φ x)
  simp only [e, neg_apply]
  ring

/-- Rank-two reduction. Differentiate under the
integral through order four using ‖φ‖ᵏ exp(−r‖φ‖) as the local majorant.
The differentiated kernels are tensor powers of −φ. In particular the
first two derivatives along v are the signed first and second moments. -/
theorem cone_laplace_differentiate
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E}
    (hbound : ∀ x ∈ interior C, ∃ r : ℝ, 0 < r ∧
      ∀ y ∈ Metric.ball x r, ∀ φ ∈ ConeDual C, r * ‖φ‖ ≤ φ y) :
    ContDiffOn ℝ 4 (coneLaplace C) (interior C) ∧
    ∀ x ∈ interior C, ∀ v : E,
      fderiv ℝ (coneLaplace C) x v = -coneLaplaceMoment C x v 1 ∧
      iteratedFDeriv ℝ 2 (coneLaplace C) x (fun _ => v) = coneLaplaceMoment C x v 2 := by
  have majorant (r : ℝ) (hr : 0 < r) (k : ℕ) :=
    cone_laplace_differentiate_1 C r hr k
  constructor
  · intro x hx
    obtain ⟨r, hr, hb⟩ := hbound x hx
    have hlocal := cone_laplace_differentiate_2 r hr hb (majorant r hr)
    exact ((hlocal x (Metric.mem_ball_self hr)).contDiffAt
      (Metric.ball_mem_nhds x hr)).contDiffWithinAt
  · intro x hx v
    obtain ⟨r, hr, hb⟩ := hbound x hx
    exact ⟨cone_laplace_differentiate_3 r hr hb (majorant r hr) v,
      cone_laplace_differentiate_4 r hr hb (majorant r hr) v⟩

/-- Rank-two reduction. The density is positive
on the full-dimensional dual cone. The log Hessian is the variance of
φ(v) under the normalized density. A nonzero v gives a strict variance
because that linear functional cannot be constant on an open ball. -/
theorem cone_laplace_log_variance
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} {u : E} (hu : u ∈ interior C) (hdual : (interior (ConeDual C)).Nonempty)
    (hbound : ∀ x ∈ interior C, ∃ r : ℝ, 0 < r ∧
      ∀ y ∈ Metric.ball x r, ∀ φ ∈ ConeDual C, r * ‖φ‖ ≤ φ y)
    (hsmooth : ContDiffOn ℝ 4 (coneLaplace C) (interior C))
    (hderiv : ∀ x ∈ interior C, ∀ v : E,
      fderiv ℝ (coneLaplace C) x v = -coneLaplaceMoment C x v 1 ∧
      iteratedFDeriv ℝ 2 (coneLaplace C) x (fun _ => v) = coneLaplaceMoment C x v 2) :
    (∀ x ∈ interior C, 0 < coneLaplace C x) ∧
    ContDiffOn ℝ 4 (fun x => Real.log (coneLaplace C x)) (interior C) ∧
    ∀ v : E, v ≠ 0 →
      0 < iteratedFDeriv ℝ 2 (fun x => Real.log (coneLaplace C x)) u (fun _ => v) := by
  classical
  let D := E →L[ℝ] ℝ
  let ν : MeasureTheory.Measure D := (Module.finBasis ℝ D).addHaar
  let μ := coneDualMeasure C
  have hev (x : E) : Continuous (fun φ : D => φ x) :=
    (ContinuousLinearMap.apply ℝ ℝ x).continuous
  have hclosed : IsClosed (ConeDual C) := by
    have heq : ConeDual C = ⋂ (x : E) (_ : x ∈ C), {φ : D | 0 ≤ φ x} := by
      ext φ
      simp only [Set.mem_iInter]
      rfl
    rw [heq]
    exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_le continuous_const (hev x)
  have hopen {S : Set D} (ho : IsOpen S) (hs : S.Nonempty) (hsub : S ⊆ ConeDual C) :
      0 < μ S := by
    change 0 < (ν.restrict (ConeDual C)) S
    rw [MeasureTheory.Measure.restrict_apply ho.measurableSet, Set.inter_eq_left.mpr hsub]
    exact ho.measure_pos ν hs
  -- Exponential decay controls every moment: the Haar measures of balls grow polynomially.
  have hdecay (r : ℝ) (hr : 0 < r) (k : ℕ) :
      MeasureTheory.Integrable (fun φ : D => ‖φ‖ ^ k * Real.exp (-r * ‖φ‖)) ν := by
    let d := Module.finrank ℝ D
    let M := ν.real (Metric.ball (0 : D) 1)
    have hR (R : ℝ) (hR : 0 ≤ R) : ν.real (Metric.closedBall (0 : D) R) = R ^ d * M := by
      rw [MeasureTheory.measureReal_def, MeasureTheory.Measure.addHaar_closedBall ν 0 hR,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR _)]
      rfl
    let S (n : ℕ) : Set D := Metric.closedBall 0 ((n : ℝ) + 1) \ Metric.ball 0 (n : ℝ)
    have hSc (n : ℕ) : IsCompact (S n) :=
      (isCompact_closedBall _ _).diff Metric.isOpen_ball
    have hS : (⋃ n, S n) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro φ
      refine Set.mem_iUnion.mpr ⟨Nat.floor ‖φ‖, ?_, ?_⟩
      · simpa [Metric.mem_closedBall, dist_zero_right] using (Nat.lt_floor_add_one ‖φ‖).le
      · simpa [Metric.mem_ball, dist_zero_right] using Nat.floor_le (norm_nonneg φ)
    let f (φ : D) := ‖φ‖ ^ k * Real.exp (-r * ‖φ‖)
    have hf : Continuous f :=
      (continuous_norm.pow k).mul (Real.continuous_exp.comp (continuous_const.mul continuous_norm))
    have hsumm : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (k + d) * Real.exp (-r * n) * M) := by
      refine (((summable_nat_add_iff 1).2
        (Real.summable_pow_mul_exp_neg_nat_mul (k + d) hr)).mul_right (Real.exp r * M)).congr ?_
      intro n
      rw [Nat.cast_add, Nat.cast_one]
      have he : Real.exp (-r * ((n : ℝ) + 1)) * Real.exp r = Real.exp (-r * n) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        _ = ((n : ℝ) + 1) ^ (k + d) * (Real.exp (-r * ((n : ℝ) + 1)) * Real.exp r) * M := by
          simp only [mul_assoc]
        _ = _ := by rw [he]
    have hSi : MeasureTheory.IntegrableOn f (⋃ n, S n) ν := by
      refine MeasureTheory.integrableOn_iUnion_of_summable_integral_norm
        (fun n => hf.continuousOn.integrableOn_compact (hSc n)) ?_
      refine hsumm.of_nonneg_of_le
        (fun n => MeasureTheory.integral_nonneg fun _ => norm_nonneg _) ?_
      intro n
      let A := ((n : ℝ) + 1) ^ k * Real.exp (-r * n)
      calc
        _ ≤ A * ν.real (S n) := by
          rw [← Real.norm_of_nonneg (MeasureTheory.integral_nonneg (μ := ν.restrict (S n))
            (fun φ : D => norm_nonneg (f φ)))]
          refine MeasureTheory.norm_setIntegral_le_of_norm_le_const (hSc n).measure_lt_top ?_
          intro φ hφ
          have hl : (n : ℝ) ≤ ‖φ‖ := by simpa [Metric.mem_ball, dist_zero_right] using hφ.2
          have hh : ‖φ‖ ≤ (n : ℝ) + 1 := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hφ.1
          rw [norm_norm, Real.norm_of_nonneg (show 0 ≤ f φ by dsimp [f]; positivity)]
          dsimp [f, A]
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hh _)
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hl (neg_nonpos.mpr hr.le)))
            (Real.exp_pos _).le (pow_nonneg (by positivity) _)
        _ ≤ A * ν.real (Metric.closedBall (0 : D) ((n : ℝ) + 1)) := by
          exact mul_le_mul_of_nonneg_left (MeasureTheory.measureReal_mono Set.sdiff_subset
            (isCompact_closedBall _ _).measure_ne_top) (by dsimp [A]; positivity)
        _ = _ := by
          rw [hR _ (by positivity), pow_add]
          dsimp [A]
          ring
    simpa only [hS, MeasureTheory.integrableOn_univ] using hSi
  have hmom (x : E) (hx : x ∈ interior C) (v : E) (k : ℕ) :
      MeasureTheory.Integrable (fun φ : D => (φ v) ^ k * Real.exp (-φ x)) μ := by
    obtain ⟨r, hr, hb⟩ := hbound x hx
    have hμν : μ ≤ ν := MeasureTheory.Measure.restrict_le_self
    have hi := ((hdecay r hr k).mono_measure hμν).const_mul (‖v‖ ^ k)
    refine hi.mono'
      (((hev v).pow k).mul (Real.continuous_exp.comp (hev x).neg)).aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem (μ := ν) hclosed.measurableSet] with φ hφ
    rw [norm_mul, norm_pow, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      _ ≤ (‖φ‖ * ‖v‖) ^ k * Real.exp (-r * ‖φ‖) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (φ.le_opNorm v) k)
          (Real.exp_le_exp.mpr (by
            simpa only [neg_mul] using neg_le_neg (hb x (Metric.mem_ball_self hr) φ hφ)))
          (Real.exp_pos _).le (by positivity)
      _ = _ := by simp only [mul_pow, mul_assoc, mul_left_comm]
  have hmass (x : E) (hx : x ∈ interior C) :
      MeasureTheory.Integrable (fun φ : D => Real.exp (-φ x)) μ := by
    simpa only [pow_zero, one_mul] using hmom x hx 0 0
  have hpos (x : E) (hx : x ∈ interior C) : 0 < coneLaplace C x := by
    have : NeZero μ := ⟨fun h => (hopen isOpen_interior hdual interior_subset).ne' (by simp [h])⟩
    exact MeasureTheory.integral_exp_pos (hmass x hx)
  refine ⟨hpos, hsmooth.log (fun x hx => (hpos x hx).ne'), ?_⟩
  intro v hv
  -- Differentiate the logarithmic derivative on a neighborhood of u.
  let F := coneLaplace C
  let Z := F u
  let a := coneLaplaceMoment C u v 1
  let b := coneLaplaceMoment C u v 2
  have hZ : 0 < Z := hpos u hu
  have hF (x : E) (hx : x ∈ interior C) : DifferentiableAt ℝ F x :=
    (hsmooth.contDiffAt (isOpen_interior.mem_nhds hx)).differentiableAt (by norm_num)
  have hFd : DifferentiableAt ℝ (fderiv ℝ F) u :=
    ((hsmooth.contDiffAt (isOpen_interior.mem_nhds hu)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  have hloc : fderiv ℝ (fun x => Real.log (F x)) =ᶠ[𝓝 u]
      (fun x => (F x)⁻¹ • fderiv ℝ F x) := by
    filter_upwards [isOpen_interior.mem_nhds hu] with x hx
    exact fderiv.log (hF x hx) (hpos x hx).ne'
  have hsecond : iteratedFDeriv ℝ 2 (fun x => Real.log (F x)) u (fun _ => v) =
      b / Z - (a / Z) ^ 2 := by
    have hi : HasFDerivAt (fun x => (F x)⁻¹) (-(Z ^ 2)⁻¹ • fderiv ℝ F u) u :=
      (hasDerivAt_inv hZ.ne').comp_hasFDerivAt u (hF u hu).hasFDerivAt
    have hA : fderiv ℝ F u v = -a := (hderiv u hu v).1
    have hB : fderiv ℝ (fderiv ℝ F) u v v = b := by
      simpa only [iteratedFDeriv_two_apply] using (hderiv u hu v).2
    rw [iteratedFDeriv_two_apply, hloc.fderiv_eq, (hi.fun_smul hFd.hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, hA, hB]
    change Z⁻¹ * b + (-(Z ^ 2)⁻¹ * -a) * -a = b / Z - (a / Z) ^ 2
    rw [← inv_pow]
    ring
  -- Center the first moment to express the Hessian as an integral of a square.
  let m := a / Z
  let W (φ : D) := Real.exp (-φ u)
  let G (φ : D) := (φ v - m) ^ 2 * W φ
  have h0 : MeasureTheory.Integrable W μ := hmass u hu
  have h1 : MeasureTheory.Integrable (fun φ : D => φ v * W φ) μ := by
    simpa only [pow_one] using hmom u hu v 1
  have h2 : MeasureTheory.Integrable (fun φ : D => (φ v) ^ 2 * W φ) μ := hmom u hu v 2
  have hsplit : G = fun φ : D => (φ v) ^ 2 * W φ - (2 * m) * (φ v * W φ) + m ^ 2 * W φ := by
    funext φ
    dsimp only [G]
    ring
  have hsub := h2.sub' (h1.const_mul (2 * m))
  have hconst := h0.const_mul (m ^ 2)
  have hGi : MeasureTheory.Integrable G μ := by
    rw [hsplit]
    exact hsub.fun_add hconst
  have ha : MeasureTheory.integral μ (fun φ : D => φ v * W φ) = a := by
    simp only [a, coneLaplaceMoment, pow_one, μ, W]
    rfl
  have hcenter : MeasureTheory.integral μ G = b - (2 * m) * a + m ^ 2 * Z := by
    rw [hsplit, MeasureTheory.integral_add hsub hconst,
      MeasureTheory.integral_sub h2 (h1.const_mul (2 * m)),
      MeasureTheory.integral_const_mul (2 * m), MeasureTheory.integral_const_mul (m ^ 2), ha]
    rfl
  have hGpos : 0 < MeasureTheory.integral μ G := by
    have hnn : 0 ≤ G := fun φ => mul_nonneg (sq_nonneg (φ v - m)) (Real.exp_pos (-φ u)).le
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg hnn hGi]
    -- A small displacement in a dual direction that detects v makes the square nonzero.
    obtain ⟨φ, hφ, hφv⟩ : ∃ φ : D, φ ∈ interior (ConeDual C) ∧ φ v ≠ m := by
      obtain ⟨φ, hφ⟩ := hdual
      by_cases h : φ v = m
      · obtain ⟨ψ, hψ, hψv⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv)
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior φ hφ
        refine ⟨φ + (ε / 2) • ψ, hball ?_, ?_⟩
        · simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hψ, mul_one,
            Real.norm_of_nonneg (half_pos hε).le] using half_lt_self_iff.mpr hε
        · rw [add_apply, smul_apply, smul_eq_mul, h, hψv]
          exact ne_of_gt (lt_add_of_pos_right _ (mul_pos (half_pos hε) (norm_pos_iff.mpr hv)))
      · exact ⟨φ, hφ, h⟩
    have hGc : Continuous G :=
      (((hev v).sub continuous_const).pow 2).mul (Real.continuous_exp.comp (hev u).neg)
    have hφG : φ ∈ Function.support G :=
      mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hφv)) (Real.exp_pos _).ne'
    exact (hopen (isOpen_interior.inter hGc.isOpen_support) ⟨φ, hφ, hφG⟩
      (Set.inter_subset_left.trans interior_subset)).trans_le
        (MeasureTheory.measure_mono Set.inter_subset_right)
  calc
    0 < MeasureTheory.integral μ G / Z := div_pos hGpos hZ
    _ = iteratedFDeriv ℝ 2 (fun x => Real.log (F x)) u (fun _ => v) := by
      rw [hsecond, hcenter]
      dsimp only [m]
      field_simp [hZ.ne']
      ring

/-- Analytic form of the rank-two reduction in
Van de Wetering Proposition 25. Combine the bound, differentiation and
strict variance on the interior. -/
theorem cone_laplace_derivatives
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} {u : E} (hC : ProperCone C u) :
    (∀ x ∈ interior C, 0 < coneLaplace C x) ∧
    ContDiffOn ℝ 4 (fun x => Real.log (coneLaplace C x)) (interior C) ∧
    ∀ v : E, v ≠ 0 →
      0 < iteratedFDeriv ℝ 2 (fun x => Real.log (coneLaplace C x)) u (fun _ => v) := by
  obtain ⟨hdual, hbound⟩ := dual_cone_local_exponential_bound hC
  obtain ⟨hsmooth, hderiv⟩ := cone_laplace_differentiate hbound
  exact cone_laplace_log_variance hC.unit_interior hdual hbound hsmooth hderiv

/-- Rank-two reduction. Change dual variables by
the adjoint of a cone automorphism, obtaining the absolute determinant.
The determinant of the continuous multiplicative one-parameter restriction
is an exponential. The scalar restriction fixes the sum of the exponents. -/
theorem cone_laplace_on_frame
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} (p q : E) (F : FrameRescalings C p q) :
    ∃ k : ℝ, ∀ a b : ℝ, 0 < a → 0 < b →
      coneLaplace C (a • p + b • q) =
        (a ^ (-k) * b ^ (k - (Module.finrank ℝ E : ℝ))) * coneLaplace C (p + q) := by
  have change_of_variables (g : E ≃ₗ[ℝ] E) (hg : ConeOn C g) (x : E) :
      coneLaplace C (g x) = |LinearMap.det g.toLinearMap|⁻¹ * coneLaplace C x := by
    let e : Module.Dual ℝ E ≃ₗ[ℝ] (E →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
    let T := (e.symm.trans g.dualMap).trans e
    let Tm := T.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
    have hpre : Tm ⁻¹' ConeDual C = ConeDual C := by
      ext φ
      change (∀ y ∈ C, 0 ≤ φ (g y)) ↔ ∀ y ∈ C, 0 ≤ φ y
      constructor
      · intro h y hy
        obtain ⟨z, rfl⟩ := g.surjective y
        exact h z ((hg z).mp hy)
      · intro h y hy
        exact h (g y) ((hg y).mpr hy)
    have hTdet : LinearMap.det T.toLinearMap = LinearMap.det g.toLinearMap := by
      rw [← LinearEquiv.coe_det T]
      simp only [T, LinearEquiv.det_conj, LinearEquiv.coe_det]
      exact LinearMap.det_dualMap g.toLinearMap
    let μ : MeasureTheory.Measure (E →L[ℝ] ℝ) := (Module.finBasis ℝ (E →L[ℝ] ℝ)).addHaar
    have hμ : MeasureTheory.Measure.map Tm μ =
        ENNReal.ofReal |(LinearMap.det g.toLinearMap)⁻¹| • μ := by
      change MeasureTheory.Measure.map T.toLinearMap μ = _
      rw [MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar μ T.isUnit_det'.ne_zero,
        hTdet]
    have hmap : MeasureTheory.Measure.map Tm (coneDualMeasure C) =
        ENNReal.ofReal |(LinearMap.det g.toLinearMap)⁻¹| • coneDualMeasure C := by
      have h := Tm.restrict_map μ (ConeDual C)
      rw [hpre, hμ, MeasureTheory.Measure.restrict_smul] at h
      exact h.symm
    calc
      coneLaplace C (g x) = MeasureTheory.integral
          (MeasureTheory.Measure.map Tm (coneDualMeasure C)) (fun φ => Real.exp (-φ x)) :=
        (MeasureTheory.integral_map_equiv Tm (fun φ => Real.exp (-φ x))).symm
      _ = _ := by
        rw [hmap, MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
          abs_inv, smul_eq_mul, coneLaplace]
  let D (a b : ℝ) : ℝ := |LinearMap.det (F.act a b).toLinearMap|
  have D_pos (a b : ℝ) : 0 < D a b := abs_pos.mpr (F.act a b).isUnit_det'.ne_zero
  have D_mul (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
      D (a * c) (b * d) = D a b * D c d := by
    have hcomp : (F.act (a * c) (b * d)).toLinearMap =
        (F.act a b).toLinearMap.comp (F.act c d).toLinearMap :=
      LinearMap.ext fun x => (F.comp a b c d ha hb hc hd x).symm
    simp only [D, hcomp, LinearMap.det_comp, abs_mul]
  have D_diag (a : ℝ) (ha : 0 < a) : D a a = a ^ Module.finrank ℝ E := by
    have hscalar : (F.act a a).toLinearMap = a • (LinearMap.id : E →ₗ[ℝ] E) :=
      LinearMap.ext (F.scalar a ha)
    simp only [D, hscalar, LinearMap.det_smul, LinearMap.det_id, mul_one,
      abs_of_nonneg (pow_nonneg ha.le _)]
  let l : ℝ →+ ℝ :=
    { toFun := fun t => Real.log (D (Real.exp t) 1)
      map_zero' := by simp only [Real.exp_zero, D_diag 1 zero_lt_one, one_pow, Real.log_one]
      map_add' := by
        intro s t
        have h := D_mul (Real.exp s) 1 (Real.exp t) 1 (Real.exp_pos s) zero_lt_one
          (Real.exp_pos t) zero_lt_one
        rw [mul_one] at h
        rw [Real.exp_add, h, Real.log_mul (D_pos _ _).ne' (D_pos _ _).ne'] }
  have hl : Continuous l := F.cont_det.abs.log (fun t => (D_pos (Real.exp t) 1).ne')
  let k := l 1
  have D_left (a : ℝ) (ha : 0 < a) : D a 1 = a ^ k := by
    have hlog := map_real_smul l hl (Real.log a) (1 : ℝ)
    change Real.log (D (Real.exp (Real.log a * 1)) 1) = Real.log a * k at hlog
    rw [mul_one, Real.exp_log ha] at hlog
    rw [Real.rpow_def_of_pos ha, ← hlog, Real.exp_log (D_pos a 1)]
  refine ⟨k, fun a b ha hb => ?_⟩
  have D_right : D 1 b = b ^ ((Module.finrank ℝ E : ℝ) - k) := by
    have h := D_mul b 1 1 b hb zero_lt_one zero_lt_one hb
    simp only [mul_one, one_mul] at h
    rw [Real.rpow_sub hb, Real.rpow_natCast, ← D_diag b hb, ← D_left b hb,
      eq_div_iff (D_pos b 1).ne', mul_comm, ← h]
  have hD : D a b = a ^ k * b ^ ((Module.finrank ℝ E : ℝ) - k) := by
    simpa only [mul_one, one_mul, D_left a ha, D_right] using
      D_mul a 1 1 b ha zero_lt_one zero_lt_one hb
  have hframe : (F.act a b) (p + q) = a • p + b • q := by
    rw [map_add, F.on_left a b ha hb, F.on_right a b ha hb]
  rw [← hframe, change_of_variables _ (F.preserves a b ha hb)]
  change (D a b)⁻¹ * coneLaplace C (p + q) = _
  rw [hD, mul_inv, ← Real.rpow_neg ha.le, ← Real.rpow_neg hb.le, neg_sub]

/-- Rank-two reduction. Differentiate the log
of the restriction along u + t x. Normalize by the dimension and
factorials to get weighted power sums. Scale the Hessian by the dimension;
its positive definiteness supplies the quadratic form on the centered space. -/
theorem two_point_moments
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} {u : E} (hC : ProperCone C u) (hS : RankTwoSpectra C u)
    (hval : ∀ x ∈ interior C, 0 < coneLaplace C x)
    (hsmooth : ContDiffOn ℝ 4 (fun x => Real.log (coneLaplace C x)) (interior C))
    (hvar : ∀ v : E, v ≠ 0 →
      0 < iteratedFDeriv ℝ 2 (fun x => Real.log (coneLaplace C x)) u (fun _ => v))
    (hframe : ∀ p q (_ : FrameRescalings C p q), ∃ k : ℝ, ∀ a b : ℝ, 0 < a → 0 < b →
      coneLaplace C (a • p + b • q) =
        (a ^ (-k) * b ^ (k - (Module.finrank ℝ E : ℝ))) * coneLaplace C (p + q)) :
    Nonempty (TwoPointMoments C u) := by
  let f : E → ℝ := fun x => Real.log (coneLaplace C x)
  let d : ℝ := Module.finrank ℝ E
  obtain ⟨p₀, q₀, _, _, hs₀, _, hp₀, _, _, _, _, ⟨F₀⟩⟩ := hS.decompose (0 : E)
  have hd : 0 < d := by
    have h : 0 < Module.finrank ℝ E := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨p₀, hp₀⟩
    change 0 < (Module.finrank ℝ E : ℝ)
    exact_mod_cast h
  have hu : u ∈ interior C := hC.unit_interior
  -- Restrict the Fréchet derivatives to the line through the unit.
  have hline (x : E) (n : ℕ) (hn : n ≤ 4) :
      iteratedDeriv n (fun t : ℝ => f (u + t • x)) 0 =
        iteratedFDeriv ℝ n f u (fun _ => x) := by
    let L := (ContinuousLinearMap.id ℝ ℝ).smulRight x
    let s : Set E := (fun z : E => u + z) ⁻¹' interior C
    have hs : IsOpen s := isOpen_interior.preimage (continuous_const.add continuous_id)
    have hLs : IsOpen (L ⁻¹' s) := hs.preimage L.continuous
    have h0 : L 0 ∈ s := by simpa [s] using hu
    have hg : ContDiffOn ℝ 4 (fun z : E => f (u + z)) s :=
      hsmooth.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hz => hz)
    have hh := L.iteratedFDerivWithin_comp_right hg hs.uniqueDiffOn hLs.uniqueDiffOn h0
      (i := n) (by exact_mod_cast hn)
    rw [iteratedFDerivWithin_of_isOpen n hLs h0, iteratedFDerivWithin_of_isOpen n hs h0,
      iteratedFDeriv_comp_add_left] at hh
    rw [iteratedDeriv_eq_iteratedFDeriv]
    change iteratedFDeriv ℝ n ((fun z : E => f (u + z)) ∘ L) 0 _ = _
    rw [hh]
    simp [L, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousLinearMap.smulRight_apply]
  -- Compute the derivatives of the logarithmic restriction on a rescaled frame.
  let g (a b k t : ℝ) := f u - (k * Real.log (1 + a * t) + (d - k) * Real.log (1 + b * t))
  let r (a t : ℝ) := a / (1 + a * t)
  have hpos (a : ℝ) : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < 1 + a * t :=
    (isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id)))
      |>.mem_nhds (show 0 < 1 + a * 0 by simp)
  have haff (a t : ℝ) : HasDerivAt (fun s : ℝ => 1 + a * s) a t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul a).const_add 1
  have hlog (a t : ℝ) (ht : 0 < 1 + a * t) :
      HasDerivAt (fun s : ℝ => Real.log (1 + a * s)) (r a t) t := by
    simpa only [Function.comp_def, r, div_eq_mul_inv, mul_comm] using
      (Real.hasDerivAt_log ht.ne').comp t (haff a t)
  have hr (a t : ℝ) (ht : 0 < 1 + a * t) : HasDerivAt (r a) (-((r a t) ^ 2)) t := by
    simpa only [r, div_pow, pow_two, zero_mul, zero_sub, neg_div, div_mul_div_comm] using
      (hasDerivAt_const t a).fun_div (haff a t) ht.ne'
  have hg (a b k : ℝ) (n : ℕ) :
      iteratedDeriv (n + 1) (g a b k) =ᶠ[𝓝 (0 : ℝ)] fun t =>
        (-1 : ℝ) ^ (n + 1) * (n.factorial : ℝ) *
          (k * r a t ^ (n + 1) + (d - k) * r b t ^ (n + 1)) := by
    induction n with
    | zero =>
      rw [iteratedDeriv_one]
      filter_upwards [hpos a, hpos b] with t ha hb
      have hh := (((hlog a t ha).const_mul k).add ((hlog b t hb).const_mul (d - k))).const_sub (f u)
      simpa [g] using hh.deriv
    | succ n ih =>
      rw [iteratedDeriv_succ]
      refine ih.deriv.trans ?_
      filter_upwards [hpos a, hpos b] with t ha hb
      have hh := ((((hr a t ha).fun_pow (n + 1)).const_mul k).add
        (((hr b t hb).fun_pow (n + 1)).const_mul (d - k))).const_mul
          ((-1 : ℝ) ^ (n + 1) * (n.factorial : ℝ))
      have heq := hh.deriv
      simp only [Pi.add_apply] at heq
      rw [heq]
      simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
      ring
  have hframeDeriv (x p q : E) (a b : ℝ) (F : FrameRescalings C p q)
      (hsum : p + q = u) (hx : x = a • p + b • q) :
      ∃ k : ℝ, ∀ n : ℕ, n + 1 ≤ 4 →
        iteratedFDeriv ℝ (n + 1) f u (fun _ => x) =
          (-1 : ℝ) ^ (n + 1) * (n.factorial : ℝ) * (k * a ^ (n + 1) + (d - k) * b ^ (n + 1)) := by
    obtain ⟨k, hk⟩ := hframe p q F
    have hlocal : (fun t : ℝ => f (u + t • x)) =ᶠ[𝓝 (0 : ℝ)] g a b k := by
      filter_upwards [hpos a, hpos b] with t ha hb
      have hline_eq : u + t • x = (1 + a * t) • p + (1 + b * t) • q := by
        simp only [← hsum, hx, smul_add, smul_smul, add_smul, one_smul, mul_comm a t, mul_comm b t]
        abel
      have hp : 0 < (1 + a * t) ^ (-k) := Real.rpow_pos_of_pos ha _
      have hq : 0 < (1 + b * t) ^ (k - d) := Real.rpow_pos_of_pos hb _
      change Real.log (coneLaplace C (u + t • x)) = g a b k t
      rw [hline_eq, hk _ _ ha hb, hsum,
        Real.log_mul (mul_ne_zero hp.ne' hq.ne') (hval u hu).ne',
        Real.log_mul hp.ne' hq.ne', Real.log_rpow ha, Real.log_rpow hb]
      change -k * Real.log (1 + a * t) + (k - d) * Real.log (1 + b * t) + f u = g a b k t
      dsimp only [g]
      ring
    refine ⟨k, fun n hn => ?_⟩
    rw [← hline x (n + 1) hn, hlocal.iteratedDeriv_eq]
    simpa [r] using (hg a b k n).eq_of_nhds
  -- Restrict the forms to the centered space, taking the symmetric part of the Hessian.
  let μ : E →ₗ[ℝ] ℝ := (-d⁻¹) • (fderiv ℝ f u).toLinearMap
  let K := LinearMap.ker μ
  let B : LinearMap.BilinForm ℝ E :=
    (ContinuousLinearMap.coeLM ℝ).comp (fderiv ℝ (fderiv ℝ f) u).toLinearMap
  let H : LinearMap.BilinForm ℝ K := B.compl₁₂ K.subtype K.subtype
  let S : LinearMap.BilinForm ℝ K := ((1 / 2 : ℝ) * d⁻¹) • (H + H.flip)
  let M (n : ℕ) : MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => K) ℝ :=
    (iteratedFDeriv ℝ n f u).toMultilinearMap.compLinearMap (fun _ => K.subtype)
  have hμ_unit : μ u = 1 := by
    obtain ⟨k, hk⟩ := hframeDeriv u p₀ q₀ 1 1 F₀ hs₀ (by simpa using hs₀.symm)
    have h := hk 0 (by decide)
    change iteratedFDeriv ℝ 1 f u (fun _ => u) = _ at h
    norm_num [iteratedFDeriv_one_apply] at h
    change -d⁻¹ * fderiv ℝ f u u = 1
    rw [h, neg_mul_neg, inv_mul_cancel₀ hd.ne']
  have hdiag (x : K) : S x x = d⁻¹ * iteratedFDeriv ℝ 2 f u (fun _ => (x : E)) := by
    rw [iteratedFDeriv_two_apply]
    change (1 / 2 : ℝ) * d⁻¹ * (H x x + H x x) = d⁻¹ * H x x
    ring
  have hweight (k A D : ℝ) : (k / d) * A + (1 - k / d) * D =
      d⁻¹ * (k * A + (d - k) * D) := by
    rw [show 1 - k / d = (d - k) / d by rw [sub_div, div_self hd.ne']]
    simp only [div_eq_mul_inv]
    ring
  refine ⟨{ mean := μ
            mean_unit := hμ_unit
            second := S
            second_symm := ?_
            second_pos := ?_
            third := ((-(1 / 2) : ℝ) * d⁻¹) • M 3
            fourth := ((1 / 6 : ℝ) * d⁻¹) • M 4
            moment_law := ?_ }⟩
  · intro x y
    change (1 / 2 : ℝ) * d⁻¹ * (H x y + H y x) = (1 / 2 : ℝ) * d⁻¹ * (H y x + H x y)
    rw [add_comm (H x y)]
  · intro x hx
    rw [hdiag]
    exact mul_pos (inv_pos.mpr hd) (hvar x (fun hz => hx (Subtype.ext hz)))
  · intro x
    obtain ⟨p, q, a, b, hsum, _, _, _, _, hx, hcone, ⟨F⟩⟩ := hS.decompose (x : E)
    obtain ⟨k, hk⟩ := hframeDeriv (x : E) p q a b F hsum hx
    have hcenter : μ (x : E) = 0 := LinearMap.mem_ker.mp x.property
    have h1 := hk 0 (by decide)
    have h2 := hk 1 (by decide)
    have h3 := hk 2 (by decide)
    have h4 := hk 3 (by decide)
    change iteratedFDeriv ℝ 1 f u (fun _ => (x : E)) = _ at h1
    norm_num [iteratedFDeriv_one_apply, Nat.factorial] at h1 h2 h3 h4
    refine ⟨a, b, k / d, hcone, ?_, ?_, ?_, ?_⟩
    · change -d⁻¹ * fderiv ℝ f u (x : E) = 0 at hcenter
      rw [h1] at hcenter
      rw [hweight]
      linear_combination hcenter
    · rw [hdiag, h2, hweight]
    · change (-(1 / 2) : ℝ) * d⁻¹ * iteratedFDeriv ℝ 3 f u (fun _ => (x : E)) = _
      rw [h3, hweight]
      ring
    · change (1 / 6 : ℝ) * d⁻¹ * iteratedFDeriv ℝ 4 f u (fun _ => (x : E)) = _
      rw [h4, hweight]
      ring

end TwoCopies.Selectors.Reconstruction
