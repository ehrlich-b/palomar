module

public import SequentialRules.Split.Classification.SpinNecessity
public import SequentialRules.Split.Helpers.qubit_classification_quotient_exists
public import SequentialRules.Split.Helpers.qubit_classification_quotient_injective
public import SequentialRules.Split.Helpers.qubit_classification_transport


@[expose] public section

noncomputable section
open EuclideanJordan
namespace SequentialRules.ProofSupply

open SequentialRules.Split.Helpers.Core

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

-- sec:spin-nec
theorem spin_boundary_extension (P : SequentialProduct J) {d : ℕ} (M : SpinModel J d)
    (hd : 2 ≤ d) (A : AxisField d)
    (h : ∀ a b, IsEffect a → StrictPositive a → IsEffect b → P.sp a b = spinOn M A a b) :
    Agrees P.sp (spinOn M A) := by
  intro a b ha hb
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let x : ℕ → J := fun n => (1 - ε n) • a + ε n • (1 : J)
  have hεlim : Filter.Tendsto ε Filter.atTop (nhds 0) := by
    dsimp [ε]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hxlim : Filter.Tendsto x Filter.atTop (nhds a) := by
    dsimp [x]
    exact (strict_effect_density a ha).2.comp hεlim
  have hεpos (n : ℕ) : 0 < ε n := by
    dsimp [ε]
    positivity
  have hεle (n : ℕ) : ε n ≤ 1 := by
    dsimp [ε]
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    apply (div_le_iff₀ (show (0 : ℝ) < (n : ℝ) + 1 by positivity)).2
    nlinarith
  have hx (n : ℕ) : IsEffect (x n) ∧ StrictPositive (x n) := by
    exact (strict_effect_density a ha).1 (ε n) (hεpos n) (hεle n)
  have hinput : Filter.Tendsto (fun n => ouNorm (x n - a)) Filter.atTop (nhds 0) :=
    (order_norm_topology x a).mpr hxlim
  have hnorm_nonneg (z : J) : 0 ≤ ouNorm z := by
    unfold ouNorm
    apply Real.sInf_nonneg
    intro r hr
    exact hr.1
  have hP : Filter.Tendsto (fun n => P.sp (x n) b) Filter.atTop (nhds (P.sp a b)) := by
    apply (order_norm_topology (fun n => P.sp (x n) b) (P.sp a b)).mp
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    obtain ⟨η, hη, hηmod⟩ := P.S2 b hb a ha δ hδ
    filter_upwards [Metric.tendsto_nhds.mp hinput η hη] with n hn
    have hclose : ouNorm (x n - a) < η := by
      have hh : dist (ouNorm (x n - a)) 0 < η := hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnorm_nonneg (x n - a))] at hh
      exact hh
    have hout := hηmod (x n) (hx n).1 hclose
    have hout' : dist (ouNorm (P.sp (x n) b - P.sp a b)) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (hnorm_nonneg (P.sp (x n) b - P.sp a b))]
      exact hout
    exact hout'
  have hspinEffect (z : J) (hz : IsEffect z) : spinEffect (M.equiv z) := by
    change Positive z ∧ Below z 1 at hz
    constructor
    · apply (spin_geometry hd (M.equiv z)).1.mpr
      obtain ⟨y, hy⟩ := hz.1
      refine ⟨M.equiv y, ?_⟩
      rw [← M.mul y y, hy]
    · have hcomp : spinUnit d - M.equiv z = M.equiv (1 - z) := by
        calc
          spinUnit d - M.equiv z = M.equiv 1 - M.equiv z := by rw [← M.unit]
          _ = M.equiv (1 - z) := (M.equiv.map_sub 1 z).symm
      rw [hcomp]
      apply (spin_geometry hd (M.equiv (1 - z))).1.mpr
      have hcomp_pos : Positive (1 - z) := hz.2
      obtain ⟨y, hy⟩ := hcomp_pos
      refine ⟨M.equiv y, ?_⟩
      rw [← M.mul y y, hy]
  have hfeq : Filter.Tendsto (fun n => M.equiv (x n)) Filter.atTop
      (nhds (M.equiv a)) := by
    have hc : Continuous (fun z : J => M.equiv z) :=
      M.equiv.toLinearMap.continuous_of_finiteDimensional
    exact hc.continuousAt.tendsto.comp hxlim
  have hfeqWithin : Filter.Tendsto (fun n => M.equiv (x n)) Filter.atTop
      (nhdsWithin (M.equiv a) {z | spinEffect z}) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hfeq
      (Filter.Eventually.of_forall fun n => hspinEffect (x n) (hx n).1)
  have hprod : Filter.Tendsto
      (fun n => spinProduct A (M.equiv (x n)) (M.equiv b)) Filter.atTop
      (nhds (spinProduct A (M.equiv a) (M.equiv b))) := by
    have hcont := spin_s2 A (M.equiv b) (hspinEffect b hb)
    exact (hcont (M.equiv a) (hspinEffect a ha)).tendsto.comp hfeqWithin
  have hspin : Filter.Tendsto (fun n => spinOn M A (x n) b) Filter.atTop
      (nhds (spinOn M A a b)) := by
    have hc : Continuous (fun z : Spin d => M.equiv.symm z) :=
      M.equiv.symm.toLinearMap.continuous_of_finiteDimensional
    change Filter.Tendsto
      ((fun z : Spin d => M.equiv.symm z) ∘
        (fun n : ℕ => spinProduct A (M.equiv (x n)) (M.equiv b))) Filter.atTop
      (nhds (M.equiv.symm (spinProduct A (M.equiv a) (M.equiv b))))
    exact hc.continuousAt.tendsto.comp hprod
  have hseq : ∀ n, P.sp (x n) b = spinOn M A (x n) b := by
    intro n
    exact h (x n) b (hx n).1 (hx n).2 hb
  have hP' : Filter.Tendsto (fun n => spinOn M A (x n) b) Filter.atTop
      (nhds (P.sp a b)) := by
    simpa only [funext hseq] using hP
  exact tendsto_nhds_unique hP' hspin

-- sec:spin-nec
theorem spin_field_identifiable {d : ℕ} (M : SpinModel J d) (hd : 2 ≤ d) (A B : AxisField d)
    (h : ∀ a b, IsEffect a → StrictPositive a → IsEffect b →
      spinOn M A a b = spinOn M B a b) :
    FieldEq A B := by
  have hpos (x : J) (hx : spinPositive (M.equiv x)) : Positive x := by
    obtain ⟨y, hy⟩ := (spin_geometry hd (M.equiv x)).1.mp hx
    refine ⟨M.equiv.symm y, M.equiv.injective ?_⟩
    simpa only [M.mul, LinearEquiv.apply_symm_apply] using hy
  have heff (a : Spin d) (ha : spinEffect a) : IsEffect (M.equiv.symm a) := by
    refine ⟨hpos _ ?_, hpos _ ?_⟩
    · simpa only [LinearEquiv.apply_symm_apply] using ha.1
    · simpa only [map_sub, M.unit, LinearEquiv.apply_symm_apply] using ha.2
  intro v hv
  -- Choose an effect with eigenvalues 1 and exp (-t) along the axis v.
  have hexp (t : ℝ) (ht : 0 ≤ t) :
      NormedSpace.exp (t • A.A v) = NormedSpace.exp (t • B.A v) := by
    rcases ht.eq_or_lt with ht | ht
    · rw [← ht, zero_smul ℝ (A.A v), zero_smul ℝ (B.A v)]
    let e := Real.exp (-t)
    let r : ℝ := (1 - e) / 2
    let a : Spin d := ((1 + e) / 2, r • v)
    have he : 0 < e := Real.exp_pos _
    have he' : e < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
    have hr : 0 < r := by dsimp [r]; linarith
    have hn : ‖a.2‖ = r := by
      change ‖r • v‖ = r
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hv, mul_one]
    have haxis : ‖a.2‖⁻¹ • a.2 = v := by
      rw [hn]
      change r⁻¹ • (r • v) = v
      rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    have hne : a.2 ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne hr.ne')
    have hplus : a.1 + ‖a.2‖ = 1 := by rw [hn]; dsimp [a, r]; ring
    have hminus : a.1 - ‖a.2‖ = e := by rw [hn]; dsimp [a, r]; ring
    have hlt : ‖a.2‖ < a.1 := sub_pos.mp (hminus.symm ▸ he)
    have ha : spinEffect a := by
      refine ⟨hlt.le, ?_⟩
      change ‖(0 : Vec d) - a.2‖ ≤ 1 - a.1
      rw [zero_sub, norm_neg]
      linarith [hplus]
    have has : StrictPositive (M.equiv.symm a) := by
      refine ⟨e, he, hpos _ ?_⟩
      rw [map_sub, map_smul, M.unit, LinearEquiv.apply_symm_apply]
      change ‖a.2 - e • (0 : Vec d)‖ ≤ a.1 - e * 1
      rw [smul_zero, sub_zero, mul_one]
      linarith [hminus]
    have hw : 0 < Real.sqrt (a.1 ^ 2 - ‖a.2‖ ^ 2) := by
      apply Real.sqrt_pos.2
      rwa [sq_sub_sq, hminus, hplus, one_mul]
    have hrot (C : AxisField d) : spinRotation C a = NormedSpace.exp (t • C.A v) := by
      rw [spinRotation, if_neg (not_or.mpr ⟨hne, not_le.mpr hlt⟩), haxis, hplus, hminus]
      simp [e, one_div, Real.log_inv]
    let L : J →ₗ[ℝ] Vec d := (LinearMap.snd ℝ ℝ (Vec d)).comp M.equiv.toLinearMap
    have hlin : (spinRotation A a).toLinearMap.comp L = (spinRotation B a).toLinearMap.comp L := by
      apply LinearMap.ext_on (SequentialRules.span (J := J)).2
      intro b hb
      change spinRotation A a (M.equiv b).2 = spinRotation B a (M.equiv b).2
      have hab : spinProduct A a (M.equiv b) = spinProduct B a (M.equiv b) := by
        simpa only [spinOn, LinearEquiv.apply_symm_apply] using
          congrArg (fun y : J => M.equiv y) (h _ b (heff a ha) has hb)
      have hsnd := congrArg Prod.snd hab
      rw [SpinCompatibility.product_snd _ _ _ hne,
        SpinCompatibility.product_snd B _ _ hne] at hsnd
      have hp := (smul_right_injective (Vec d) hw.ne')
        (add_left_cancel (add_left_cancel hsnd))
      have hfix (C : AxisField d) : spinRotation C a (SpinCompatibility.axis a.2) =
          SpinCompatibility.axis a.2 := SpinCompatibility.rotation_fixes_axis C a hne
      simpa only [SpinCompatibility.perp, map_sub, map_smul, hfix, sub_left_inj] using hp
    rw [← hrot A, ← hrot B]
    apply ContinuousLinearMap.ext
    intro x
    simpa [L] using LinearMap.congr_fun hlin (M.equiv.symm (0, x))
  -- The generator is the right derivative of its exponential path at zero.
  have hderiv (C : AxisField d) : HasDerivWithinAt
      (fun t : ℝ => NormedSpace.exp (t • C.A v)) (C.A v) (Set.Ici 0) 0 := by
    apply HasDerivAt.hasDerivWithinAt
    refine (hasDerivAt_exp_smul_const (C.A v) (0 : ℝ)).congr_deriv ?_
    rw [zero_smul ℝ (C.A v), NormedSpace.exp_zero, one_mul]
  have hu : UniqueDiffWithinAt ℝ (Set.Ici (0 : ℝ)) 0 := uniqueDiffWithinAt_Ici 0
  have hB : HasDerivWithinAt (fun t : ℝ => NormedSpace.exp (t • A.A v))
      (B.A v) (Set.Ici 0) 0 :=
    (hderiv B).congr_of_mem (fun t ht => hexp t ht) (Set.mem_Ici.mpr le_rfl)
  exact ((hderiv A).derivWithin hu).symm.trans (hB.derivWithin hu)

-- thm:spin
theorem spin_classification (P : SequentialProduct J) {d : ℕ} (M : SpinModel J d) (hd : 2 ≤ d) : ∃ A : AxisField d, Agrees P.sp (spinOn M A) ∧ ∀ B : AxisField d, Agrees P.sp (spinOn M B) → FieldEq B A := by
  obtain ⟨A, hA⟩ := spin_generator_continuous P M hd
  have h := spin_boundary_extension P M hd A hA
  refine ⟨A, h, fun B hB => spin_field_identifiable M hd B A ?_⟩
  intro a b ha _ hb
  exact (hB a b ha hb).symm.trans (h a b ha hb)

-- cor:qubit-classification
theorem qubit_classification (P : SequentialProduct J) (M : SpinModel J 3) : ∃! t : C(RP2, ℝ), Agrees P.sp (spinOn M (fieldOfFrameFunction t)) := by
  obtain ⟨A, hA, huniq⟩ := spin_classification P M (by decide)
  obtain ⟨t, ht⟩ := qubit_classification_quotient_exists A
  refine ⟨t, ?_, ?_⟩
  · intro a b ha hb
    exact (hA a b ha hb).trans (qubit_classification_transport M A _ ht a b)
  · intro u hu
    have hfield := huniq (fieldOfFrameFunction u) hu
    exact qubit_classification_quotient_injective t u
      (fun v hv => (ht v hv).symm.trans (hfield v hv).symm)

end SequentialRules.ProofSupply
