module

public import SequentialRules.PhysicsDefinitions


@[expose] public section

noncomputable section
open scoped BigOperators
open EuclideanJordan
namespace SequentialRules.Split.Helpers.Core

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

local notation "normalization" => (fun (x : J) => max 1 (ouNorm x))
local notation "coneLeft" =>
  (fun (P : SequentialProduct J) (x : J) =>
    normalization x • leftMap P ((normalization x)⁻¹ • x))
local notation "coneTheta" =>
  (fun (P : SequentialProduct J) (x y : J) => Q (inverseSqrt x) (coneLeft P x y))
set_option quotPrecheck false in
local notation "frameElement" =>
  (fun {d : ℕ} (M : SpinModel J d) (v : Vec d) (lp lm : ℝ) =>
    M.equiv.symm (lp • spinAtom v + lm • spinAtom (-v)))
set_option quotPrecheck false in
local notation "IsGenerator" =>
  (fun {d : ℕ} (P : SequentialProduct J) (M : SpinModel J d)
      (v : Vec d) (B : Vec d →L[ℝ] Vec d) =>
    (∀ x y, inner ℝ x (B y) = -inner ℝ (B x) y) ∧ B v = 0 ∧
      ∀ lp lm : ℝ, 0 < lp → 0 < lm → ∀ y : J,
        M.equiv (coneTheta P (frameElement M v lp lm) y) =
          ((M.equiv y).1, NormedSpace.exp (Real.log (lp / lm) • B) (M.equiv y).2))

theorem spin_generator_sample_sample (P : SequentialProduct J) {d : ℕ} (M : SpinModel J d) (hd : 2 ≤ d) (A : sphere d → (Vec d →L[ℝ] Vec d))
    (hA : ∀ v, IsGenerator P M v.val (A v)) (he : ∀ x : J, StrictPositive x → IsEffect x → ∀ y, coneTheta P x y = theta P x y) (s : ℝ) (hs : 0 < s) (hs' : s < 1) (z : Vec d) :
    Continuous (fun v : sphere d => NormedSpace.exp (s • A v) z) := by
  let p : Vec d → J := fun v => M.equiv.symm (spinAtom v)
  have p_add (v : Vec d) : p v + p (-v) = 1 := by
    apply M.equiv.injective
    rw [map_add, M.unit]
    simp only [p, LinearEquiv.apply_symm_apply]
    apply Prod.ext
    · norm_num [spinAtom, spinUnit]
    · simp [spinAtom, spinUnit]
  have p_sq {v : Vec d} (hv : ‖v‖ = 1) : p v * p v = p v := by
    apply M.equiv.injective
    rw [M.mul]
    simp only [p, LinearEquiv.apply_symm_apply]
    apply Prod.ext
    · norm_num [spinMul, spinAtom, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_eq_abs, hv]
    · simp only [spinMul, spinAtom, smul_smul, ← add_smul]
      norm_num
  have pair_mul {v : Vec d} (hv : ‖v‖ = 1) (a b c e : ℝ) :
      (a • p v + b • p (-v)) * (c • p v + e • p (-v)) =
        (a * c) • p v + (b * e) • p (-v) := by
    have h₁ : p v * p (-v) = 0 := by
      have h := congrArg (fun x : J => p v * x) (p_add v)
      rw [mul_add, p_sq hv, EuclideanJordanAlgebra.mul_comm (p v) 1,
        EuclideanJordanAlgebra.one_mul] at h
      exact add_left_cancel (h.trans (add_zero _).symm)
    have h₂ : p (-v) * p v = 0 := (EuclideanJordanAlgebra.mul_comm _ _).trans h₁
    have hn : ‖-v‖ = 1 := by simpa using hv
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, h₁, h₂,
      p_sq hv, p_sq hn, smul_zero, smul_smul, add_zero, zero_add, mul_comm c a, mul_comm e b]
  have pair_pos {v : Vec d} (hv : ‖v‖ = 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
      Positive (a • p v + b • p (-v)) := by
    refine ⟨Real.sqrt a • p v + Real.sqrt b • p (-v), ?_⟩
    rw [pair_mul hv, ← sq, ← sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  have unit_coord (r : ℝ) : M.equiv (r • (1 : J)) = (r, 0) := by
    simp [M.unit, spinUnit, Prod.smul_mk, smul_eq_mul]
  have pair_coord (r t : ℝ) (v : Vec d) :
      M.equiv (r • p v + t • p (-v)) = ((r + t) / 2, ((r - t) / 2) • v) := by
    simp only [map_add, map_smul, p, LinearEquiv.apply_symm_apply, spinAtom]
    apply Prod.ext
    · change r * (1 / 2) + t * (1 / 2) = (r + t) / 2
      ring
    · change r • ((1 / 2 : ℝ) • v) + t • ((1 / 2 : ℝ) • -v) = ((r - t) / 2) • v
      module
  have pos_iff (x : J) : Positive x ↔ ‖(M.equiv x).2‖ ≤ (M.equiv x).1 := by
    constructor
    · rintro ⟨y, rfl⟩
      rw [M.mul]
      rcases M.equiv y with ⟨r, w⟩
      change ‖r • w + r • w‖ ≤ r * r + inner ℝ w w
      rw [← add_smul, ← two_mul, norm_smul, Real.norm_eq_abs, abs_mul, abs_two,
        real_inner_self_eq_norm_sq]
      nlinarith [sq_nonneg (|r| - ‖w‖), sq_abs r]
    · let r := (M.equiv x).1
      let w := (M.equiv x).2
      change ‖w‖ ≤ r → Positive x
      intro h
      obtain ⟨v, hv, hwv⟩ : ∃ v : Vec d, ‖v‖ = 1 ∧ ‖w‖ • v = w := by
        by_cases hw : w = 0
        · let i : Fin d := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hd⟩
          let e := EuclideanSpace.basisFun (Fin d) ℝ
          exact ⟨e i, e.norm_eq_one i, by simp [hw]⟩
        · have hn := norm_ne_zero_iff.mpr hw
          exact ⟨‖w‖⁻¹ • w, by simp [norm_smul, hn], by simp [smul_smul, hn]⟩
      have hx : x = (r + ‖w‖) • p v + (r - ‖w‖) • p (-v) := by
        apply M.equiv.injective
        rw [pair_coord]
        apply Prod.ext
        · change r = (r + ‖w‖ + (r - ‖w‖)) / 2
          ring
        · change w = ((r + ‖w‖ - (r - ‖w‖)) / 2) • v
          rw [show (r + ‖w‖ - (r - ‖w‖)) / 2 = ‖w‖ by ring, hwv]
      rw [hx]
      exact pair_pos hv (by linarith [norm_nonneg w]) (sub_nonneg.mpr h)
  have norm_coord (x : J) : ouNorm x = |(M.equiv x).1| + ‖(M.equiv x).2‖ := by
    have hset : {r : ℝ | 0 ≤ r ∧ Below (-r • (1 : J)) x ∧ Below x (r • (1 : J))} =
        Set.Ici (|(M.equiv x).1| + ‖(M.equiv x).2‖) := by
      ext r
      change (0 ≤ r ∧ Positive (x - -r • (1 : J)) ∧ Positive (r • (1 : J) - x)) ↔
        |(M.equiv x).1| + ‖(M.equiv x).2‖ ≤ r
      simp only [pos_iff, map_sub, unit_coord, Prod.snd_sub, Prod.fst_sub, sub_zero,
        zero_sub, norm_neg, sub_neg_eq_add]
      rw [← le_sub_iff_add_le, abs_le]
      constructor
      · rintro ⟨_, h₁, h₂⟩
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨by linarith [norm_nonneg (M.equiv x).2], by linarith, by linarith⟩
    rw [ouNorm, hset, csInf_Ici]
  -- Choose two eigenvalues strictly between zero and one with log ratio s.
  let lp := Real.exp (s - 1)
  let lm := Real.exp (-1)
  have hlp : 0 < lp := Real.exp_pos _
  have hlm : 0 < lm := Real.exp_pos _
  have hlt : lm < lp := Real.exp_lt_exp.mpr (by linarith)
  have hp₁ : lp < 1 := Real.exp_lt_one_iff.mpr (sub_neg.mpr hs')
  have hm₁ : lm < 1 := hlt.trans hp₁
  let a : sphere d → J := fun v => lp • p v.val + lm • p (-v.val)
  have a_eff (v : sphere d) : IsEffect (a v) := by
    refine ⟨pair_pos v.property hlp.le hlm.le, ?_⟩
    change Positive (1 - a v)
    rw [show (1 : J) - a v = (1 - lp) • p v.val + (1 - lm) • p (-v.val) by
      rw [← p_add v.val]
      dsimp only [a]
      module]
    exact pair_pos v.property (sub_nonneg.mpr hp₁.le) (sub_nonneg.mpr hm₁.le)
  have a_strict (v : sphere d) : StrictPositive (a v) := by
    refine ⟨lm, hlm, ?_⟩
    change Positive (a v - lm • (1 : J))
    rw [show a v - lm • (1 : J) = (lp - lm) • p v.val + (0 : ℝ) • p (-v.val) by
      rw [← p_add v.val]
      dsimp only [a]
      module]
    exact pair_pos v.property (sub_nonneg.mpr hlt.le) le_rfl
  let E := M.equiv.toContinuousLinearEquiv
  have p_cont : Continuous p := E.symm.continuous.comp (by
    change Continuous (fun v : Vec d => ((1 / 2 : ℝ), (1 / 2 : ℝ) • v))
    exact continuous_const.prodMk ((continuous_const (y := (1 / 2 : ℝ))).smul continuous_id))
  have a_cont : Continuous a :=
    ((p_cont.comp continuous_subtype_val).const_smul _).add
      ((p_cont.comp continuous_subtype_val.neg).const_smul _)
  -- Scale z to the vector part of an effect, so S2 applies to this sample.
  let c : ℝ := 2 * ‖z‖ + 1
  have hc : 0 < c := by dsimp only [c]; positivity
  let b := M.equiv.symm ((1 / 2 : ℝ), c⁻¹ • z)
  have b_coord : M.equiv b = ((1 / 2 : ℝ), c⁻¹ • z) := M.equiv.apply_symm_apply _
  have hcz : ‖c⁻¹ • z‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), inv_mul_eq_div,
      div_le_iff₀ hc]
    dsimp only [c]
    linarith
  have b_eff : IsEffect b := by
    simp only [IsEffect, Below, pos_iff, b_coord, map_sub, M.unit, spinUnit,
      Prod.snd_sub, Prod.fst_sub, zero_sub, norm_neg]
    exact ⟨hcz, by linarith⟩
  have norm_le (x : J) : ‖M.equiv x‖ ≤ ouNorm x := by
    rw [Prod.norm_def, Real.norm_eq_abs, norm_coord]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (abs_nonneg _))
  have sp_cont : Continuous (fun v => P.sp (a v) b) := by
    suffices h : Continuous (fun v => M.equiv (P.sp (a v) b)) by
      exact (E.symm.continuous.comp h).congr (fun v => M.equiv.symm_apply_apply _)
    rw [Metric.continuous_iff]
    intro v ε hε
    obtain ⟨δ, hδ, hS⟩ := P.S2 b b_eff (a v) (a_eff v) ε hε
    have hcont : Continuous (fun w => ouNorm (a w - a v)) := by
      have h : Continuous (fun w => M.equiv (a w - a v)) :=
        E.continuous.comp (a_cont.sub (continuous_const (y := a v)))
      simp only [norm_coord, ← Real.norm_eq_abs]
      exact h.fst.norm.add h.snd.norm
    obtain ⟨r, hr, hnear⟩ := Metric.continuousAt_iff.mp hcont.continuousAt δ hδ
    refine ⟨r, hr, fun w hw => ?_⟩
    have h₀ : ouNorm (a v - a v) = 0 := by simp [norm_coord]
    have hnn : 0 ≤ ouNorm (a w - a v) := by rw [norm_coord]; positivity
    have hdiff : ouNorm (a w - a v) < δ := by
      simpa only [Real.dist_eq, h₀, sub_zero, abs_of_nonneg hnn] using hnear hw
    rw [dist_eq_norm, ← map_sub]
    exact (norm_le _).trans_lt (hS (a w) (a_eff w) hdiff)
  -- The spectral inverse square root agrees on these samples with an affine function.
  let f : ℝ → ℝ := fun x => (Real.sqrt x)⁻¹
  let u := (f lp - f lm) / (lp - lm)
  let t := f lm - u * lm
  have affine (x : ℝ) (hx : x = lp ∨ x = lm) : f x = u * x + t := by
    rcases hx with rfl | rfl
    · have hu : u * (lp - lm) = f lp - f lm := div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')
      dsimp only [t]
      linear_combination -hu
    · dsimp only [t]
      ring
  have inv_affine (v : sphere d) : inverseSqrt (a v) = u • a v + t • (1 : J) := by
    let R := resolve (a v)
    let q := R.frame.p
    let l := R.eigenvalue
    have hq_sum : ∑ i, q i = 1 := R.frame.complete
    have ha_sum : a v = ∑ i, l i • q i := R.equation
    have coeff (g : Fin R.n → ℝ) (i : Fin R.n) :
        (∑ j, g j • q j) * q i = g i • q i := by
      rw [Finset.sum_mul, Finset.sum_eq_single i]
      · have h : q i * q i = q i := R.frame.orthIdem.idem i
        rw [smul_mul_assoc, h]
      · intro j _ hji
        have h : q j * q i = 0 := R.frame.orthIdem.orth j i hji
        rw [smul_mul_assoc, h, smul_zero]
      · simp
    have a_mul (i : Fin R.n) : a v * q i = l i • q i :=
      (congrArg (fun x : J => x * q i) ha_sum).trans (coeff l i)
    have a_sq_sum : a v * a v = ∑ i, (l i * l i) • q i := by
      calc
        a v * a v = a v * (∑ i, l i • q i) := congrArg (fun x : J => a v * x) ha_sum
        _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, a_mul, smul_smul]
    have a_sq : a v * a v = (lp + lm) • a v - (lp * lm) • (1 : J) := by
      dsimp only [a]
      rw [pair_mul v.property, ← p_add v.val]
      module
    have roots (i : Fin R.n) : l i = lp ∨ l i = lm := by
      have h : (a v * a v) * q i = ((lp + lm) • a v - (lp * lm) • (1 : J)) * q i :=
        congrArg (fun x : J => x * q i) a_sq
      rw [a_sq_sum, coeff, sub_mul, smul_mul_assoc, smul_mul_assoc,
        EuclideanJordanAlgebra.one_mul, a_mul, smul_smul, ← sub_smul] at h
      have heq := smul_left_injective ℝ (R.frame.primitive i).ne_zero h
      have hzero : (l i - lp) * (l i - lm) = 0 := by linear_combination heq
      simpa only [mul_eq_zero, sub_eq_zero] using hzero
    have hlinear (i : Fin R.n) : f (l i) = u * l i + t := affine (l i) (roots i)
    change (∑ i, f (l i) • q i) = _
    simp_rw [hlinear, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [← ha_sum, hq_sum]
  have inv_cont : Continuous (fun v => inverseSqrt (a v)) :=
    ((a_cont.const_smul u).add continuous_const).congr (fun v => (inv_affine v).symm)
  have mul_cont {F G : sphere d → J} (hF : Continuous F) (hG : Continuous G) :
      Continuous (fun v => F v * G v) := by
    let B : J →L[ℝ] J →L[ℝ] J :=
      ((LinearMap.toContinuousLinearMap : (J →ₗ[ℝ] J) ≃ₗ[ℝ] (J →L[ℝ] J)).toLinearMap.comp
        (jmulₗ J)).toContinuousLinearMap
    exact B.continuous₂.comp₂ hF hG
  have theta_cont : Continuous (fun v => theta P (a v) b) := by
    have left_cont : Continuous (fun v => leftMap P (a v) b) :=
      sp_cont.congr fun v => ((leftMap_spec P (a v) (a_eff v)).1 b b_eff).symm
    exact ((mul_cont inv_cont (mul_cont inv_cont left_cont)).const_smul (2 : ℝ)).sub
      (mul_cont (mul_cont inv_cont inv_cont) left_cont)
  have a_frame (v : sphere d) : frameElement M v.val lp lm = a v := by
    simp only [a, p, map_add, map_smul]
  have log_ratio : Real.log (lp / lm) = s := by
    rw [Real.log_div hlp.ne' hlm.ne']
    simp only [lp, lm, Real.log_exp]
    ring
  have theta_vector (v : sphere d) : (M.equiv (theta P (a v) b)).2 =
      NormedSpace.exp (s • A v) (c⁻¹ • z) := by
    have h := (hA v).2.2 lp lm hlp hlm b
    change M.equiv (coneTheta P (frameElement M v.val lp lm) b) =
      ((M.equiv b).1, NormedSpace.exp (Real.log (lp / lm) • A v) (M.equiv b).2) at h
    rw [a_frame v, he (a v) (a_strict v) (a_eff v) b, log_ratio, b_coord] at h
    exact congrArg Prod.snd h
  have hcont : Continuous (fun v => (M.equiv (theta P (a v) b)).2) :=
    (E.continuous.comp theta_cont).snd
  refine (hcont.const_smul c).congr ?_
  intro v
  change c • (M.equiv (theta P (a v) b)).2 = _
  rw [theta_vector, map_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
