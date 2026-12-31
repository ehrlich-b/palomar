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

theorem spin_generator_uniform_pointwise (P : SequentialProduct J) {d : ℕ} (M : SpinModel J d) (hd : 2 ≤ d) (A : sphere d → (Vec d →L[ℝ] Vec d))
    (hA : ∀ v, IsGenerator P M v.val (A v)) (he : ∀ x : J, StrictPositive x → IsEffect x → ∀ y, coneTheta P x y = theta P x y) :
    ∀ v : sphere d, ContinuousAt
      (fun q : sphere d × ℝ => NormedSpace.exp (q.2 • A q.1)) (v, 0) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let i₀ : Fin d := ⟨0, (show 0 < 2 by decide).trans_le hd⟩
  let axis₀ : sphere d := ⟨b i₀, b.norm_eq_one i₀⟩
  let F (v : Vec d) (r s : ℝ) : J := frameElement M v r s
  have hF (v : Vec d) (r s : ℝ) :
      M.equiv (F v r s) = ((r + s) / 2, ((r - s) / 2) • v) := by
    simp only [F, LinearEquiv.apply_symm_apply, spinAtom]
    apply Prod.ext
    · change r * (1 / 2) + s * (1 / 2) = (r + s) / 2
      ring
    · change r • ((1 / 2 : ℝ) • v) + s • ((1 / 2 : ℝ) • -v) = ((r - s) / 2) • v
      module
  have hunit (v : Vec d) : F v 1 1 = 1 := by
    apply M.equiv.injective
    rw [hF, M.unit, spinUnit]
    norm_num
  have hshift (v : Vec d) (r s k : ℝ) : F v r s - k • (1 : J) = F v (r - k) (s - k) := by
    rw [← hunit v]
    simp only [F, map_add, map_smul]
    module
  have hmul (v : sphere d) (r s t u : ℝ) :
      F v.val r s * F v.val t u = F v.val (r * t) (s * u) := by
    have hv : inner ℝ v.val v.val = 1 := by
      simp [v.property]
    apply M.equiv.injective
    rw [M.mul, hF, hF, hF]
    apply Prod.ext
    · simp only [spinMul, real_inner_smul_left, real_inner_smul_right, hv]
      ring
    · simp only [spinMul, smul_smul, ← add_smul]
      congr 1
      ring
  have hposF (v : sphere d) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) : Positive (F v.val r s) := by
    refine ⟨F v.val (Real.sqrt r) (Real.sqrt s), ?_⟩
    rw [hmul, Real.mul_self_sqrt hr, Real.mul_self_sqrt hs]
  have hpos (x : J) : Positive x ↔ ‖(M.equiv x).2‖ ≤ (M.equiv x).1 := by
    constructor
    · rintro ⟨y, rfl⟩
      rw [M.mul]
      rcases M.equiv y with ⟨a, u⟩
      change ‖a • u + a • u‖ ≤ a * a + inner ℝ u u
      rw [← add_smul, norm_smul, Real.norm_eq_abs, ← two_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
        real_inner_self_eq_norm_sq]
      nlinarith [sq_abs a, sq_nonneg (|a| - ‖u‖)]
    · intro hx
      let a := (M.equiv x).1
      let u := (M.equiv x).2
      have haxis : ∃ w : sphere d, ‖u‖ • w.val = u := by
        by_cases hu : u = 0
        · exact ⟨axis₀, by simp [hu]⟩
        have hr := norm_ne_zero_iff.mpr hu
        refine ⟨⟨‖u‖⁻¹ • u, ?_⟩, ?_⟩
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
            inv_mul_cancel₀ hr]
        · change ‖u‖ • (‖u‖⁻¹ • u) = u
          rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
      obtain ⟨w, hw⟩ := haxis
      have heq : F w.val (a + ‖u‖) (a - ‖u‖) = x := by
        apply M.equiv.injective
        rw [hF]
        have h₁ : (a + ‖u‖ + (a - ‖u‖)) / 2 = a := by ring
        have h₂ : (a + ‖u‖ - (a - ‖u‖)) / 2 = ‖u‖ := by ring
        rw [h₁, h₂, hw]
      rw [← heq]
      exact hposF w (by linarith [norm_nonneg u]) (sub_nonneg.mpr hx)
  have hou (x : J) : ouNorm x = |(M.equiv x).1| + ‖(M.equiv x).2‖ := by
    unfold ouNorm
    have hs : {r : ℝ | 0 ≤ r ∧ Below (-r • (1 : J)) x ∧ Below x (r • (1 : J))} =
        Set.Ici (|(M.equiv x).1| + ‖(M.equiv x).2‖) := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_Ici, Below, hpos, map_sub, map_smul, M.unit, spinUnit,
        Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_zero, sub_zero, zero_sub,
        norm_neg, smul_eq_mul, mul_one]
      rw [← le_sub_iff_add_le, abs_le]
      constructor
      · rintro ⟨_, h₁, h₂⟩
        constructor <;> linarith
      · rintro ⟨h₁, h₂⟩
        refine ⟨?_, ?_, ?_⟩ <;> linarith [norm_nonneg (M.equiv x).2]
    rw [hs, csInf_Ici]
  -- Compare the chosen spectral resolution with the two frame coefficients.
  have hcfc (f : ℝ → ℝ) (v : sphere d) (r s : ℝ) :
      cfc f (F v.val r s) = F v.val (f r) (f s) := by
    let x := F v.val r s
    let R := resolve x
    let p := R.frame.p
    let l := R.eigenvalue
    let diag (a : Fin R.n → ℝ) : J := ∑ i, a i • p i
    have hp (a : Fin R.n → ℝ) (i : Fin R.n) : diag a * p i = a i • p i := by
      change (∑ j, a j • p j) * p i = _
      rw [Finset.sum_mul, Finset.sum_eq_single i]
      · rw [smul_mul_assoc, R.frame.orthIdem.idem i]
      · intro j _ hji
        rw [smul_mul_assoc, R.frame.orthIdem.orth j i hji, smul_zero]
      · simp
    have hprod (a b : Fin R.n → ℝ) : diag a * diag b = diag (fun i => a i * b i) := by
      change diag a * (∑ i, b i • p i) = _
      simp only [Finset.mul_sum, mul_smul_comm, hp, smul_smul, diag, mul_comm (b _)]
    have hone : diag (fun _ => 1) = 1 := by
      simpa only [diag, one_smul] using R.frame.complete
    have hx : x = diag l := R.equation
    have hsub (k : ℝ) : x - k • (1 : J) = diag (fun i => l i - k) := by
      conv_lhs => rw [hx, ← hone]
      simp only [diag, Finset.smul_sum, smul_smul, mul_one, sub_smul, Finset.sum_sub_distrib]
    have hz : (x - r • (1 : J)) * (x - s • (1 : J)) = 0 := by
      dsimp only [x]
      rw [hshift, hshift, hmul]
      simp [F]
    rw [hsub r, hsub s, hprod] at hz
    have hl (i : Fin R.n) : l i = r ∨ l i = s := by
      have hi := congrArg (fun z : J => z * p i) hz
      change diag (fun k => (l k - r) * (l k - s)) * p i = 0 * p i at hi
      rw [hp, zero_mul] at hi
      have hs := (smul_eq_zero.mp hi).resolve_right (R.frame.primitive i).ne_zero
      exact (mul_eq_zero.mp hs).imp sub_eq_zero.mp sub_eq_zero.mp
    obtain ⟨a, b, hr, hs⟩ : ∃ a b : ℝ, a * r + b = f r ∧ a * s + b = f s := by
      by_cases h : r = s
      · exact ⟨0, f r, by simp [h]⟩
      · let a := (f r - f s) / (r - s)
        refine ⟨a, f s - a * s, ?_, by ring⟩
        have ha : a * (r - s) = f r - f s := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
        linarith
    have hf (i : Fin R.n) : f (l i) = a * l i + b := by
      rcases hl i with h | h
      · rw [h, hr]
      · rw [h, hs]
    calc
      cfc f x = diag (fun i => f (l i)) := rfl
      _ = a • x + b • (1 : J) := by
        conv_rhs => rw [hx, ← hone]
        simp only [diag, hf, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul, mul_one]
      _ = F v.val (f r) (f s) := by
        rw [← hr, ← hs, ← hunit v.val]
        simp only [x, F, map_add, map_smul]
        module
  -- Parametrize by strict effects, with log spectral ratio equal to the time parameter.
  let lp (q : sphere d × ℝ) := Real.exp (q.2 - max q.2 0)
  let lm (q : sphere d × ℝ) := Real.exp (-max q.2 0)
  let x (q : sphere d × ℝ) := F q.1.val (lp q) (lm q)
  have hp (q) : 0 < lp q := Real.exp_pos _
  have hm (q) : 0 < lm q := Real.exp_pos _
  have hstrict (q) : StrictPositive (x q) := by
    let k := min (lp q) (lm q)
    refine ⟨k, lt_min (hp q) (hm q), ?_⟩
    change Positive (F q.1.val (lp q) (lm q) - k • (1 : J))
    rw [hshift]
    exact hposF _ (sub_nonneg.mpr (min_le_left _ _)) (sub_nonneg.mpr (min_le_right _ _))
  have heffect (v : sphere d) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hr' : r ≤ 1) (hs' : s ≤ 1) :
      IsEffect (F v.val r s) := by
    refine ⟨hposF v hr hs, ?_⟩
    have hcomp : (1 : J) - F v.val r s = F v.val (1 - r) (1 - s) := by
      rw [← hunit v.val]
      simp only [F, map_add, map_smul]
      module
    change Positive ((1 : J) - F v.val r s)
    rw [hcomp]
    exact hposF v (sub_nonneg.mpr hr') (sub_nonneg.mpr hs')
  have heff (q) : IsEffect (x q) :=
    heffect q.1 (hp q).le (hm q).le
      (Real.exp_le_one_iff.mpr (sub_nonpos.mpr (le_max_left _ _)))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _)))
  have hlog (q) : Real.log (lp q / lm q) = q.2 := by
    dsimp only [lp, lm]
    rw [← Real.exp_sub, Real.log_exp]
    ring
  have cM : Continuous M.equiv := M.equiv.toLinearMap.continuous_of_finiteDimensional
  have cMinv : Continuous M.equiv.symm := M.equiv.symm.toLinearMap.continuous_of_finiteDimensional
  have cF {r s : sphere d × ℝ → ℝ} (hr : Continuous r) (hs : Continuous s) :
      Continuous (fun q => F q.1.val (r q) (s q)) := by
    have cv : Continuous (fun q : sphere d × ℝ => q.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have ca {u : sphere d × ℝ → Vec d} (hu : Continuous u) :
        Continuous (fun q => spinAtom (u q)) :=
      continuous_const.prodMk (hu.const_smul (1 / 2 : ℝ))
    exact cMinv.comp' ((hr.smul (ca cv)).add (hs.smul (ca cv.neg)))
  have cp : Continuous lp := by
    dsimp only [lp]
    fun_prop
  have cm : Continuous lm := by
    dsimp only [lm]
    fun_prop
  have cx : Continuous x := cF cp cm
  have croot : Continuous (fun q => inverseSqrt (x q)) := by
    simp only [x, inverseSqrt, hcfc]
    exact cF ((Real.continuous_sqrt.comp cp).inv₀ (fun q => (Real.sqrt_pos.2 (hp q)).ne'))
      ((Real.continuous_sqrt.comp cm).inv₀ (fun q => (Real.sqrt_pos.2 (hm q)).ne'))
  have hgen (q : sphere d × ℝ) (y : J) :
      M.equiv (theta P (x q) y) =
        ((M.equiv y).1, NormedSpace.exp (q.2 • A q.1) (M.equiv y).2) := by
    have h := (hA q.1).2.2 (lp q) (lm q) (hp q) (hm q) y
    change M.equiv (coneTheta P (x q) y) = _ at h
    rw [he (x q) (hstrict q) (heff q) y, hlog q] at h
    exact h
  -- S2 gives continuity on each fixed effect in the spin coordinates.
  have cou : Continuous (ouNorm : J → ℝ) := by
    rw [show (ouNorm : J → ℝ) = _ from funext hou]
    exact (continuous_abs.comp cM.fst).add cM.snd.norm
  have csp (y : J) (hy : IsEffect y) : Continuous (fun q => M.equiv (P.sp (x q) y)) := by
    rw [continuous_iff_continuousAt]
    intro q₀
    rw [Metric.continuousAt_iff']
    intro ε hε
    obtain ⟨δ, hδ, hS2⟩ := P.S2 y hy (x q₀) (heff q₀) ε hε
    have hδ' : ouNorm (x q₀ - x q₀) < δ := by simpa [hou] using hδ
    have hn : ∀ᶠ q in nhds q₀, ouNorm (x q - x q₀) < δ :=
      (cou.comp' (cx.sub continuous_const)).continuousAt.eventually_lt continuousAt_const hδ'
    filter_upwards [hn] with q hq
    have hb := hS2 (x q) (heff q) hq
    rw [hou] at hb
    rw [dist_eq_norm, ← map_sub]
    refine lt_of_le_of_lt (norm_prod_le_iff.mpr ⟨?_, ?_⟩) hb
    · rw [Real.norm_eq_abs]
      exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (abs_nonneg _)
  have ctheta (y : J) (hy : IsEffect y) :
      Continuous (fun q => (M.equiv (theta P (x q) y)).2) := by
    have hL (q) : leftMap P (x q) y = P.sp (x q) y :=
      (leftMap_spec P (x q) (heff q)).1 y hy
    have cL : Continuous (fun q => leftMap P (x q) y) := by
      simpa only [hL, LinearEquiv.symm_apply_apply] using cMinv.comp' (csp y hy)
    let mulL : J →L[ℝ] J →L[ℝ] J :=
      (LinearMap.toContinuousLinearMap.toLinearMap.comp (jmulₗ J)).toContinuousLinearMap
    have cmul {f g : sphere d × ℝ → J} (hf : Continuous f) (hg : Continuous g) :
        Continuous (fun q => f q * g q) := (mulL.continuous.comp' hf).clm_apply hg
    have cQ : Continuous (fun q => theta P (x q) y) := by
      unfold theta Q
      exact ((cmul croot (cmul croot cL)).const_smul (2 : ℝ)).sub (cmul (cmul croot croot) cL)
    exact (cM.comp' cQ).snd
  -- Evaluate on a basis using the effects with spin coordinates (1/2, bᵢ/2).
  let E (q : sphere d × ℝ) : Vec d →L[ℝ] Vec d := NormedSpace.exp (q.2 • A q.1)
  have cE (i : Fin d) : Continuous (fun q => E q (b i)) := by
    let u : sphere d := ⟨b i, b.norm_eq_one i⟩
    let y := F u.val 1 0
    have hy : IsEffect y := heffect u zero_le_one le_rfl le_rfl zero_le_one
    have hv : (M.equiv y).2 = (1 / 2 : ℝ) • b i := by simp [y, hF, u]
    have hq : (2 : ℝ) • (fun q => (M.equiv (theta P (x q) y)).2) = fun q => E q (b i) := by
      funext q
      change (2 : ℝ) • (M.equiv (theta P (x q) y)).2 = E q (b i)
      rw [hgen]
      change (2 : ℝ) • E q ((M.equiv y).2) = _
      rw [hv, map_smul, smul_smul]
      norm_num
    rw [← hq]
    exact (ctheta y hy).const_smul (2 : ℝ)
  -- Reconstruction from finitely many basis values is a continuous linear map.
  let decode : (Fin d → Vec d) →ₗ[ℝ] (Vec d →L[ℝ] Vec d) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (b.toBasis.constr ℝ).toLinearMap
  have hdecode (q : sphere d × ℝ) : decode (fun i => E q (b i)) = E q := by
    apply ContinuousLinearMap.coe_injective
    apply b.toBasis.ext
    intro i
    exact b.toBasis.constr_basis ℝ (fun j => E q (b j)) i
  suffices Continuous E from fun _ => this.continuousAt
  simpa only [hdecode] using decode.continuous_of_finiteDimensional.comp' (continuous_pi cE)

end SequentialRules.Split.Helpers.Core
