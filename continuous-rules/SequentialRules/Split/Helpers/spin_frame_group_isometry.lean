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

theorem spin_frame_group_isometry (P : SequentialProduct J) {d : ℕ} (M : SpinModel J d) (v : sphere d)
    (O : ℝ → (Vec d →L[ℝ] Vec d))
    (hO : ∀ lp lm : ℝ, 0 < lp → 0 < lm → ∀ y : J,
      M.equiv (coneTheta P (frameElement M v.val lp lm) y) =
        ((M.equiv y).1, O (Real.log (lp / lm)) (M.equiv y).2))
    (he : ∀ x : J, StrictPositive x → IsEffect x → ∀ y, coneTheta P x y = theta P x y) : (∀ s x, ‖O s x‖ = ‖x‖) ∧ ∀ s, O s v.val = v.val := by
  classical
  let w : Vec d := v.val
  have hw : ‖w‖ = 1 := v.property
  let ell : Vec d → ℝ := fun z => inner ℝ w z
  have hell : ell w = 1 := by simp [ell, hw]
  have hell_add (x y : Vec d) : ell (x + y) = ell x + ell y := inner_add_right ..
  have hell_smul (t : ℝ) (x : Vec d) : ell (t • x) = t * ell x := real_inner_smul_right ..
  let D : ℝ → ℝ → Spin d := fun p m => p • spinAtom w + m • spinAtom (-w)
  let F : ℝ → ℝ → J := fun p m => M.equiv.symm (D p m)
  have hD (p m : ℝ) : D p m = ((p + m) / 2, ((p - m) / 2) • w) := by
    ext1
    · change p * (1 / 2) + m * (1 / 2) = (p + m) / 2
      ring
    · change p • ((1 / 2 : ℝ) • w) + m • ((1 / 2 : ℝ) • -w) = ((p - m) / 2) • w
      module
  have hF (p m : ℝ) : M.equiv (F p m) = D p m := M.equiv.apply_symm_apply _
  have h1 : F 1 1 = 1 := by
    apply M.equiv.injective
    rw [hF, M.unit, hD]
    simp [spinUnit]
  have hspin_sq (z : Spin d) : spinMul z z = (z.1 ^ 2 + ‖z.2‖ ^ 2, (2 * z.1) • z.2) := by
    rw [spinMul, real_inner_self_eq_norm_sq, pow_two z.1, two_mul, add_smul]
  -- B scales the two frame coordinates by p and m, and the perpendicular coordinate by k.
  let B : ℝ → ℝ → ℝ → Spin d → Spin d := fun p m k y =>
    (((p + m) / 2) * y.1 + ((p - m) / 2) * ell y.2,
      k • y.2 + (((p - m) / 2) * y.1 + ((p + m) / 2 - k) * ell y.2) • w)
  have hB_ax (p m k : ℝ) (y : Spin d) :
      ell (B p m k y).2 = ((p - m) / 2) * y.1 + ((p + m) / 2) * ell y.2 := by
    dsimp only [B]
    rw [hell_add, hell_smul, hell_smul, hell]
    ring
  have hB_mul (p m : ℝ) (y : Spin d) : spinMul (D p m) y = B p m ((p + m) / 2) y := by
    rw [hD]
    simp only [spinMul, real_inner_smul_left, B, ell, sub_self, zero_mul, add_zero, smul_smul]
    congr 1
    module
  have hD_sq (p m : ℝ) : spinMul (D p m) (D p m) = D (p ^ 2) (m ^ 2) := by
    rw [hB_mul, hD p m, hD (p ^ 2) (m ^ 2)]
    simp only [B, hell_smul, hell, mul_one]
    congr 1
    · ring
    · module
  have hpos (p m : ℝ) (hp : 0 ≤ p) (hm : 0 ≤ m) : Positive (F p m) := by
    refine ⟨F (Real.sqrt p) (Real.sqrt m), M.equiv.injective ?_⟩
    rw [M.mul, hF, hF, hD_sq, Real.sq_sqrt hp, Real.sq_sqrt hm]
  have hF_sub (p m r u : ℝ) : F p m - F r u = F (p - r) (m - u) := by
    apply M.equiv.injective
    rw [map_sub, hF, hF, hF]
    dsimp only [D]
    module
  have heff (p m : ℝ) (hp : 0 ≤ p) (hm : 0 ≤ m) (hp' : p ≤ 1) (hm' : m ≤ 1) :
      IsEffect (F p m) := by
    refine ⟨hpos p m hp hm, ?_⟩
    change Positive (1 - F p m)
    rw [← h1, hF_sub]
    exact hpos _ _ (sub_nonneg.mpr hp') (sub_nonneg.mpr hm')
  have hstrict (p m : ℝ) (hp : 0 < p) (hm : 0 < m) : StrictPositive (F p m) := by
    let ε := min p m
    refine ⟨ε, lt_min hp hm, ?_⟩
    have hs : ε • (1 : J) = F ε ε := by
      apply M.equiv.injective
      rw [map_smul, M.unit, hF, hD]
      simp [spinUnit]
    change Positive (F p m - ε • (1 : J))
    rw [hs, hF_sub]
    exact hpos _ _ (sub_nonneg.mpr (min_le_left ..)) (sub_nonneg.mpr (min_le_right ..))
  let plus : Spin d → ℝ := fun y => y.1 + ell y.2
  let minus : Spin d → ℝ := fun y => y.1 - ell y.2
  have hB_plus (p m k : ℝ) (y : Spin d) : plus (B p m k y) = p * plus y := by
    dsimp only [plus]
    rw [hB_ax]
    dsimp only [B]
    ring
  have hB_minus (p m k : ℝ) (y : Spin d) : minus (B p m k y) = m * minus y := by
    dsimp only [minus]
    rw [hB_ax]
    dsimp only [B]
    ring
  -- The resolution can only use the two frame eigenvalues on nonzero summands.
  have hcfc (f : ℝ → ℝ) (p m : ℝ) : cfc f (F p m) = F (f p) (f m) := by
    let R := resolve (F p m)
    have hval (i : Fin R.n) (hi : R.frame.p i ≠ 0) : R.eigenvalue i = p ∨ R.eigenvalue i = m := by
      let z := M.equiv (R.frame.p i)
      let l := R.eigenvalue i
      have hidem : spinMul z z = z := by
        rw [← M.mul, R.frame.orthIdem.idem]
      have hz1 : z.1 ≠ 0 := by
        intro hz
        rw [hspin_sq] at hidem
        have hh := congrArg Prod.fst hidem
        change z.1 ^ 2 + ‖z.2‖ ^ 2 = z.1 at hh
        simp only [hz, zero_pow two_ne_zero, zero_add] at hh
        apply hi
        apply M.equiv.injective
        rw [map_zero]
        exact Prod.ext hz (norm_eq_zero.mp (sq_eq_zero_iff.mp hh))
      have hmul : F p m * R.frame.p i = l • R.frame.p i := by
        calc
          _ = (∑ j : Fin R.n, R.eigenvalue j • R.frame.p j) * R.frame.p i :=
            congrArg (· * R.frame.p i) R.equation
          _ = _ := by
            rw [Finset.sum_mul, Finset.sum_eq_single i]
            · rw [smul_mul_assoc, R.frame.orthIdem.idem]
            · intro j _ hj; rw [smul_mul_assoc, R.frame.orthIdem.orth j i hj, smul_zero]
            · simp
      have hb := congrArg M.equiv hmul
      rw [M.mul, hF, hB_mul, map_smul] at hb
      change B p m ((p + m) / 2) z = l • z at hb
      by_contra! hn
      change l ≠ p ∧ l ≠ m at hn
      have hp := congrArg plus hb
      rw [hB_plus] at hp
      change p * (z.1 + ell z.2) = l * z.1 + ell (l • z.2) at hp
      rw [hell_smul] at hp
      have hm := congrArg minus hb
      rw [hB_minus] at hm
      change m * (z.1 - ell z.2) = l * z.1 - ell (l • z.2) at hm
      rw [hell_smul] at hm
      have hzp : (p - l) * (z.1 + ell z.2) = 0 := by linarith only [hp]
      have hzm : (m - l) * (z.1 - ell z.2) = 0 := by linarith only [hm]
      have hzp' := (mul_eq_zero.mp hzp).resolve_left (sub_ne_zero.mpr hn.1.symm)
      have hzm' := (mul_eq_zero.mp hzm).resolve_left (sub_ne_zero.mpr hn.2.symm)
      exact hz1 (by linarith only [hzp', hzm'])
    -- Interpolate the function by an affine expression at these eigenvalues.
    obtain ⟨A, C, hp, hm⟩ : ∃ A C : ℝ, A + C * p = f p ∧ A + C * m = f m := by
      by_cases h : p = m
      · subst m; exact ⟨f p, 0, by simp, by simp⟩
      · refine ⟨f p - (f p - f m) / (p - m) * p, (f p - f m) / (p - m), by ring, ?_⟩
        field_simp [sub_ne_zero.mpr h]
        ring
    have hres : cfc f (F p m) = A • (1 : J) + C • F p m := calc
      _ = ∑ i : Fin R.n, (A + C * R.eigenvalue i) • R.frame.p i := by
        apply Finset.sum_congr rfl
        intro i _
        change f (R.eigenvalue i) • R.frame.p i = _
        by_cases hi : R.frame.p i = 0
        · simp [hi]
        · rcases hval i hi with h | h
          · rw [h, hp]
          · rw [h, hm]
      _ = _ := by
        simp only [add_smul, ← smul_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
          R.frame.complete, ← R.equation]
    apply M.equiv.injective
    rw [hres, map_add, map_smul, map_smul, ← h1, hF, hF, hF, ← hp, ← hm]
    dsimp only [D]
    module
  have hB_comp (p m k r u l : ℝ) (y : Spin d) :
      B p m k (B r u l y) = B (p * r) (m * u) (k * l) y := by
    ext1
    · simp only [B, hell_add, hell_smul, hell, mul_one]
      ring
    · simp only [B, hell_add, hell_smul, hell, mul_one]
      module
  have hB_scalar (c : ℝ) (y : Spin d) : B c c c y = c • y := by
    ext1
    · change _ = c * y.1
      dsimp only [B]
      ring
    · change _ = c • y.2
      dsimp only [B]
      module
  have hQ (p m : ℝ) (y : J) : M.equiv (Q (F p m) y) = B (p ^ 2) (m ^ 2) (p * m) (M.equiv y) := by
    simp only [Q, map_sub, map_smul, M.mul, hF, hD_sq, hB_mul, hB_comp]
    ext1
    · change (2 : ℝ) * _ - _ = _
      dsimp only [B]
      ring
    · change (2 : ℝ) • _ - _ = _
      dsimp only [B]
      module
  -- Convert the comparison map formula to a formula for the positive left map.
  have hL (p m : ℝ) (hp : 0 < p) (hm : 0 < m) (hp' : p ≤ 1) (hm' : m ≤ 1) (y : J) :
      M.equiv (leftMap P (F p m) y) =
        B p m (Real.sqrt p * Real.sqrt m) ((M.equiv y).1, O (Real.log (p / m)) (M.equiv y).2) := by
    have h := hO p m hp hm y
    change M.equiv (coneTheta P (F p m) y) = _ at h
    rw [he _ (hstrict p m hp hm) (heff p m hp.le hm.le hp' hm'), theta, inverseSqrt, hcfc, hQ] at h
    have g := congrArg (B p m (Real.sqrt p * Real.sqrt m)) h
    have hf (t : ℝ) (ht : 0 < t) : t * ((Real.sqrt t)⁻¹)^2 = 1 := by
      rw [inv_pow, Real.sq_sqrt ht.le, mul_inv_cancel₀ ht.ne']
    have hk : (Real.sqrt p * Real.sqrt m) * ((Real.sqrt p)⁻¹ * (Real.sqrt m)⁻¹) = 1 := by
      rw [← mul_inv, mul_inv_cancel₀ (mul_ne_zero (Real.sqrt_pos.2 hp).ne' (Real.sqrt_pos.2 hm).ne')]
    simpa only [hB_comp, hf _ hp, hf _ hm, hk, hB_scalar, one_smul] using g
  -- The spin determinant detects contraction because left maps take squares to squares.
  let det : Spin d → ℝ := fun y => y.1 ^ 2 - ‖y.2‖ ^ 2
  have hB_det (p m k : ℝ) (hk : k ^ 2 = p * m) (y : Spin d) :
      det (B p m k y) = k ^ 2 * det y := by
    have hi : inner ℝ y.2 w = ell y.2 := real_inner_comm ..
    simp only [det, B, norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hw,
      mul_one, real_inner_smul_left, real_inner_smul_right, hi]
    linear_combination ((ell y.2) ^ 2 - y.1 ^ 2) * hk
  have hdetpos {y : J} (hy : Positive y) : 0 ≤ det (M.equiv y) := by
    obtain ⟨u, rfl⟩ := hy
    rw [M.mul]
    have h (z : Spin d) : det (spinMul z z) = det z ^ 2 := by
      simp only [hspin_sq, det, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [h]
    exact sq_nonneg _
  have hdetL (p m : ℝ) (hp : 0 < p) (hm : 0 < m) (hp' : p ≤ 1) (hm' : m ≤ 1) (y : J) :
      det (M.equiv (leftMap P (F p m) y)) = (p * m) *
        ((M.equiv y).1 ^ 2 - ‖O (Real.log (p / m)) (M.equiv y).2‖ ^ 2) := by
    have hk : (Real.sqrt p * Real.sqrt m)^2 = p * m := by
      rw [mul_pow, Real.sq_sqrt hp.le, Real.sq_sqrt hm.le]
    rw [hL p m hp hm hp' hm' y, hB_det _ _ _ hk, hk]
  have hcontract (p m : ℝ) (hp : 0 < p) (hm : 0 < m) (hp' : p ≤ 1) (hm' : m ≤ 1) (z : Vec d) :
      ‖O (Real.log (p / m)) z‖ ≤ ‖z‖ := by
    by_cases hz : z = 0
    · simp [hz]
    let r := ‖z‖
    have hr : 0 < r := norm_pos_iff.mpr hz
    let u := M.equiv.symm (r, z)
    have hu : M.equiv u = (r, z) := M.equiv.apply_symm_apply _
    have hu2 : M.equiv (u * u) = (2 * r ^ 2, (2 * r) • z) := by
      rw [M.mul, hu, hspin_sq]
      change (r ^ 2 + r ^ 2, (2 * r) • z) = _
      rw [← two_mul]
    have h := hdetpos ((leftMap_spec P _ (heff p m hp.le hm.le hp' hm')).2.1 _ ⟨u, rfl⟩)
    rw [hdetL p m hp hm hp' hm', hu2] at h
    simp only [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < 2 * r by positivity)] at h
    have hf : ∀ a : ℝ, (2 * r ^ 2) ^ 2 - (2 * r * a) ^ 2 = (2 * r)^2 * (r^2 - a^2) := by
      intro a; ring
    rw [hf] at h
    have hsq := nonneg_of_mul_nonneg_right
      (nonneg_of_mul_nonneg_right h (mul_pos hp hm)) (show 0 < (2 * r)^2 by positivity)
    exact le_of_sq_le_sq (sub_nonneg.mp hsq) hr.le
  have hzero (z : Vec d) : O 0 z = z := by
    have hleft : leftMap P (F 1 1) = ContinuousLinearMap.id ℝ J := by
      symm
      apply (leftMap_spec P _ (heff 1 1 zero_le_one zero_le_one le_rfl le_rfl)).2.2
      intro y hy
      simpa only [h1, ContinuousLinearMap.id_apply] using (P.S3 y hy).symm
    let y := M.equiv.symm ((0 : ℝ), z)
    have hy : M.equiv y = (0, z) := M.equiv.apply_symm_apply _
    have h := hL 1 1 zero_lt_one zero_lt_one le_rfl le_rfl y
    simpa only [hleft, ContinuousLinearMap.id_apply, hy, div_self one_ne_zero, Real.log_one,
      Real.sqrt_one, one_mul, hB_scalar, one_smul] using (congrArg Prod.snd h).symm
  have hscalar (c : ℝ) (hc : 0 < c) (hc' : c ≤ 1) (y : J) :
      leftMap P (F c c) y = c • y := by
    apply M.equiv.injective
    rw [hL c c hc hc hc' hc', div_self hc.ne', Real.log_one, hzero, Real.mul_self_sqrt hc.le,
      hB_scalar, map_smul]
  -- Complementary effects have reciprocal eigenvalue ratios.
  have hpair (p m : ℝ) (hp : 0 < p) (hm : 0 < m) (hsum : p + m = 1) :
      (∀ z, ‖O (Real.log (p / m)) z‖ = ‖z‖) ∧ O (Real.log (p / m)) w = w := by
    by_cases hpm : p = m
    · subst m
      simp [hp.ne', hzero]
    have hp1 : p ≤ 1 := by linarith
    have hm1 : m ≤ 1 := by linarith
    let a := F p m
    let b := F m p
    let T := O (Real.log (p / m))
    let U := O (Real.log (m / p))
    let k := Real.sqrt p * Real.sqrt m
    let β := (p - m) / 2
    have hβ : β ≠ 0 := div_ne_zero (sub_ne_zero.mpr hpm) two_ne_zero
    have ha : IsEffect a := heff p m hp.le hm.le hp1 hm1
    have hb : IsEffect b := heff m p hm.le hp.le hm1 hp1
    have hcomp : 1 - a = b := by
      change 1 - F p m = F m p
      rw [← h1, hF_sub, show 1 - p = m by linarith, show 1 - m = p by linarith]
    have hab : P.sp a b = P.sp b a := by
      have h := P.S6_compl a a ha ha rfl
      change P.sp a (1 - a) = P.sp (1 - a) a at h
      rwa [hcomp] at h
    have hLa (y : J) : M.equiv (leftMap P a y) = B p m k ((M.equiv y).1, T (M.equiv y).2) :=
      hL p m hp hm hp1 hm1 y
    have hMa : M.equiv a = ((1 / 2 : ℝ), β • w) := by
      change M.equiv (F p m) = _
      rw [hF, hD, hsum]
    have hMb : M.equiv b = ((1 / 2 : ℝ), (-β) • w) := by
      change M.equiv (F m p) = _
      rw [hF, hD, add_comm m p, hsum, show (m - p) / 2 = -β by dsimp only [β]; ring]
    -- Compatibility saturates the contraction bound along the frame axis.
    have hcompare : p * (1 / 2 + (-β) * ell (T w)) = m * (1 / 2 + β * ell (U w)) := by
      have h := congrArg (fun y => plus (M.equiv y)) hab
      change plus (M.equiv (P.sp a b)) = plus (M.equiv (P.sp b a)) at h
      rw [← (leftMap_spec P a ha).1 b hb, ← (leftMap_spec P b hb).1 a ha,
        hLa b, hL m p hm hp hm1 hp1 a, hB_plus, hB_plus, hMa, hMb] at h
      simpa only [plus, map_smul, hell_smul] using h
    have hweight : p * ell (T w) + m * ell (U w) = 1 := by
      have hz : β * (p * ell (T w) + m * ell (U w) - 1) = 0 := by
        dsimp only [β] at hcompare ⊢
        linear_combination -hcompare
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hβ)
    have hTw : ‖T w‖ ≤ 1 := (hcontract p m hp hm hp1 hm1 w).trans_eq hw
    have hUw : ‖U w‖ ≤ 1 := (hcontract m p hm hp hm1 hp1 w).trans_eq hw
    have he_bound (z : Vec d) (hz : ‖z‖ ≤ 1) : ell z ≤ 1 := calc
      ell z ≤ ‖w‖ * ‖z‖ := real_inner_le_norm _ _
      _ ≤ 1 := by rwa [hw, one_mul]
    have ht : ell (T w) = 1 := by
      have hl := mul_nonneg hp.le (sub_nonneg.mpr (he_bound _ hTw))
      have hr := mul_nonneg hm.le (sub_nonneg.mpr (he_bound _ hUw))
      have hz : p * (1 - ell (T w)) = 0 := by linarith only [hweight, hsum, hl, hr]
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hp.ne')).symm
    have hfix : T w = w := by
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      have h := norm_sub_sq_real (T w) w
      have htinner : inner ℝ (T w) w = 1 := (real_inner_comm ..).trans ht
      rw [htinner, hw] at h
      have ht2 := (sq_le_sq₀ (norm_nonneg (T w)) zero_le_one).2 hTw
      apply le_antisymm _ (norm_nonneg _)
      apply le_of_sq_le_sq _ le_rfl
      linarith only [h, ht2]
    let c := p * m
    have hc : 0 < c := mul_pos hp hm
    have hc1 : c ≤ 1 := mul_le_one₀ hp1 hm.le hm1
    have hprod : P.sp a b = F c c := by
      rw [← (leftMap_spec P a ha).1 b hb]
      apply M.equiv.injective
      have hhalf : (1 / 2 : ℝ) = (p + m) / 2 := by rw [hsum]
      rw [hLa, hMb, map_smul, hfix, hF, hD, hhalf]
      ext1 <;> simp only [B, hell_smul, hell, mul_one, c, β]
      · ring
      · module
    -- Sequential associativity now makes the composition a scalar map.
    have hCL : (leftMap P b).comp (leftMap P a) = leftMap P (F c c) := by
      apply (leftMap_spec P _ (heff c c hc.le hc.le hc1 hc1)).2.2
      intro y hy
      rw [ContinuousLinearMap.comp_apply, (leftMap_spec P a ha).1 y hy,
        (leftMap_spec P b hb).1 _ (P.closed a y ha hy), P.S5 b a y hb ha hy hab.symm, ← hab, hprod]
    have hchain (y : J) : leftMap P b (leftMap P a y) = c • y :=
      (DFunLike.congr_fun hCL y).trans (hscalar c hc hc1 y)
    have hstep (y : J) : c * det (M.equiv y) ≤ det (M.equiv (leftMap P b y)) := by
      rw [hdetL m p hm hp hm1 hp1 y, mul_comm m p]
      apply mul_le_mul_of_nonneg_left _ hc.le
      exact sub_le_sub_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
        (hcontract m p hm hp hm1 hp1 (M.equiv y).2)) _
    refine ⟨?_, hfix⟩
    intro z
    let y := M.equiv.symm ((0 : ℝ), z)
    have hy : M.equiv y = (0, z) := M.equiv.apply_symm_apply _
    have h := hstep (leftMap P a y)
    rw [hchain, map_smul, ← hB_scalar, hB_det _ _ _ (pow_two c)] at h
    rw [hdetL p m hp hm hp1 hm1 y, hy] at h
    change c * (c * ((0 : ℝ)^2 - ‖T z‖^2)) ≤ c^2 * ((0 : ℝ)^2 - ‖z‖^2) at h
    rw [← mul_assoc, ← pow_two c] at h
    have hsq := le_of_mul_le_mul_left h (sq_pos_of_pos hc)
    have hle : ‖z‖^2 ≤ ‖T z‖^2 := by linarith only [hsq]
    exact le_antisymm (hcontract p m hp hm hp1 hm1 z) (le_of_sq_le_sq hle (norm_nonneg _))
  have hparam (s : ℝ) : ∃ p m : ℝ, 0 < p ∧ 0 < m ∧ p + m = 1 ∧ Real.log (p / m) = s := by
    have hden : 0 < 1 + Real.exp s := by positivity
    refine ⟨Real.exp s / (1 + Real.exp s), 1 / (1 + Real.exp s), by positivity, by positivity, ?_, ?_⟩
    · rw [← add_div, add_comm (Real.exp s) 1, div_self hden.ne']
    · rw [div_div_div_cancel_right₀ hden.ne', div_one, Real.log_exp]
  have hs (s : ℝ) : (∀ z, ‖O s z‖ = ‖z‖) ∧ O s w = w := by
    obtain ⟨p, m, hp, hm, hsum, hlog⟩ := hparam s
    simpa only [hlog] using hpair p m hp hm hsum
  exact ⟨fun s => (hs s).1, fun s => (hs s).2⟩

end SequentialRules.Split.Helpers.Core
