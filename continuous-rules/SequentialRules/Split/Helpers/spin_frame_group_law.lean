module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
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

theorem spin_frame_group_law (P : SequentialProduct J) {d : ℕ} (M : SpinModel J d) (v : sphere d)
    (O : ℝ → (Vec d →L[ℝ] Vec d))
    (hO : ∀ lp lm : ℝ, 0 < lp → 0 < lm → ∀ y : J,
      M.equiv (coneTheta P (frameElement M v.val lp lm) y) =
        ((M.equiv y).1, O (Real.log (lp / lm)) (M.equiv y).2))
    (he : ∀ x : J, StrictPositive x → IsEffect x → ∀ y, coneTheta P x y = theta P x y) : O 0 = ContinuousLinearMap.id ℝ (Vec d) ∧
    ∀ s t, O (s+t) = (O s).comp (O t) := by
  classical
  -- Use the two diagonal coordinates and the component orthogonal to the frame axis.
  let D : ℝ → ℝ → J := frameElement M v.val
  let k : Vec d →ₗ[ℝ] ℝ := innerₗ (Vec d) v.val
  have kv : k v.val = 1 := by
    change inner ℝ v.val v.val = 1
    rw [real_inner_self_eq_norm_sq, v.property, one_pow]
  let off : Vec d → Vec d := fun z => z - k z • v.val
  let a₀ := (LinearMap.fst ℝ ℝ (Vec d)).comp M.equiv.toLinearMap
  let z₀ := (LinearMap.snd ℝ ℝ (Vec d)).comp M.equiv.toLinearMap
  let C : J →ₗ[ℝ] (ℝ × ℝ × Vec d) :=
    (a₀ + k.comp z₀).prod ((a₀ - k.comp z₀).prod
      (z₀ - (LinearMap.toSpanSingleton ℝ (Vec d) v.val).comp (k.comp z₀)))
  have C_apply (y : J) : C y = ((M.equiv y).1 + k (M.equiv y).2,
      (M.equiv y).1 - k (M.equiv y).2, off (M.equiv y).2) := rfl
  let S (a b c : ℝ) : (ℝ × ℝ × Vec d) →ₗ[ℝ] (ℝ × ℝ × Vec d) :=
    let u := LinearMap.fst ℝ ℝ (ℝ × Vec d)
    let w := LinearMap.snd ℝ ℝ (ℝ × Vec d)
    (a • u).prod ((b • (LinearMap.fst ℝ ℝ (Vec d)).comp w).prod
      (c • (LinearMap.snd ℝ ℝ (Vec d)).comp w))
  have S_apply (a b c : ℝ) (u : ℝ × ℝ × Vec d) :
      S a b c u = (a • u.1, b • u.2.1, c • u.2.2) := rfl
  have equD (a b : ℝ) : M.equiv (D a b) = ((a+b)/2, ((a-b)/2) • v.val) := by
    simp only [D, LinearEquiv.apply_symm_apply, spinAtom, Prod.smul_mk, Prod.mk_add_mk]
    exact Prod.ext (by simp only [smul_eq_mul]; ring) (by module)
  have CD (a b : ℝ) : C (D a b) = (a,b,0) := by
    rw [C_apply, equD]
    simp only [off, map_smul, kv, smul_eq_mul, mul_one, sub_self]
    exact Prod.ext (by ring) (Prod.ext (by ring) rfl)
  have D_one : D 1 1 = 1 := by
    apply M.equiv.injective
    rw [equD, M.unit]
    norm_num [spinUnit]
  have C_inj : Function.Injective C := by
    intro x y hxy
    apply M.equiv.injective
    rw [C_apply x, C_apply y] at hxy
    have hp := congrArg Prod.fst hxy
    have hm := congrArg (fun z => z.2.1) hxy
    have hz := congrArg (fun z => z.2.2) hxy
    dsimp only at hp hm hz
    have hk : k (M.equiv x).2 = k (M.equiv y).2 := by linarith
    exact Prod.ext (by linarith) (by simpa [off, hk] using hz)
  have C_mul (a b : ℝ) (y : J) : C (D a b * y) = S a b ((a+b)/2) (C y) := by
    rw [C_apply, M.mul, equD, S_apply, C_apply]
    simp only [spinMul, off, real_inner_smul_left,
      show ∀ z, inner ℝ v.val z = k z from fun _ => rfl, map_add, map_smul, kv,
      smul_eq_mul, mul_one]
    exact Prod.ext (by ring) (Prod.ext (by ring) (by module))
  have D_mul (a b c e : ℝ) : D a b * D c e = D (a*c) (b*e) := by
    apply C_inj
    rw [C_mul, CD, CD]
    simp [S_apply, smul_eq_mul]
  have D_sub (a b c e : ℝ) : D a b - D c e = D (a-c) (b-e) := by
    apply C_inj
    simp [map_sub, CD]
  have D_pos (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Positive (D a b) :=
    ⟨D (Real.sqrt a) (Real.sqrt b), by rw [D_mul, Real.mul_self_sqrt ha, Real.mul_self_sqrt hb]⟩
  have D_effect (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
      IsEffect (D a b) := by
    refine ⟨D_pos a b ha hb, ?_⟩
    change Positive (1 - D a b)
    rw [← D_one, D_sub]
    exact D_pos _ _ (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')
  have D_strict (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : StrictPositive (D a b) := by
    refine ⟨min a b, lt_min ha hb, ?_⟩
    have hunit (r : ℝ) : r • (1 : J) = D r r := by
      apply C_inj
      rw [map_smul, ← D_one, CD, CD]
      simp
    change Positive (D a b - min a b • (1 : J))
    rw [hunit, D_sub]
    exact D_pos _ _ (sub_nonneg.mpr (min_le_left _ _)) (sub_nonneg.mpr (min_le_right _ _))
  -- Evaluate the spectral calculus coordinatewise, using the actual chosen resolution.
  have cfcD (f : ℝ → ℝ) (a b : ℝ) : cfc f (D a b) = D (f a) (f b) := by
    let x := D a b
    let R := resolve x
    have eig (i : Fin R.n) : x * R.frame.p i = R.eigenvalue i • R.frame.p i := by
      calc
        x * R.frame.p i = (∑ j, R.eigenvalue j • R.frame.p j) * R.frame.p i :=
          congrArg (fun y => y * R.frame.p i) R.equation
        _ = _ := by
          rw [Finset.sum_mul, Finset.sum_eq_single i]
          · rw [smul_mul_assoc, R.frame.orthIdem.idem i]
          · intro j _ hji
            rw [smul_mul_assoc, R.frame.orthIdem.orth j i hji, smul_zero]
          · simp
    have smulCongr (V : Type) [AddCommGroup V] [Module ℝ V] {r s : ℝ} {u : V}
        (h : r • u = s • u) : f r • u = f s • u := by
      by_cases hrs : r = s
      · rw [hrs]
      · have hz : (r-s) • u = 0 := by rw [sub_smul, h, sub_self]
        rw [(smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hrs), smul_zero, smul_zero]
    have hs (i : Fin R.n) : C (f (R.eigenvalue i) • R.frame.p i) =
        S (f a) (f b) (f ((a+b)/2)) (C (R.frame.p i)) := by
      have h := congrArg C (eig i)
      change C (D a b * R.frame.p i) = C (R.eigenvalue i • R.frame.p i) at h
      rw [C_mul, S_apply, map_smul] at h
      rw [map_smul, S_apply]
      exact Prod.ext (smulCongr ℝ (congrArg Prod.fst h.symm))
        (Prod.ext (smulCongr ℝ (congrArg (fun u => u.2.1) h.symm))
          (smulCongr (Vec d) (congrArg (fun u => u.2.2) h.symm)))
    apply C_inj
    change C (∑ i, f (R.eigenvalue i) • R.frame.p i) = _
    rw [map_sum]
    simp_rw [hs]
    rw [← map_sum, ← map_sum, R.frame.complete, ← D_one, CD, CD]
    simp [S_apply]
  have C_Q (a b : ℝ) (y : J) : C (Q (D a b) y) = S (a*a) (b*b) (a*b) (C y) := by
    rw [Q, map_sub, map_smul, C_mul, C_mul, D_mul, C_mul]
    simp only [S_apply]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change 2 * (a * (a * (C y).1)) - a*a * (C y).1 = a*a * (C y).1
      ring
    · change 2 * (b * (b * (C y).2.1)) - b*b * (C y).2.1 = b*b * (C y).2.1
      ring
    · change (2 : ℝ) • (((a+b)/2) • (((a+b)/2) • (C y).2.2)) -
        ((a*a+b*b)/2) • (C y).2.2 = (a*b) • (C y).2.2
      module
  let ell (a b : ℝ) : ℝ := Real.log (a/b)
  let T (s : ℝ) (y : J) : J := M.equiv.symm ((M.equiv y).1, O s (M.equiv y).2)
  have Te (s : ℝ) (y : J) : M.equiv (T s y) = ((M.equiv y).1, O s (M.equiv y).2) :=
    M.equiv.apply_symm_apply _
  have comparison (a b : ℝ) (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1) (y : J) :
      Q (inverseSqrt (D a b)) (leftMap P (D a b) y) = T (ell a b) y := by
    apply M.equiv.injective
    change M.equiv (theta P (D a b) y) = _
    rw [← he _ (D_strict a b ha hb) (D_effect a b ha.le ha' hb.le hb'), Te]
    exact hO a b ha hb y
  have L_C (a b : ℝ) (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1) (y : J) :
      C (leftMap P (D a b) y) = S a b (Real.sqrt a * Real.sqrt b) (C (T (ell a b) y)) := by
    have h := congrArg C (comparison a b ha ha' hb hb' y)
    rw [inverseSqrt, cfcD, C_Q] at h
    rw [← h]
    simp only [S_apply, smul_smul]
    have can (r : ℝ) (hr : 0 < r) : r * ((Real.sqrt r)⁻¹ * (Real.sqrt r)⁻¹) = 1 := by
      nth_rw 1 [← Real.mul_self_sqrt hr.le]
      rw [mul_mul_mul_comm, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hr), one_mul]
    simp only [can a ha, can b hb, mul_mul_mul_comm (Real.sqrt a) (Real.sqrt b),
      mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr ha), mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hb),
      mul_one, one_smul, Prod.mk.eta]
  have O_zero : O 0 = ContinuousLinearMap.id ℝ (Vec d) := by
    have h₁ : IsEffect (1 : J) := D_one ▸ D_effect 1 1 zero_le_one le_rfl zero_le_one le_rfl
    have L₁ := (leftMap_spec P 1 h₁).2.2 (ContinuousLinearMap.id ℝ J)
      (fun y hy => (P.S3 y hy).symm)
    have T₀ (y : J) : y = T 0 y := by
      apply C_inj
      simpa [D_one, ← L₁, ell, S_apply] using
        L_C 1 1 zero_lt_one le_rfl zero_lt_one le_rfl y
    apply ContinuousLinearMap.ext
    intro z
    have h := congrArg (fun y => (M.equiv y).2) (T₀ (M.equiv.symm (0,z)))
    simpa only [Te, LinearEquiv.apply_symm_apply, ContinuousLinearMap.id_apply] using h.symm
  -- The spin determinant bounds the vector action of each comparison map.
  let det (u : ℝ × ℝ × Vec d) : ℝ := u.1 * u.2.1 - ‖u.2.2‖^2
  have off_sq (z : Vec d) : ‖off z‖^2 = ‖z‖^2 - (k z)^2 := by
    dsimp only [off]
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm v.val z]
    change ‖z‖^2 - 2 * (k z * k z) + ‖k z • v.val‖^2 = _
    rw [norm_smul, Real.norm_eq_abs, v.property, mul_one, sq_abs]
    ring
  have det_C (y : J) : det (C y) = (M.equiv y).1^2 - ‖(M.equiv y).2‖^2 := by
    change (C y).1 * (C y).2.1 - ‖(C y).2.2‖^2 = _
    rw [C_apply]
    dsimp only
    rw [off_sq]
    ring
  have det_S (a b r : ℝ) (hr : r^2 = a*b) (u : ℝ × ℝ × Vec d) :
      det (S a b r u) = (a*b) * det u := by
    change (a*u.1)*(b*u.2.1) - ‖r • u.2.2‖^2 = (a*b) * (u.1*u.2.1 - ‖u.2.2‖^2)
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hr]
    ring
  have det_pos (y : J) (hy : Positive y) : 0 ≤ det (C y) := by
    obtain ⟨w, rfl⟩ := hy
    rw [det_C, M.mul]
    dsimp only [spinMul]
    rw [real_inner_self_eq_norm_sq, ← add_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    let α := (M.equiv w).1
    let n := ‖(M.equiv w).2‖
    calc
      0 ≤ (α^2 - n^2)^2 := sq_nonneg _
      _ = (α*α + n^2)^2 - (α+α)^2 * n^2 := by ring
  have pos_boundary (z : Vec d) : Positive (M.equiv.symm (‖z‖,z)) := by
    by_cases hz : z = 0
    · subst z
      refine ⟨0, ?_⟩
      rw [zero_mul, norm_zero]
      exact M.equiv.symm.map_zero.symm
    let u : Vec d := ‖z‖⁻¹ • z
    have hu : ‖u‖ = 1 := by
      change ‖‖z‖⁻¹ • z‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
    let p := M.equiv.symm (spinAtom u)
    have pp : p * p = p := by
      apply M.equiv.injective
      rw [M.mul]
      simp only [p, LinearEquiv.apply_symm_apply, spinAtom, spinMul]
      refine Prod.ext ?_ ?_
      · dsimp only
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
        norm_num
      · dsimp only
        module
    refine ⟨Real.sqrt (2*‖z‖) • p, ?_⟩
    rw [smul_mul_assoc, mul_smul_comm, pp, smul_smul, Real.mul_self_sqrt (by positivity)]
    apply M.equiv.injective
    simp only [map_smul, p, LinearEquiv.apply_symm_apply, spinAtom, Prod.smul_mk]
    refine Prod.ext ?_ ?_
    · change 2 * ‖z‖ * (1/2) = ‖z‖
      ring
    · change (2*‖z‖) • ((1/2 : ℝ) • u) = z
      dsimp only [u]
      rw [smul_smul, smul_smul, show 2*‖z‖*(1/2) = ‖z‖ by ring,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]
  have contraction (a b : ℝ) (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1)
      (z : Vec d) : ‖O (ell a b) z‖ ≤ ‖z‖ := by
    let y := M.equiv.symm (‖z‖,z)
    have h := det_pos _ ((leftMap_spec P (D a b) (D_effect a b ha.le ha' hb.le hb')).2.1
      y (pos_boundary z))
    have hr : (Real.sqrt a * Real.sqrt b)^2 = a*b := by
      rw [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
    rw [L_C a b ha ha' hb hb', det_S a b _ hr, det_C, Te] at h
    simp only [y, LinearEquiv.apply_symm_apply] at h
    have h' := nonneg_of_mul_nonneg_right h (mul_pos ha hb)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (sub_nonneg.mp h')
  -- Realize each log-ratio by a pair of complementary frame coefficients.
  let B (s : ℝ) := (1 + Real.exp s)⁻¹
  let A (s : ℝ) := Real.exp s * B s
  have B_pos (s : ℝ) : 0 < B s := inv_pos.mpr (by positivity)
  have A_pos (s : ℝ) : 0 < A s := mul_pos (Real.exp_pos s) (B_pos s)
  have AB_sum (s : ℝ) : A s + B s = 1 := by
    calc
      A s + B s = (1 + Real.exp s) * B s := by dsimp only [A]; ring
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have A_le (s : ℝ) : A s ≤ 1 := by linarith [AB_sum s, B_pos s]
  have B_le (s : ℝ) : B s ≤ 1 := by linarith [AB_sum s, A_pos s]
  have AB_log (s : ℝ) : ell (A s) (B s) = s := by
    change Real.log ((Real.exp s * B s) / B s) = s
    rw [mul_div_cancel_right₀ _ (B_pos s).ne', Real.log_exp]
  have normO (s : ℝ) (z : Vec d) : ‖O s z‖ ≤ ‖z‖ := by
    rw [← AB_log s]
    exact contraction _ _ (A_pos s) (A_le s) (B_pos s) (B_le s) z
  have k_le (s : ℝ) : k (O s v.val) ≤ 1 :=
    calc
      _ ≤ ‖v.val‖ * ‖O s v.val‖ := real_inner_le_norm _ _
      _ ≤ 1 := by simpa only [v.property, one_mul] using normO s v.val
  -- Compatibility with the complement forces equality in the axial norm bound.
  have k_eq (s : ℝ) : k (O s v.val) = 1 := by
    by_cases hs : s = 0
    · simp [hs, O_zero, kv]
    let a := A s
    let b := B s
    have ha : 0 < a := A_pos s
    have hb : 0 < b := B_pos s
    have ha₁ : a ≤ 1 := A_le s
    have hb₁ : b ≤ 1 := B_le s
    have hsum : a+b = 1 := AB_sum s
    have hab : a ≠ b := by
      intro h
      apply hs
      rw [← AB_log s]
      change Real.log (a/b) = 0
      rw [h, div_self hb.ne', Real.log_one]
    have hcompl : 1 - D a b = D b a := by
      rw [← D_one, D_sub, show 1-a = b by linarith, show 1-b = a by linarith]
    have habE := D_effect a b ha.le ha₁ hb.le hb₁
    have hbaE := D_effect b a hb.le hb₁ ha.le ha₁
    have h := P.S6_compl (D a b) (D a b) habE habE rfl
    change P.sp (D a b) (1 - D a b) = P.sp (1 - D a b) (D a b) at h
    rw [hcompl, ← (leftMap_spec P _ habE).1 _ hbaE, ← (leftMap_spec P _ hbaE).1 _ habE] at h
    have hC := congrArg C h
    rw [L_C a b ha ha₁ hb hb₁, L_C b a hb hb₁ ha ha₁, S_apply, S_apply,
      C_apply, C_apply, Te, Te, equD b a, equD a b] at hC
    have hplus := congrArg Prod.fst hC
    change a * ((b+a)/2 + k (O (ell a b) (((b-a)/2) • v.val))) =
      b * ((a+b)/2 + k (O (ell b a) (((a-b)/2) • v.val))) at hplus
    simp only [map_smul, smul_eq_mul] at hplus
    have hfac : (a-b) * (a+b - (a*k (O (ell a b) v.val) + b*k (O (ell b a) v.val))) = 0 := by
      linear_combination 2 * hplus
    have hz := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hab)
    have hn := mul_nonneg hb.le (sub_nonneg.mpr (k_le (ell b a)))
    have hnonpos : a * (1 - k (O (ell a b) v.val)) ≤ 0 := by linarith
    rw [← AB_log s]
    exact le_antisymm (k_le _) (sub_nonpos.mp (nonpos_of_mul_nonpos_right hnonpos ha))
  have eq_axis (z : Vec d) (hn : ‖z‖ ≤ 1) (hk : k z = 1) : z = v.val := by
    refine eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℝ) (by rwa [v.property]) ?_
    change inner ℝ z v.val = ‖v.val‖^2
    rw [real_inner_comm v.val z, v.property, one_pow]
    exact hk
  have O_fix (s : ℝ) : O s v.val = v.val :=
    eq_axis _ (by simpa only [v.property] using normO s v.val) (k_eq s)
  have O_along (s : ℝ) (z : Vec d) : k (O s z) = k z := by
    let U := ContinuousLinearMap.adjoint (O s)
    have hn : ‖O s‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun z => by simpa only [one_mul] using normO s z
    have un : ‖U v.val‖ ≤ 1 :=
      calc
        _ ≤ ‖U‖ * ‖v.val‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 := by simpa only [U, LinearIsometryEquiv.norm_map, v.property, mul_one] using hn
    have uinner (w : Vec d) : inner ℝ (U v.val) w = k (O s w) :=
      ContinuousLinearMap.adjoint_inner_left _ _ _
    have uk : k (U v.val) = 1 := by
      change inner ℝ v.val (U v.val) = _
      rw [real_inner_comm (U v.val) v.val, uinner, k_eq]
    rw [← uinner, eq_axis _ un uk]
    rfl
  have T_C (s : ℝ) (y : J) : C (T s y) = ((C y).1, (C y).2.1, O s (C y).2.2) := by
    rw [C_apply (T s y), Te, C_apply y]
    simp only [O_along, off, map_sub, map_smul, O_fix]
  have L_off (a b : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1) (hb : 0 < b) (hb₁ : b ≤ 1) (y : J) :
      (C (leftMap P (D a b) y)).2.2 = (Real.sqrt a * Real.sqrt b) • O (ell a b) (C y).2.2 := by
    rw [L_C a b ha ha₁ hb hb₁, T_C, S_apply]
  -- Frame effects now multiply coefficientwise, so S5 composes their left maps.
  have diag_sp (a b c e : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1) (hb : 0 < b) (hb₁ : b ≤ 1)
      (hce : IsEffect (D c e)) : P.sp (D a b) (D c e) = D (a*c) (b*e) := by
    rw [← (leftMap_spec P _ (D_effect a b ha.le ha₁ hb.le hb₁)).1 _ hce]
    apply C_inj
    rw [L_C a b ha ha₁ hb hb₁, T_C, CD, CD, S_apply]
    simp [smul_eq_mul]
  have L_comp (x y : J) (hx : IsEffect x) (hy : IsEffect y) (h : Compatible P.sp x y) :
      (leftMap P x).comp (leftMap P y) = leftMap P (P.sp x y) :=
    (leftMap_spec P _ (P.closed x y hx hy)).2.2 _ (fun z hz => by
      rw [ContinuousLinearMap.comp_apply, (leftMap_spec P y hy).1 z hz,
        (leftMap_spec P x hx).1 _ (P.closed y z hy hz)]
      exact P.S5 x y z hx hy hz h)
  refine ⟨O_zero, ?_⟩
  intro s t
  let a := A s
  let b := B s
  let c := A t
  let e := B t
  have ha : 0 < a := A_pos s
  have hb : 0 < b := B_pos s
  have hc : 0 < c := A_pos t
  have hd : 0 < e := B_pos t
  have ha₁ : a ≤ 1 := A_le s
  have hb₁ : b ≤ 1 := B_le s
  have hc₁ : c ≤ 1 := A_le t
  have hd₁ : e ≤ 1 := B_le t
  have hE := D_effect a b ha.le ha₁ hb.le hb₁
  have hE' := D_effect c e hc.le hc₁ hd.le hd₁
  have hsp := diag_sp a b c e ha ha₁ hb hb₁ hE'
  have hcompat : Compatible P.sp (D a b) (D c e) := by
    unfold Compatible
    rw [hsp, diag_sp c e a b hc hc₁ hd hd₁ hE, mul_comm c a, mul_comm e b]
  have hcomp := L_comp (D a b) (D c e) hE hE' hcompat
  rw [hsp] at hcomp
  have hell : ell (a*c) (b*e) = s+t := by
    change Real.log ((a*c)/(b*e)) = s+t
    rw [← div_mul_div_comm, Real.log_mul (div_ne_zero ha.ne' hb.ne') (div_ne_zero hc.ne' hd.ne')]
    exact congrArg₂ (· + ·) (AB_log s) (AB_log t)
  have hr : Real.sqrt (a*c) * Real.sqrt (b*e) =
      (Real.sqrt a * Real.sqrt b) * (Real.sqrt c * Real.sqrt e) := by
    rw [Real.sqrt_mul ha.le, Real.sqrt_mul hb.le, mul_mul_mul_comm (Real.sqrt a)]
  apply ContinuousLinearMap.ext
  intro z
  let y := M.equiv.symm ((0 : ℝ), z)
  have hoff := congrArg (fun L : J →L[ℝ] J => (C (L y)).2.2) hcomp
  change (C (leftMap P (D a b) (leftMap P (D c e) y))).2.2 =
    (C (leftMap P (D (a*c) (b*e)) y)).2.2 at hoff
  rw [L_off a b ha ha₁ hb hb₁, L_off c e hc hc₁ hd hd₁,
    L_off _ _ (mul_pos ha hc) (mul_le_one₀ ha₁ hc.le hc₁) (mul_pos hb hd)
      (mul_le_one₀ hb₁ hd.le hd₁),
    hr, hell, show ell a b = s from AB_log s, show ell c e = t from AB_log t,
    map_smul, smul_smul] at hoff
  have hcancel := smul_right_injective (Vec d)
    (show (Real.sqrt a * Real.sqrt b) * (Real.sqrt c * Real.sqrt e) ≠ 0 by positivity) hoff.symm
  have hz : O (s+t) (off z) = O s (O t (off z)) := by
    simpa only [C_apply, y, LinearEquiv.apply_symm_apply] using hcancel
  have h := congrArg (fun w : Vec d => w + k z • v.val) hz
  simpa only [ContinuousLinearMap.comp_apply, off, map_sub, map_smul, O_fix, sub_add_cancel] using h

end SequentialRules.Split.Helpers.Core
