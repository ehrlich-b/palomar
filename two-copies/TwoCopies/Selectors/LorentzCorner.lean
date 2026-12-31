module

public import TwoCopies.Selectors.ConeMoments

@[expose] public section

/-! Recover the Lorentz cone using the moment laws and membership of zero. -/

noncomputable section
open scoped BigOperators Polynomial Topology
open Filter EuclideanJordan

namespace TwoCopies.Selectors.Reconstruction

/-- Rank-two reduction. In coordinates write Q,
T, U for the homogeneous quadratics, cubics and quartics obtained from
the moments. The two-root recurrence gives Q (U − Q²) = T². A positive
quadratic is irreducible over the reals in dimension at least two, hence
Q divides T; in dimensions zero and one divide directly. The quotient
has degree one and is the sum of the spectral coefficients. -/
theorem centered_spectral_sum_is_linear
    {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} {u : E} (M : TwoPointMoments C u) :
    ∃ s : LinearMap.ker M.mean →ₗ[ℝ] ℝ,
      ∀ x : LinearMap.ker M.mean, M.third (fun _ => x) = M.second x x * s x := by
  classical
  let K := LinearMap.ker M.mean
  let Q (x : K) := M.second x x
  let T (x : K) := M.third (fun _ => x)
  let U (x : K) := M.fourth (fun _ => x)
  -- The weighted powers of a and b obey the two-root recurrence.
  have hrec (x : K) : Q x * (U x - Q x ^ 2) = T x ^ 2 := by
    obtain ⟨a, b, w, _, hmean, hQ, hT, hU⟩ := M.moment_law x
    change Q x = _ at hQ
    change T x = _ at hT
    change U x = _ at hU
    have hQ' : Q x = -(a * b) := by
      rw [hQ]
      linear_combination (a + b) * hmean
    have hT' : T x = (a + b) * Q x := by
      rw [hT, hQ]
      linear_combination -(a * b) * hmean
    have hU' : U x = (a + b) * T x - a * b * Q x := by
      rw [hU, hQ, hT]
      ring
    rw [hU', hT', hQ']
    ring
  let s (x : K) := T x / Q x
  have hs0 : s 0 = 0 := by simp [s, Q]
  have hfactor (x : K) : T x = Q x * s x := by
    by_cases hx : x = 0
    · subst x
      change M.third 0 = Q 0 * s 0
      simp [hs0]
    · exact (show Q x * (T x / Q x) = T x by
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ (M.second_pos x hx).ne']).symm
  have hsmul (a : ℝ) (x : K) : s (a • x) = a * s x := by
    have hQ : Q (a • x) = a ^ 2 * Q x := by
      simp only [Q, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    have hT : T (a • x) = a ^ 3 * T x := by
      simpa [T, Finset.prod_const, smul_eq_mul] using
        M.third.map_smul_univ (fun _ => a) (fun _ => x)
    change T (a • x) / Q (a • x) = a * (T x / Q x)
    rw [hQ, hT]
    by_cases ha : a = 0
    · simp [ha]
    by_cases hx : Q x = 0
    · simp [hx]
    field_simp
  let formPoly {n : ℕ} (F : MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => K) ℝ) (x y : K) : ℝ[X] :=
    ∑ A : Finset (Fin n),
      Polynomial.C (F (A.piecewise (fun _ => x) (fun _ => y))) * Polynomial.X ^ A.card
  have eval_formPoly {n : ℕ} (F : MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => K) ℝ)
      (x y : K) (t : ℝ) : (formPoly F x y).eval t = F (fun _ => t • x + y) := by
    rw [show (fun _ : Fin n => t • x + y) = (fun _ => t • x) + (fun _ => y) from rfl,
      F.map_add_univ]
    simp only [formPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun A _ => ?_
    have h : A.piecewise (fun _ => t • x) (fun _ => y) =
        A.piecewise (fun i => t • (A.piecewise (fun _ => x) (fun _ => y)) i)
            (A.piecewise (fun _ => x) (fun _ => y)) := by
      funext i
      by_cases hi : i ∈ A <;> simp [Finset.piecewise, hi]
    rw [h, F.map_piecewise_smul]
    simp [Finset.prod_const, smul_eq_mul, mul_comm]
  have degree_formPoly {n : ℕ} (F : MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => K) ℝ)
      (x y : K) : (formPoly F x y).natDegree ≤ n := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro A _
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by simpa using A.card_le_univ)
  have coeff_formPoly {n : ℕ} (F : MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => K) ℝ)
      (x y : K) : (formPoly F x y).coeff n = F (fun _ => x) := by
    simp only [formPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single Finset.univ]
    · simp
    · intro A _ hA
      have hne : A.card ≠ n := by
        intro h
        exact hA (A.card_eq_iff_eq_univ.mp (by simpa using h))
      simp [Ne.symm hne]
    · simp
  refine ⟨{ toFun := s, map_smul' := fun a x => hsmul a x, map_add' := ?_ }, hfactor⟩
  intro x y
  change s (x + y) = s x + s y
  by_cases hx : x = 0
  · simp [hx, hs0]
  by_cases hy : ∃ a : ℝ, y = a • x
  · obtain ⟨a, rfl⟩ := hy
    have h : x + a • x = (1 + a) • x := by simp [add_smul]
    simp [h, hsmul, add_mul]
  -- Restrict the identity to the line t • x + y. Its quadratic has no real root.
  have hxy (t : ℝ) : t • x + y ≠ 0 := by
    intro h
    exact hy ⟨-t, by simpa only [neg_smul] using eq_neg_of_add_eq_zero_right h⟩
  let q : ℝ[X] := Polynomial.C (Q x) * Polynomial.X ^ 2 +
    Polynomial.C (M.second x y + M.second y x) * Polynomial.X + Polynomial.C (Q y)
  let p := formPoly M.third x y
  let r := formPoly M.fourth x y
  have eval_q (t : ℝ) : q.eval t = Q (t • x + y) := by
    simp only [q, Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, map_add, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul]
    ring
  have hqc : q.coeff 2 = Q x := by simp [q]
  have hql : q.natDegree ≤ 2 := by
    refine Polynomial.natDegree_add_le_of_degree_le ?_ (by simp)
    refine Polynomial.natDegree_add_le_of_degree_le
      (Polynomial.natDegree_C_mul_X_pow_le _ _) ?_
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hqd : q.natDegree = 2 :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hql (hqc ▸ (M.second_pos x hx).ne')
  have hqpos (t : ℝ) : 0 < q.eval t := by
    rw [eval_q]
    exact M.second_pos _ (hxy t)
  have hq0 : q ≠ 0 := by
    intro h
    simpa [h] using hqpos 0
  have hqnu : ¬ IsUnit q := by
    rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hq0, hqd]
    decide
  have hqirr : Irreducible q := by
    refine (Polynomial.irreducible_iff_lt_natDegree_lt hq0 hqnu).2 ?_
    intro f _ hf hdiv
    have hf1 : f.natDegree = 1 := by
      rw [hqd, Finset.mem_Ioc] at hf
      omega
    obtain ⟨t, ht⟩ := Polynomial.exists_root_of_degree_eq_one
      ((Polynomial.degree_eq_iff_natDegree_eq_of_pos (n := 1) (by decide)).2 hf1)
    exact (hqpos t).ne' (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdiv ht)
  have hpoly : q * (r - q ^ 2) = p ^ 2 := by
    apply Polynomial.funext
    intro t
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, eval_q,
      p, r, eval_formPoly]
    exact hrec (t • x + y)
  have hdvd : q ∣ p ^ 2 := ⟨r - q ^ 2, hpoly.symm⟩
  obtain ⟨l, hl⟩ := hqirr.prime.dvd_of_dvd_pow hdvd
  -- The quotient is affine in t; its constant and linear coefficients are s y and s x.
  have hld : l.natDegree ≤ 1 := by
    by_cases h : l = 0
    · simp [h]
    have hp : p.natDegree ≤ 3 := degree_formPoly M.third x y
    rw [hl, Polynomial.natDegree_mul hq0 h, hqd] at hp
    omega
  have hls (t : ℝ) : l.eval t = s (t • x + y) := by
    have he : T (t • x + y) = q.eval t * l.eval t := by
      rw [← Polynomial.eval_mul, ← hl]
      exact (eval_formPoly M.third x y t).symm
    rw [eval_q, hfactor] at he
    exact (mul_left_cancel₀ (M.second_pos _ (hxy t)).ne' he).symm
  have hl0 : l.coeff 0 = s y := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hls, zero_smul, zero_add]
  have hl1 : l.coeff 1 = s x := by
    have he : T x = Q x * l.coeff 1 := by
      calc
        T x = p.coeff 3 := (coeff_formPoly M.third x y).symm
        _ = (q * l).coeff (2 + 1) := by rw [hl]
        _ = Q x * l.coeff 1 := by
          rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hqd.le hld, hqc]
    rw [hfactor] at he
    exact (mul_left_cancel₀ (M.second_pos x hx).ne' he).symm
  have hsum := hls 1
  rw [one_smul] at hsum
  rw [← hsum, Polynomial.eq_X_add_C_of_natDegree_le_one hld]
  simp [hl1, hl0]

/-- Eliminate the two spectral values using the centered moments to reduce the line test to
a square-root inequality. -/
theorem lorentz_model_from_moments_of_zero_mem_1 {E : Type} [AddCommGroup E] [Module ℝ E]
    {C : Set E} {u : E} (hzero : 0 ∈ C)
    (M : TwoPointMoments C u) (s : LinearMap.ker M.mean →ₗ[ℝ] ℝ)
    (hs : ∀ x : LinearMap.ker M.mean, M.third (fun _ => x) = M.second x x * s x)
    (x : LinearMap.ker M.mean) (t : ℝ) :
    t • u + (x : E) ∈ C ↔
      Real.sqrt (M.second x x + (s x)^2 / 4) ≤ t + s x / 2 := by
  obtain ⟨a, b, w, hab, hmean, hsecond, hthird, _hfourth⟩ := M.moment_law x
  have hq : M.second x x = -a * b := by
    rw [hsecond]
    have hid : w * a ^ 2 + (1 - w) * b ^ 2 + a * b =
        (a + b) * (w * a + (1 - w) * b) := by ring
    rw [hmean] at hid
    linarith
  have hthird_id : w * a ^ 3 + (1 - w) * b ^ 3 =
      (w * a ^ 2 + (1 - w) * b ^ 2) * (a + b) := by
    have hid : w * a ^ 3 + (1 - w) * b ^ 3 -
        (w * a ^ 2 + (1 - w) * b ^ 2) * (a + b) =
        -a * b * (w * a + (1 - w) * b) := by ring
    rw [hmean] at hid
    linarith
  have hqrel : M.second x x * s x = M.second x x * (a + b) := by
    calc
      M.second x x * s x = M.third (fun _ => x) := (hs x).symm
      _ = w * a ^ 3 + (1 - w) * b ^ 3 := hthird
      _ = (w * a ^ 2 + (1 - w) * b ^ 2) * (a + b) := hthird_id
      _ = M.second x x * (a + b) := by rw [← hsecond]
  by_cases hx : x = 0
  · subst x
    have hs0 : s 0 = 0 := map_zero s
    have hzero_mem : 0 • u + ((0 : LinearMap.ker M.mean) : E) ∈ C := by
      simpa using hzero
    have hab_nonneg : 0 ≤ a ∧ 0 ≤ b := by
      simpa using (hab 0).mp (by simpa using hzero_mem)
    have habprod : a * b = 0 := by simpa using hq
    have hconstraints : (0 ≤ t + a ∧ 0 ≤ t + b) ↔ 0 ≤ t := by
      constructor
      · intro h
        rcases mul_eq_zero.mp habprod with ha | hb
        · simpa [ha] using h.1
        · simpa [hb] using h.2
      · intro ht
        exact ⟨by nlinarith [hab_nonneg.1], by nlinarith [hab_nonneg.2]⟩
    have hroot : (Real.sqrt (M.second 0 0 + (s 0) ^ 2 / 4) ≤ t + s 0 / 2) ↔
        0 ≤ t := by simp [hs0]
    exact (hab t).trans (hconstraints.trans hroot.symm)
  · have hqpos : 0 < M.second x x := M.second_pos x hx
    have hsab : s x = a + b := by
      exact mul_left_cancel₀ (ne_of_gt hqpos) hqrel
    have hpoly : (t + s x / 2) ^ 2 -
        (M.second x x + (s x) ^ 2 / 4) = (t + a) * (t + b) := by
      rw [hsab, hq]
      ring
    have hroot : (Real.sqrt (M.second x x + (s x) ^ 2 / 4) ≤ t + s x / 2) ↔
        (0 ≤ t + s x / 2 ∧ 0 ≤ (t + a) * (t + b)) := by
      rw [Real.sqrt_le_iff]
      constructor
      · rintro ⟨hy, hsquare⟩
        exact ⟨hy, by linarith [hpoly, hsquare]⟩
      · rintro ⟨hy, hprod⟩
        exact ⟨hy, by linarith [hpoly, hprod]⟩
    have hfactor : (0 ≤ t + a ∧ 0 ≤ t + b) ↔
        (0 ≤ t + s x / 2 ∧ 0 ≤ (t + a) * (t + b)) := by
      constructor
      · rintro ⟨ha, hb⟩
        exact ⟨by rw [hsab]; nlinarith, mul_nonneg ha hb⟩
      · rintro ⟨hsum, hprod⟩
        rcases (mul_nonneg_iff.mp hprod) with hboth | hboth
        · exact hboth
        · rcases hboth with ⟨ha, hb⟩
          constructor <;> nlinarith [hsab]
    exact (hab t).trans (hfactor.trans hroot.symm)

/-- Diagonalize the positive symmetric form obtained by adding the square of the spectral sum. -/
theorem lorentz_model_from_moments_of_zero_mem_2 {E : Type} [AddCommGroup E]
    [Module ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} {u : E} (M : TwoPointMoments C u)
    (s : LinearMap.ker M.mean →ₗ[ℝ] ℝ) :
    ∃ d : ℕ, ∃ e : LinearMap.ker M.mean ≃ₗ[ℝ] Vec d,
      ∀ x, ‖e x‖ = Real.sqrt (M.second x x + (s x)^2 / 4) := by
  classical
  let W := LinearMap.ker M.mean
  let q : W → W → ℝ := fun x y => M.second x y + s x * s y / 4
  let witness : {p : Σ d : ℕ, W ≃ₗ[ℝ] (Vec d) //
      ∀ x, ‖p.2 x‖ = Real.sqrt (M.second x x + (s x)^2 / 4)} := by
    letI : InnerProductSpace.Core ℝ W := {
      inner := q
      conj_inner_symm := by
        intro x y
        change star (q y x) = q x y
        simp only [star_trivial]
        dsimp [q]
        rw [M.second_symm y x]
        ring
      re_inner_nonneg := by
        intro x
        change 0 ≤ q x x
        by_cases hx : x = 0
        · subst x
          simp [q]
        · have hp := M.second_pos x hx
          have hs : 0 ≤ s x * s x / 4 := div_nonneg (mul_self_nonneg _) (by norm_num)
          dsimp [q]
          linarith
      add_left := by
        intro x y z
        dsimp [q]
        rw [M.second.add_left, map_add]
        ring
      smul_left := by
        intro x y r
        change q (r • x) y = star r * q x y
        rw [show star r = r by simp]
        dsimp [q]
        rw [M.second.smul_left, map_smul]
        ring
      definite := by
        intro x hx
        by_contra hne
        have hp := M.second_pos x hne
        have hs : 0 ≤ s x * s x / 4 := div_nonneg (mul_self_nonneg _) (by norm_num)
        dsimp [q] at hx
        linarith
    }
    letI : NormedAddCommGroup W := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ) (F := W)
    letI : InnerProductSpace ℝ W :=
      InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ W)
    let d := Module.finrank ℝ W
    let b := stdOrthonormalBasis ℝ W
    refine ⟨⟨d, b.repr.toLinearEquiv⟩, ?_⟩
    intro x
    change ‖b.repr x‖ = Real.sqrt (M.second x x + (s x)^2 / 4)
    rw [b.repr.norm_map, InnerProductSpace.Core.norm_eq_sqrt_re_inner]
    change Real.sqrt (q x x) = Real.sqrt (M.second x x + (s x)^2 / 4)
    congr 1
    dsimp [q]
    ring
  exact ⟨witness.1.1, witness.1.2, witness.2⟩

/-- Split off the normalized mean and shear its coordinate by half the spectral sum. -/
theorem lorentz_model_from_moments_of_zero_mem_3 {E : Type} [AddCommGroup E] [Module ℝ E]
    (m : E →ₗ[ℝ] ℝ) (u : E) (hu : m u = 1)
    (s : LinearMap.ker m →ₗ[ℝ] ℝ) {d : ℕ} (e : LinearMap.ker m ≃ₗ[ℝ] Vec d) :
    ∃ T : E ≃ₗ[ℝ] ℝ × Vec d,
      ∀ (t : ℝ) (x : LinearMap.ker m), T (t • u + (x : E)) = (t + s x / 2, e x) := by
  let q : E →ₗ[ℝ] LinearMap.ker m :=
    { toFun := fun y => ⟨y - m y • u, by
        change m (y - m y • u) = 0
        simp [hu]⟩
      map_add' := by
        intro y z
        apply Subtype.ext
        change y + z - m (y + z) • u = (y - m y • u) + (z - m z • u)
        rw [map_add, add_smul]
        abel
      map_smul' := by
        intro a y
        apply Subtype.ext
        simp [map_smul, smul_sub, smul_smul] }
  let D : E ≃ₗ[ℝ] (ℝ × LinearMap.ker m) :=
    { toFun := fun y => (m y, q y)
      invFun := fun p => p.1 • u + (p.2 : E)
      left_inv := by
        intro y
        simp [q]
      right_inv := by
        rintro ⟨a, x⟩
        apply Prod.ext
        · simp [hu]
        · apply Subtype.ext
          simp [q, hu]
      map_add' := by
        intro y z
        simp [q, map_add]
      map_smul' := by
        intro a y
        simp [q, map_smul] }
  let H : (ℝ × LinearMap.ker m) ≃ₗ[ℝ] (ℝ × Vec d) :=
    { toFun := fun p => (p.1 + s p.2 / 2, e p.2)
      invFun := fun p => (p.1 - s (e.symm p.2) / 2, e.symm p.2)
      left_inv := by
        rintro ⟨a, x⟩
        simp
      right_inv := by
        rintro ⟨a, z⟩
        simp
      map_add' := by
        rintro ⟨a, x⟩ ⟨b, y⟩
        simp only [Prod.mk_add_mk, map_add]
        congr 1; ring
      map_smul' := by
        rintro c ⟨a, x⟩
        simp only [Prod.smul_mk, map_smul, RingHom.id_apply]
        congr 1; ring }
  refine ⟨D.trans H, ?_⟩
  intro t x
  have hm : m (t • u + (x : E)) = t := by
        simp [hu]
  have hq : q (t • u + (x : E)) = x := by
    apply Subtype.ext
    change t • u + (x : E) - m (t • u + (x : E)) • u = (x : E)
    rw [hm]
    simp
  simp [H, D, hm, hq]

/-- Rank-two reduction. The second and third
moment laws and mean zero give ab = −Q and T = Q(a+b). For x ≠ 0 cancel
the positive Q to recover a+b = s(x). For x = 0, membership of zero gives
a,b ≥ 0 and ab = 0, so the line test reduces to t ≥ 0 even if one
coefficient is strictly positive. Thus the cone test in t u + x is
t + s(x)/2 ≥ √(Q(x) + s(x)^2/4). An orthonormal basis for the positive
bilinear form M.second + (s ⊗ s)/4 gives the spatial coordinates. -/
theorem lorentz_model_from_moments_of_zero_mem
    {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} {u : E} (hzero : 0 ∈ C)
    (M : TwoPointMoments C u) (s : LinearMap.ker M.mean →ₗ[ℝ] ℝ)
    (hs : ∀ x : LinearMap.ker M.mean, M.third (fun _ => x) = M.second x x * s x) :
    Nonempty (LorentzModel C u) := by
  obtain ⟨d, e, he⟩ := lorentz_model_from_moments_of_zero_mem_2 M s
  obtain ⟨T, hT⟩ := lorentz_model_from_moments_of_zero_mem_3 M.mean u M.mean_unit s e
  refine ⟨⟨d, T, ?_, ?_⟩⟩
  · simpa using hT 1 0
  · intro y
    let x : LinearMap.ker M.mean := ⟨y - M.mean y • u, by
      rw [LinearMap.mem_ker, map_sub, map_smul, M.mean_unit]
      simp⟩
    have hy : M.mean y • u + (x : E) = y := by dsimp [x]; abel
    have hLine := lorentz_model_from_moments_of_zero_mem_1 hzero M s hs x (M.mean y)
    have hCoord := hT (M.mean y) x
    rw [hy] at hLine hCoord
    rw [hCoord, he]
    exact hLine

/-- Van de Wetering Proposition 25 for the
rank-two corners used here. The corner frame rescalings give the two-point
restriction of the characteristic function and hence a Lorentz model. -/
theorem rank_two_corner_lorentz
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} {u : E} (hC : ProperCone C u) (hS : RankTwoSpectra C u) :
    Nonempty (LorentzModel C u) := by
  obtain ⟨hval, hsmooth, hvar⟩ := cone_laplace_derivatives hC
  obtain ⟨M⟩ := two_point_moments hC hS hval hsmooth hvar (cone_laplace_on_frame (C := C))
  obtain ⟨s, hs⟩ := centered_spectral_sum_is_linear M
  exact lorentz_model_from_moments_of_zero_mem hC.zero_mem M s hs

end TwoCopies.Selectors.Reconstruction
