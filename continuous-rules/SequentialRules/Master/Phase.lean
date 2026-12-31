module

public import SequentialRules.Master.Generator
public import SequentialRules.Master.Coordinates
public import SequentialRules.Lib.Geometry
public import SequentialRules.Split.Adjacency.FrameAdjacency


@[expose] public section

noncomputable section
open scoped BigOperators
open EuclideanJordan
namespace SequentialRules.Master

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem complex_frame_basis {n : ℕ} (M : ComplexModel J n) (F : JordanFrame J n) :
    ∃ U : Matrix.unitaryGroup (Fin n) ℂ, BasisRep M F U := by
  classical
  let P (i : Fin n) := M.map (F.p i)
  have hspan (i : Fin n) {x : J} (hx : F.p i * x = x) : x ∈ ℝ ∙ F.p i := by
    rw [← frameBlockRaw_self_eq_span F i]
    simp [frameBlockRaw, blockCoef, hx]
  have hHerm (i : Fin n) : (P i).conjTranspose = P i :=
    Matrix.ext ((M.range (P i)).mp ⟨F.p i, rfl⟩)
  have half_add_self (A : Matrix (Fin n) (Fin n) ℂ) : (1/2 : ℝ) • (A + A) = A := by
    rw [← two_smul ℝ, smul_smul]
    norm_num
  have hidem (i : Fin n) : P i * P i = P i := by
    have h := M.product (F.p i) (F.p i)
    rw [F.orthIdem.idem i] at h
    change P i = (1/2 : ℝ) • (P i * P i + P i * P i) at h
    simpa only [half_add_self] using h.symm
  -- Each projection supplies one nonzero column, which we normalize.
  have hcols (i : Fin n) : ∃ j : Fin n, (P i).col j ≠ 0 := by
    by_contra! h
    have hz : P i = 0 := Matrix.ext fun k j => congrFun (h j) k
    exact (F.primitive i).ne_zero (M.injective (hz.trans M.map.map_zero.symm))
  choose c hc using hcols
  let w (i : Fin n) : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 ((P i).col (c i))
  let v (i : Fin n) := ‖w i‖⁻¹ • (P i).col (c i)
  have hvnorm (i : Fin n) : ‖(WithLp.toLp 2 (v i) : EuclideanSpace ℂ (Fin n))‖ = 1 := by
    change ‖‖w i‖⁻¹ • w i‖ = 1
    exact norm_smul_inv_norm (𝕜 := ℝ) (by simpa only [w, Ne, WithLp.toLp_eq_zero] using hc i)
  have hv (i : Fin n) : (P i).mulVec (v i) = v i := by
    dsimp only [v]
    rw [Matrix.mulVec_smul, ← Matrix.mulVec_single_one (P i) (c i), Matrix.mulVec_mulVec, hidem]
  have hdot (i : Fin n) : dotProduct (star (v i)) (v i) = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp]
    simp [inner_self_eq_norm_sq_to_K, hvnorm]
  let R (i : Fin n) := Matrix.vecMulVec (v i) (star (v i))
  -- The rank-one projection onto the chosen column lies in the atom's Peirce-one space.
  have hrank (i : Fin n) : P i = R i := by
    have hRstar : (R i).conjTranspose = R i := by simp [R]
    have hPR : P i * R i = R i := by simp only [R, Matrix.mul_vecMulVec, hv]
    have hRP : R i * P i = R i := by
      simpa only [Matrix.conjTranspose_mul, hRstar, hHerm] using
        congrArg Matrix.conjTranspose hPR
    obtain ⟨x, hx⟩ := (M.range (R i)).mpr (fun k l => congrFun (congrFun hRstar k) l)
    have hfix : F.p i * x = x := by
      apply M.injective
      rw [M.product, hx]
      change (1/2 : ℝ) • (P i * R i + R i * P i) = R i
      rw [hPR, hRP, half_add_self]
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hspan i hfix)
    have heq : R i = t • P i := by rw [← hx, ← ht, map_smul]
    have hRv : (R i).mulVec (v i) = v i := by simp [R, Matrix.vecMulVec_mulVec, hdot]
    rw [heq, Matrix.smul_mulVec, hv] at hRv
    have hv0 : v i ≠ 0 := by
      intro h
      simpa [h] using hvnorm i
    have ht1 : t = 1 := smul_left_injective ℝ hv0 (by simpa only [one_smul] using hRv)
    simpa only [ht1, one_smul] using heq.symm
  let U : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun k i => v i k
  have hsum : ∑ i, P i = 1 := by
    change ∑ i, M.map (F.p i) = 1
    rw [← map_sum, F.complete]
    exact Matrix.ext fun k l => by simpa only [Matrix.one_apply] using M.unit k l
  have hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    change U * U.conjTranspose = 1
    rw [← hsum]
    simp only [hrank]
    apply Matrix.ext
    intro k l
    rw [Matrix.mul_apply, Matrix.sum_apply]
    rfl
  refine ⟨⟨U, hU⟩, ?_⟩
  intro i
  change P i = U * coordDiag i * U.conjTranspose
  have hdiag : (coordDiag i : Matrix (Fin n) (Fin n) ℂ) = Matrix.single i i 1 :=
    Matrix.ext fun k l => by simp only [coordDiag, Matrix.single_apply, eq_comm (a := i)]
  rw [hrank, hdiag]
  apply Matrix.ext
  intro k l
  rw [Matrix.mul_apply, Fintype.sum_eq_single i]
  · rw [Matrix.mul_single_apply_same, mul_one]
    rfl
  · intro j hj
    simp [hj]

theorem complex_coordinate_generator {n : ℕ} (M : ComplexModel J n) (F : JordanFrame J n)
    (hn : 3 ≤ n) (U : Matrix.unitaryGroup (Fin n) ℂ) (hU : BasisRep M F U)
    (D : (Fin n → ℝ) →L[ℝ] (J →L[ℝ] J)) (hD : FrameDifferential F D) :
    ∃ t : ℝ, ∀ r i j x, i ≠ j → x ∈ Block F i j →
      M.map (D r x) = adjointAction (U : Matrix (Fin n) (Fin n) ℂ)
        ((r i - r j) • coordSlot star i j
          (Complex.I * t *
            (adjointAction (U : Matrix (Fin n) (Fin n) ℂ).conjTranspose (M.map x)) i j)) := by
  classical
  let u : Matrix (Fin n) (Fin n) ℂ := U
  have hu : u * u.conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  have hu' : u.conjTranspose * u = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  let B : J →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    (LinearMap.mulRight ℝ u).comp ((LinearMap.mulLeft ℝ u.conjTranspose).comp M.map)
  have B_apply (x : J) : B x = u.conjTranspose * M.map x * u := rfl
  have cancel_conj (a b A : Matrix (Fin n) (Fin n) ℂ) (h : a * b = 1) :
      a * (b * A * a) * b = A := by
    rw [← Matrix.mul_assoc a (b * A) a, ← Matrix.mul_assoc a b A, h,
      Matrix.one_mul, Matrix.mul_assoc, h, Matrix.mul_one]
  have from_B (x : J) : adjointAction u (B x) = M.map x := by
    rw [B_apply, adjointAction, cancel_conj _ _ _ hu]
  have B_inj : Function.Injective B := by
    intro x y hxy
    apply M.injective
    simpa only [from_B] using congrArg (adjointAction u) hxy
  have B_frame (i : Fin n) : B (F.p i) = coordDiag i := by
    have hi : M.map (F.p i) = adjointAction u (coordDiag i) := hU i
    rw [B_apply, hi, adjointAction, cancel_conj _ _ _ hu']
  have conj_mul (A C : Matrix (Fin n) (Fin n) ℂ) :
      (u.conjTranspose * A * u) * (u.conjTranspose * C * u) =
        u.conjTranspose * (A * C) * u := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc u u.conjTranspose (C * u), hu, Matrix.one_mul]
  have raw_eq (A C : Matrix (Fin n) (Fin n) ℂ) : rawMatMul (· * ·) A C = A * C := rfl
  have B_mul (x y : J) :
      B (x * y) = (1/2 : ℝ) • (B x * B y + B y * B x) := by
    simp only [B_apply, M.product, raw_eq, smul_mul_assoc, mul_smul_comm, mul_add,
      add_mul, conj_mul]
  have B_herm (x : J) : (B x).IsHermitian := by
    have hx : (M.map x).IsHermitian := Matrix.IsHermitian.ext ((M.range _).mp ⟨x, rfl⟩)
    simp [Matrix.IsHermitian, B_apply, Matrix.conjTranspose_mul, hx.eq, Matrix.mul_assoc]
  -- Both embeddings have the same finite dimension, and B still lands in the Hermitian range.
  have ranges_eq : LinearMap.range B = LinearMap.range M.map := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact (M.range (B x)).mpr (B_herm x).apply
    · rw [LinearMap.finrank_range_of_inj B_inj, LinearMap.finrank_range_of_inj M.injective]
  have B_range (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.IsHermitian) : ∃ x, B x = X := by
    change X ∈ LinearMap.range B
    rw [ranges_eq]
    exact (M.range X).mpr hX.apply
  obtain ⟨γ, himag, _, hgen⟩ := frame_generator F (.inr hn) B B_inj B_frame B_mul
    B_herm B_range D hD
  have hre : γ.re = 0 := by
    have h := congrArg Complex.re himag
    change γ.re = -γ.re at h
    linarith
  have hγ : γ = Complex.I * (γ.im : ℂ) := by
    apply Complex.ext <;> simp [hre]
  refine ⟨γ.im, ?_⟩
  intro r i j x hij hx
  have hcoord := hgen r i j x hij hx
  rw [hγ] at hcoord
  simpa only [adjointAction, Matrix.conjTranspose_conjTranspose, B_apply] using
    (from_B (D r x)).symm.trans (congrArg (adjointAction u) hcoord)

theorem complex_generator_phase {n : ℕ} (M : ComplexModel J n) (F : JordanFrame J n)
    (U : Matrix.unitaryGroup (Fin n) ℂ) (hU : BasisRep M F U)
    (D : (Fin n → ℝ) →L[ℝ] (J →L[ℝ] J)) (hD : FrameDifferential F D) (t : ℝ)
    (hCoord : ∀ r i j x, i ≠ j → x ∈ Block F i j →
      M.map (D r x) = adjointAction (U : Matrix (Fin n) (Fin n) ℂ)
        ((r i - r j) • coordSlot star i j
          (Complex.I * t *
            (adjointAction (U : Matrix (Fin n) (Fin n) ℂ).conjTranspose (M.map x)) i j)))
    (r : Fin n → ℝ) (hr : ∀ i, r i ≤ 0) (x : J) :
    M.map ((NormedSpace.exp (D r)) x) = adjointAction (phaseUnit M t (twistElt F r)) (M.map x) := by
  classical
  -- Work in the basis in which the frame is diagonal.
  let u : Matrix (Fin n) (Fin n) ℂ := U
  have hu : u * u.conjTranspose = 1 := Unitary.coe_mul_star_self U
  have hu' : u.conjTranspose * u = 1 := Unitary.coe_star_mul_self U
  let C (v : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    (LinearMap.mulRight ℝ v.conjTranspose).comp (LinearMap.mulLeft ℝ v)
  have hC (v z : Matrix (Fin n) (Fin n) ℂ) : C v z = adjointAction v z := rfl
  have hComp (v w z : Matrix (Fin n) (Fin n) ℂ) : C v (C w z) = C (v * w) z := by
    simp only [hC, adjointAction, Matrix.conjTranspose_mul, mul_assoc]
  have hOne (z : Matrix (Fin n) (Fin n) ℂ) : C 1 z = z := by simp [hC, adjointAction]
  let B : J →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ := (C u.conjTranspose).comp M.map
  have hBack (y : J) : C u (B y) = M.map y := by
    change C u (C u.conjTranspose (M.map y)) = _
    rw [hComp, hu, hOne]
  have hAtom (i : Fin n) : B (F.p i) = coordDiag i := by
    change C u.conjTranspose (M.map (F.p i)) = _
    rw [show M.map (F.p i) = C u (coordDiag i) from hU i, hComp, hu', hOne]
  have hDiag (i : Fin n) : (coordDiag i : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.diagonal (fun k => if k = i then 1 else 0) := by
    ext k l
    by_cases h : k = l
    · subst l
      simp [coordDiag]
    · simp only [Matrix.diagonal_apply_ne _ h, coordDiag, ite_eq_right_iff]
      exact fun he => (h (he.1.trans he.2.symm)).elim
  have hMul (Y Z : Matrix (Fin n) (Fin n) ℂ) :
      C u.conjTranspose (Y * Z) = C u.conjTranspose Y * C u.conjTranspose Z := by
    simp only [hC, adjointAction, Matrix.conjTranspose_conjTranspose]
    calc
      u.conjTranspose * (Y * Z) * u = u.conjTranspose * Y * (u * u.conjTranspose) * Z * u := by
        rw [hu, mul_one]
        simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  have hProd (y z : J) : B (y * z) = (1/2 : ℝ) • (B y * B z + B z * B y) := by
    change C u.conjTranspose (M.map (y * z)) = _
    rw [M.product]
    change C u.conjTranspose ((1/2 : ℝ) • (M.map y * M.map z + M.map z * M.map y)) = _
    rw [map_smul, map_add, hMul, hMul]
    rfl
  have hAbsent (y : J) (i k l : Fin n) (hk : k ≠ i) (hl : l ≠ i)
      (hy : F.p i * y = (1/2 : ℝ) • y) : B y k l = 0 := by
    have hh := congrArg (fun Z : Matrix (Fin n) (Fin n) ℂ => Z k l) (hProd (F.p i) y)
    rw [hy, map_smul, hAtom, hDiag] at hh
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      if_neg hk, if_neg hl, zero_mul, mul_zero, add_zero, smul_zero] at hh
    exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
  have hSlot (i j : Fin n) (y : J) (hij : i ≠ j) (hy : y ∈ Block F i j) :
      B (D r y) = (r i - r j) • coordSlot star i j (Complex.I * t * B y i j) := by
    change C u.conjTranspose (M.map (D r y)) = _
    rw [hCoord r i j y hij hy, ← hC u, hComp, hu', hOne]
    rfl
  let c (k l : Fin n) : ℂ := (↑(r k - r l) : ℂ) * (Complex.I * t)
  have hGen (k l : Fin n) (y : J) : B (D r y) k l = c k l * B y k l := by
    have hspan : y ∈ Submodule.span ℝ ({z | ∃ i, z = F.p i} ∪
        {z | ∃ i j, i ≠ j ∧ z ∈ Block F i j}) := by
      rw [SequentialRules.frame_peirce_span F]
      trivial
    induction hspan using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨i, rfl⟩ | ⟨i, j, hij, hy⟩
      · rw [hD.2.1 r i, map_zero, hAtom]
        by_cases hkl : k = i ∧ l = i
        · obtain ⟨rfl, rfl⟩ := hkl
          simp [c]
        · simp [coordDiag, hkl]
      · have hEntry (s t' : Fin n) (hst : s ≠ t') (hy' : y ∈ Block F s t') :
            B (D r y) s t' = c s t' * B y s t' := by
          rw [hSlot s t' y hst hy']
          simp [coordSlot, c, Matrix.smul_apply, Complex.real_smul, mul_assoc]
        by_cases hkl : k = i ∧ l = j
        · obtain ⟨rfl, rfl⟩ := hkl
          exact hEntry _ _ hij hy
        by_cases hlk : k = j ∧ l = i
        · obtain ⟨rfl, rfl⟩ := hlk
          exact hEntry _ _ hij.symm ⟨hy.2, hy.1⟩
        have hz : B y k l = 0 := by
          by_cases hi : k = i ∨ l = i
          · have hkj : k ≠ j := fun he => hi.elim (fun h => hij (h.symm.trans he))
                (fun h => hlk ⟨he, h⟩)
            have hlj : l ≠ j := fun he => hi.elim (fun h => hkl ⟨h, he⟩)
                (fun h => hij (h.symm.trans he))
            exact hAbsent y j k l hkj hlj hy.2
          · exact hAbsent y i k l (fun h => hi (Or.inl h)) (fun h => hi (Or.inr h)) hy.1
        rw [hSlot i j y hij hy, hz]
        simp [coordSlot, hkl, hlk, Matrix.smul_apply]
    | zero => simp
    | add y z _ _ hy hz =>
      simp only [map_add, Matrix.add_apply, hy, hz, mul_add]
    | smul s y _ hy =>
      simp only [map_smul, Matrix.smul_apply, hy, mul_smul_comm]
  -- Applying an entry functional to the exponential series exponentiates its scalar generator.
  have hExp (k l : Fin n) : B ((NormedSpace.exp (D r)) x) k l = Complex.exp (c k l) * B x k l := by
    let e : J →L[ℝ] ℂ := ((Matrix.entryLinearMap ℝ ℂ k l).comp B).toContinuousLinearMap
    let E := e.comp (ContinuousLinearMap.apply ℝ J x)
    have he (T : J →L[ℝ] J) : E T = B (T x) k l := rfl
    have hp (m : ℕ) : E ((D r)^m) = (c k l)^m * B x k l := by
      rw [he]
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ' (D r), ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          hGen, ih, pow_succ' (c k l)]
        exact (mul_assoc (c k l) _ _).symm
    have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (D r)).mapL E
    simp only [map_smul, hp] at hs
    have hs' := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (c k l)).mul_right (B x k l)
    simp only [smul_mul_assoc, ← Complex.exp_eq_exp_ℂ] at hs'
    simpa only [he] using hs.unique hs'
  -- Compute the functional calculus in the frame F rather than the chosen resolution.
  let a := twistElt F r
  let d (i : Fin n) := Real.exp (r i)
  -- The effect parameters give reciprocal coefficients at least one.
  have hd (i : Fin n) : 0 < d i := by
    change 0 < Real.exp (r i)
    rw [show Real.exp (r i) = (Real.exp (-r i))⁻¹ by rw [Real.exp_neg, inv_inv]]
    exact inv_pos.mpr (zero_lt_one.trans_le (Real.one_le_exp (neg_nonneg.mpr (hr i))))
  let S := resolve a
  have hEig {m : ℕ} (G : JordanFrame J m) (lam : Fin m → ℝ)
      (h : a = ∑ i, lam i • G.p i) (i : Fin m) : a * G.p i = lam i • G.p i := by
    nth_rw 1 [h]
    rw [Finset.sum_mul, Finset.sum_eq_single i]
    · rw [smul_mul_assoc, G.orthIdem.idem i]
    · intro j _ hji
      rw [smul_mul_assoc, G.orthIdem.orth j i hji, smul_zero]
    · simp
  -- Left multiplication by a is self-adjoint, so unequal eigenvalues pair to zero.
  have hCfc (f : ℝ → ℝ) : cfc f a = ∑ i, f (d i) • F.p i := by
    have hPair {m : ℕ} (G : JordanFrame J m) (lam : Fin m → ℝ)
        (h : a = ∑ i, lam i • G.p i) (y : J) (v : ℝ) (hy : a * y = v • y) :
        inner ℝ (∑ i, f (lam i) • G.p i) y = f v * inner ℝ (1 : J) y := by
      rw [← G.complete]
      simp only [sum_inner, real_inner_smul_left, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : lam i = v
      · rw [hi]
      · have hh := EuclideanJordanAlgebra.inner_assoc a (G.p i) y
        rw [hEig G lam h i, hy, real_inner_smul_left, real_inner_smul_right] at hh
        have hzero : (lam i - v) * inner ℝ (G.p i) y = 0 := by
          rw [sub_mul, hh, sub_self]
        rw [(mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hi), mul_zero, mul_zero]
    let w := cfc f a - ∑ i, f (d i) • F.p i
    have hw (y : J) (v : ℝ) (hy : a * y = v • y) : inner ℝ w y = 0 := by
      change inner ℝ ((∑ i, f (S.eigenvalue i) • S.frame.p i) - ∑ i, f (d i) • F.p i) y = 0
      rw [inner_sub_left, hPair S.frame S.eigenvalue S.equation y v hy,
        hPair F d rfl y v hy, sub_self]
    have hS (i : Fin S.n) : inner ℝ w (S.frame.p i) = 0 :=
      hw _ _ (hEig S.frame S.eigenvalue S.equation i)
    have hF (i : Fin n) : inner ℝ w (F.p i) = 0 := hw _ _ (hEig F d rfl i)
    apply sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp ?_)
    change inner ℝ w ((∑ i, f (S.eigenvalue i) • S.frame.p i) - ∑ i, f (d i) • F.p i) = 0
    simp only [inner_sub_right, inner_sum, real_inner_smul_right, hS, hF,
      mul_zero, Finset.sum_const_zero, sub_self]
  have hSpectral (g : Fin n → ℝ) :
      B (∑ i, g i • F.p i) = Matrix.diagonal (fun i => (g i : ℂ)) := by
    rw [map_sum]
    simp_rw [map_smul, hAtom, hDiag]
    ext k l
    by_cases hkl : k = l
    · subst l
      simp [Matrix.sum_apply, Matrix.smul_apply, smul_ite, Complex.real_smul]
    · simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ hkl]
  let q (i : Fin n) : ℂ := (↑(t * r i) : ℂ) * Complex.I
  let v := Matrix.diagonal (fun i => Complex.exp (q i))
  have hPhase : C u.conjTranspose (phaseUnit M t a) = v := by
    have hsupp : support a = 1 := by simp only [support, hCfc, hd, if_true, one_smul, F.complete]
    have hlog (i : Fin n) : Real.log (d i) = r i := Real.log_exp _
    have hCMul (Z : Matrix (Fin n) (Fin n) ℂ) :
        C u.conjTranspose (Complex.I • Z) = Complex.I • C u.conjTranspose Z := by
      simp only [hC, adjointAction, Matrix.mul_smul, Matrix.smul_mul]
    rw [phaseUnit, hsupp, sub_self, map_zero, zero_add, map_add, hCMul]
    change B (cfc _ a) + Complex.I • B (cfc _ a) = v
    simp only [hCfc, hd, if_true, hlog, hSpectral]
    ext k l
    by_cases hkl : k = l
    · subst l
      simp only [v, q, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
        Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin, smul_eq_mul]
      rw [mul_comm Complex.I]
    · simp only [v, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ hkl,
        smul_zero, add_zero]
  have hWeight (k l : Fin n) :
      Complex.exp (q k) * star (Complex.exp (q l)) = Complex.exp (c k l) := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [q, c, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_mul, Complex.ofReal_sub]
    ring
  have hBexp : B ((NormedSpace.exp (D r)) x) = C v (B x) := by
    ext k l
    rw [hExp, hC, adjointAction]
    simp only [v, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Pi.star_apply]
    rw [mul_right_comm (Complex.exp (q k)), hWeight]
  have hPhaseBack : phaseUnit M t a = C u v := by
    calc
      _ = C u (C u.conjTranspose (phaseUnit M t a)) := by rw [hComp, hu, hOne]
      _ = _ := congrArg (C u) hPhase
  change M.map ((NormedSpace.exp (D r)) x) = C (phaseUnit M t a) (M.map x)
  rw [← hBack ((NormedSpace.exp (D r)) x), hBexp, hPhaseBack, hC u v, adjointAction, ← hBack x]
  rw [hComp, hComp, mul_assoc (u * v), hu', mul_one]

theorem phase_to_twist {n : ℕ} (M : ComplexModel J n) (P : SequentialProduct J)
    (a : J) (ha : IsEffect a) (hi : StrictPositive a) (t : ℝ)
    (hθ : ∀ x, M.map (theta P a x) = adjointAction (phaseUnit M t a) (M.map x))
    (b : J) (hb : IsEffect b) :
    M.map (P.sp a b) = adjointAction (twistFactor M t a) (M.map b) := by
  classical
  have model_mul (x y : J) : M.map (x * y) =
      (1/2 : ℝ) • (M.map x * M.map y + M.map y * M.map x) := M.product x y
  have herm (x : J) : (M.map x).conjTranspose = M.map x := by
    ext i j
    exact (M.range (M.map x)).mp ⟨x, rfl⟩ i j
  have q_action (x y : J) : M.map (Q x y) = adjointAction (M.map x) (M.map y) := by
    simp only [Q, adjointAction, herm, map_sub, map_smul, model_mul]
    simp only [smul_add, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    module
  have action_mul (u v w : Matrix (Fin n) (Fin n) ℂ) :
      adjointAction u (adjointAction v w) = adjointAction (u * v) w := by
    simp only [adjointAction, Matrix.conjTranspose_mul, mul_assoc]
  let R := resolve a
  let E (i : Fin R.n) := M.map (R.frame.p i)
  have E_idem (i : Fin R.n) : E i * E i = E i := by
    have h := model_mul (R.frame.p i) (R.frame.p i)
    rw [R.frame.orthIdem.idem i] at h
    change E i = (1/2 : ℝ) • (E i * E i + E i * E i) at h
    norm_num [← two_smul ℝ, smul_smul] at h
    exact h.symm
  have E_orth (i j : Fin R.n) (hij : i ≠ j) : E i * E j = 0 := by
    have h := model_mul (R.frame.p i) (R.frame.p j)
    rw [R.frame.orthIdem.orth i j hij, map_zero] at h
    change (0 : Matrix (Fin n) (Fin n) ℂ) = (1/2 : ℝ) • (E i * E j + E j * E i) at h
    have hsum := (smul_eq_zero.mp h.symm).resolve_left (by norm_num)
    have hl := congrArg (fun z => E i * z) hsum
    have hr := congrArg (fun z => z * E i) hsum
    simp only [mul_add, mul_zero, ← mul_assoc, E_idem] at hl
    simp only [add_mul, zero_mul, mul_assoc, E_idem] at hr
    rw [← mul_assoc] at hr
    have heq : E i * E j = E j * E i :=
      add_right_cancel (hl.trans ((add_comm _ _).trans hr).symm)
    rw [← heq, ← two_smul ℝ] at hsum
    exact (smul_eq_zero.mp hsum).resolve_left (by norm_num)
  let diag (f : Fin R.n → ℝ) := ∑ i, f i • E i
  have diag_mul (f g : Fin R.n → ℝ) :
      diag f * diag g = diag (fun i => f i * g i) := by
    dsimp only [diag]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · simp only [smul_mul_assoc, mul_smul_comm, E_idem, smul_smul, mul_comm (g i) (f i)]
    · intro j _ hji
      simp [E_orth i j hji.symm]
    · simp
  have map_cfc (f : ℝ → ℝ) : M.map (SequentialRules.cfc f a) = diag (fun i => f (R.eigenvalue i)) := by
    simp only [SequentialRules.cfc, map_sum, map_smul, diag, E, R]
  have diag_one : diag (fun _ => 1) = 1 := by
    simp only [diag, one_smul, E, ← map_sum, R.frame.complete]
    ext i j
    exact M.unit i j
  obtain ⟨ε, hε, hbelow⟩ := hi
  have haε : a - ε • (1 : J) = ∑ k, (R.eigenvalue k - ε) • R.frame.p k := by
    simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, R.frame.complete, ← R.equation]
  have hpos (i : Fin R.n) : 0 < R.eigenvalue i := by
    have hn : 0 ≤ R.eigenvalue i - ε :=
      nonneg_coeff_of_inner_nonneg jmulₗ_inner_assoc R.frame.orthIdem.idem R.frame.orthIdem.orth
        haε (R.frame.primitive i).ne_zero (by
          rw [real_inner_comm]
          exact (square_cone_selfdual _).mp hbelow _ ⟨_, R.frame.orthIdem.idem i⟩)
    linarith
  have hroot : M.map (sqrt a) * M.map (inverseSqrt a) = 1 := by
    rw [sqrt, inverseSqrt, map_cfc, map_cfc, diag_mul, ← diag_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (Real.sqrt_pos.2 (hpos i)).ne'
  have hsupport : support a = 1 := by
    change ∑ i, (if 0 < R.eigenvalue i then (1 : ℝ) else 0) • R.frame.p i = 1
    simp only [hpos, if_true, one_smul, R.frame.complete]
  have hfactor : M.map (sqrt a) * phaseUnit M t a = twistFactor M t a := by
    simp only [phaseUnit, twistFactor, hsupport, sub_self, map_zero, zero_add,
      mul_add, mul_smul_comm, sqrt, map_cfc, hpos, if_true, diag_mul]
  calc
    M.map (P.sp a b) = M.map (Q (sqrt a) (theta P a b)) := by
      rw [theta, q_action, q_action, action_mul, hroot, (leftMap_spec P a ha).1 b hb]
      simp [adjointAction]
    _ = adjointAction (twistFactor M t a) (M.map b) := by
      rw [q_action, hθ, action_mul, hfactor]

theorem complex_frame_parameter_unique {n : ℕ} (M : ComplexModel J n)
    (P : SequentialProduct J) (F : JordanFrame J n) (hn : 3 ≤ n)
    (U : Matrix.unitaryGroup (Fin n) ℂ) (hU : BasisRep M F U)
    (s t : ℝ) (hs : FrameTwist M P F s) (ht : FrameTwist M P F t) : s = t := by
  classical
  let eval {m : ℕ} (G : JordanFrame J m) (l : Fin m → ℝ) : J := ∑ k, l k • G.p k
  have eigen {m : ℕ} (G : JordanFrame J m) (l : Fin m → ℝ) (k : Fin m) :
      eval G l * G.p k = l k • G.p k := by
    dsimp [eval]
    rw [Finset.sum_mul, Finset.sum_eq_single k]
    · rw [smul_mul_assoc, G.orthIdem.idem k]
    · intro j _ hj
      rw [smul_mul_assoc, G.orthIdem.orth j k hj, smul_zero]
    · simp
  -- Spectral evaluations agree on either frame: unequal eigenvalues have orthogonal atoms.
  have pairing {m q : ℕ} (G : JordanFrame J m) (H : JordanFrame J q)
      (l : Fin m → ℝ) (v : Fin q → ℝ) (h : eval G l = eval H v)
      (f : ℝ → ℝ) (k : Fin q) :
      inner ℝ (eval G (fun j => f (l j))) (H.p k) =
        f (v k) * inner ℝ (1 : J) (H.p k) := by
    rw [← G.complete]
    simp only [eval, sum_inner, real_inner_smul_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : l j = v k
    · rw [hj]
    · have he := EuclideanJordanAlgebra.inner_assoc (eval G l) (G.p j) (H.p k)
      rw [eigen G l j, h, eigen H v k, real_inner_smul_left, real_inner_smul_right] at he
      have hz : inner ℝ (G.p j) (H.p k) = 0 :=
        (mul_eq_zero.mp (show (l j - v k) * inner ℝ (G.p j) (H.p k) = 0 by
          rw [sub_mul, he, sub_self])).resolve_left (sub_ne_zero.mpr hj)
      simp [hz]
  have cfc_eval (l : Fin n → ℝ) (f : ℝ → ℝ) :
      cfc f (eval F l) = eval F (fun k => f (l k)) := by
    let R := resolve (eval F l)
    have h : eval F l = eval R.frame R.eigenvalue := R.equation
    let w := eval R.frame (fun k => f (R.eigenvalue k)) - eval F (fun k => f (l k))
    have hR (k : Fin R.n) : inner ℝ w (R.frame.p k) = 0 := by
      dsimp only [w]
      rw [inner_sub_left, pairing R.frame R.frame _ _ rfl, pairing F R.frame _ _ h, sub_self]
    have hF (k : Fin n) : inner ℝ w (F.p k) = 0 := by
      dsimp only [w]
      rw [inner_sub_left, pairing R.frame F _ _ h.symm, pairing F F _ _ rfl, sub_self]
    apply sub_eq_zero.mp
    change w = 0
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    change inner ℝ w (eval R.frame (fun k => f (R.eigenvalue k)) -
      eval F (fun k => f (l k))) = 0
    simp [eval, inner_sub_right, inner_sum, real_inner_smul_right, hR, hF]
  have eval_pos (l : Fin n → ℝ) (hl : ∀ k, 0 ≤ l k) : Positive (eval F l) := by
    apply (SequentialRules.square_cone_selfdual _).2
    intro x hx
    simp only [eval, sum_inner, real_inner_smul_left]
    exact Finset.sum_nonneg fun k _ =>
      mul_nonneg (hl k) ((SequentialRules.square_cone_selfdual _).1
        ⟨F.p k, F.orthIdem.idem k⟩ x hx)
  have eval_const (c : ℝ) : eval F (fun _ => c) = c • (1 : J) := by
    simp only [eval, ← Finset.smul_sum, F.complete]
  have eval_sub (l v : Fin n → ℝ) :
      eval F (fun k => l k - v k) = eval F l - eval F v := by
    simp only [eval, sub_smul, Finset.sum_sub_distrib]
  -- Conjugate the model into the labelled coordinates of the frame.
  let u : Matrix (Fin n) (Fin n) ℂ := U
  have hu : u * u.conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  have hu' : u.conjTranspose * u = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  let rot (X : Matrix (Fin n) (Fin n) ℂ) := u.conjTranspose * X * u
  have rot_inv (X : Matrix (Fin n) (Fin n) ℂ) : rot (adjointAction u X) = X := by
    simp only [rot, adjointAction, mul_assoc, hu', mul_one]
    rw [← mul_assoc, hu', one_mul]
  have rot_mul (X Y : Matrix (Fin n) (Fin n) ℂ) : rot (X * Y) = rot X * rot Y := by
    simp only [rot, mul_assoc]
    rw [← mul_assoc u u.conjTranspose, hu, one_mul]
  have rot_star (X : Matrix (Fin n) (Fin n) ℂ) :
      rot X.conjTranspose = (rot X).conjTranspose := by
    simp only [rot, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]
  have rot_atom (k : Fin n) : rot (M.map (F.p k)) = coordDiag k :=
    (congrArg rot (hU k)).trans (rot_inv _)
  have rot_eval (l : Fin n → ℝ) :
      rot (M.map (eval F l)) = Matrix.diagonal (fun k => (l k : ℂ)) := by
    simp only [eval, map_sum, map_smul, rot, Finset.mul_sum, Finset.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    change (∑ k, l k • rot (M.map (F.p k))) = _
    rw [← Matrix.sum_single_eq_diagonal]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [rot_atom]
    ext p q
    simp only [Matrix.smul_apply, coordDiag, Matrix.single_apply, eq_comm]
    split_ifs <;> simp [Complex.real_smul]
  let weight (z x : ℝ) : ℂ :=
    (Real.sqrt x : ℂ) * Complex.exp (Complex.I * (↑(z * Real.log x) : ℂ))
  have rot_factor (z : ℝ) (l : Fin n → ℝ) :
      rot (twistFactor M z (eval F l)) = Matrix.diagonal (fun k => weight z (l k)) := by
    have hlin (X Y : Matrix (Fin n) (Fin n) ℂ) :
        rot (X + Complex.I • Y) = rot X + Complex.I • rot Y := by
      simp only [rot, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
    simp only [twistFactor, cfc_eval, hlin, rot_eval, ← Matrix.diagonal_smul,
      Matrix.diagonal_add]
    apply congrArg Matrix.diagonal
    funext k
    simp only [weight, Pi.smul_apply, smul_eq_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I]
    push_cast
    ring
  -- Extend equality of the two sandwiches from effects to all second arguments.
  have sandwich (a : J) (ha : IsEffect a) (hi : StrictPositive a) (hd : Diagonal F.p a)
      (x : J) :
      twistFactor M s a * M.map x * (twistFactor M s a).conjTranspose =
      twistFactor M t a * M.map x * (twistFactor M t a).conjTranspose := by
    have hx : x ∈ Submodule.span ℝ {b : J | IsEffect b} := by
      simp [(SequentialRules.span (J := J)).2]
    induction hx using Submodule.span_induction with
    | mem b hb => exact (hs a b ha hi hd hb).symm.trans (ht a b ha hi hd hb)
    | zero => simp
    | add _ _ _ _ h₁ h₂ => simp only [map_add, mul_add, add_mul, h₁, h₂]
    | smul c x _ h => simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, h]
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  let B : Matrix (Fin n) (Fin n) ℂ := Matrix.single i j 1 + Matrix.single j i 1
  have hB : B.conjTranspose = B := by
    simp [B, Matrix.conjTranspose_single, add_comm]
  have hBij : B i j = 1 := by
    simp [B, Ne.symm hij]
  obtain ⟨b, hb⟩ := (M.range (adjointAction u B)).2 (by
    have h : (adjointAction u B).conjTranspose = adjointAction u B := by
      simp only [adjointAction, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hB, mul_assoc]
    intro k l
    exact congrFun (congrFun h k) l)
  have brot : rot (M.map b) = B := by rw [hb, rot_inv]
  -- Vary one eigenvalue and read the phase in the (i,j) entry.
  have phases (r : ℝ) (hr : r < 0) :
      Complex.exp (Complex.I * ((s : ℂ) * r)) = Complex.exp (Complex.I * ((t : ℂ) * r)) := by
    let l : Fin n → ℝ := fun k => if k = i then Real.exp r else 1
    have hd₀ := Real.exp_pos r
    have hd₁ := Real.exp_le_one_iff.mpr hr.le
    have hl (k : Fin n) : Real.exp r ≤ l k ∧ l k ≤ 1 := by
      dsimp [l]
      split <;> simp [hd₁]
    have ha : IsEffect (eval F l) := by
      refine ⟨eval_pos l (fun k => hd₀.le.trans (hl k).1), ?_⟩
      change Positive (1 - eval F l)
      rw [← one_smul ℝ (1 : J), ← eval_const, ← eval_sub]
      exact eval_pos _ fun k => sub_nonneg.mpr (hl k).2
    have hi : StrictPositive (eval F l) := by
      refine ⟨_, hd₀, ?_⟩
      change Positive (eval F l - Real.exp r • (1 : J))
      rw [← eval_const, ← eval_sub]
      exact eval_pos _ fun k => sub_nonneg.mpr (hl k).1
    have h := congrArg rot (sandwich (eval F l) ha hi ⟨l, rfl⟩ b)
    simp only [rot_mul, rot_star, rot_factor, brot, Matrix.diagonal_conjTranspose] at h
    have he := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => X i j) h
    have hli : l i = Real.exp r := if_pos rfl
    have hlj : l j = 1 := if_neg hij.symm
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.star_apply, hBij, hli, hlj,
      weight, Real.log_one, Real.sqrt_one, mul_zero, Complex.ofReal_zero, Complex.exp_zero,
      Complex.ofReal_one, star_one, mul_one, Real.log_exp, Complex.ofReal_mul] at he
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hd₀).ne') he
  -- Equality for negative inputs determines the frequency by differentiation.
  have hevent : Filter.EventuallyEq (nhds (-1 : ℝ))
      (fun r : ℝ => Complex.exp (Complex.I * ((s : ℂ) * r)))
      (fun r : ℝ => Complex.exp (Complex.I * ((t : ℂ) * r))) := by
    filter_upwards [Iio_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with r hr
    exact phases r hr
  have hd : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 (-1) := by
    simpa using! Complex.ofRealCLM.hasDerivAt (x := (-1 : ℝ))
  have hds := ((hd.const_mul (s : ℂ)).const_mul Complex.I).cexp
  have hdt := ((hd.const_mul (t : ℂ)).const_mul Complex.I).cexp
  have heq := hds.unique (hdt.congr_of_eventuallyEq hevent)
  simp only [mul_one] at heq
  rw [phases (-1) (by norm_num)] at heq
  have hst := mul_left_cancel₀ Complex.I_ne_zero (mul_left_cancel₀ (Complex.exp_ne_zero _) heq)
  exact_mod_cast hst

theorem complex_diagonal_frame {n : ℕ} (M : ComplexModel J n) (a : J) :
    ∃ F : JordanFrame J n, Diagonal F.p a := by
  have hreal (z : ℂ) (hz : star z = z) : ∃ r : ℝ, z = r • (1 : ℂ) := by
    refine ⟨z.re, ?_⟩
    rw [Complex.real_smul, mul_one]
    exact (Complex.conj_eq_iff_re.mp hz).symm
  obtain ⟨G, _⟩ := diagonal_frame M hreal
  obtain ⟨m, F, w, hw⟩ := primitive_spectral_frame a
  have hmn : m = n := (Split.frame_rank F).trans (Split.frame_rank G).symm
  subst m
  exact ⟨F, w, hw⟩

end SequentialRules.Master
