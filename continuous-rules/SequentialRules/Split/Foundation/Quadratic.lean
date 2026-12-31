module

public import SequentialRules.Split.Foundation.SquareRoots


@[expose] public section

noncomputable section
open scoped BigOperators
open EuclideanJordan
namespace SequentialRules.Split

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

/-- sec:eja. A strict order lower bound bounds each coefficient. -/
theorem strict_spectral_coefficients (a : J) (ha : StrictPositive a) :
    ∀ i, 0 < (resolve a).eigenvalue i := by
  rcases ha with ⟨ε, hε, hbelow⟩
  change Positive (a - ε • (1 : J)) at hbelow
  let R := resolve a
  have hone : ε • (1 : J) = ∑ j : Fin R.n, ε • R.frame.p j := by
    rw [← R.frame.complete, Finset.smul_sum]
  have hshift : a - ε • (1 : J) =
      ∑ j, (R.eigenvalue j - ε) • R.frame.p j := by
    calc
      a - ε • (1 : J) = (∑ j, R.eigenvalue j • R.frame.p j) - ε • (1 : J) :=
        congrArg (fun x : J => x - ε • (1 : J)) R.equation
      _ = ∑ j, (R.eigenvalue j - ε) • R.frame.p j := by
        rw [hone, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        rw [← sub_smul]
  have hsos : IsSoS (jmulₗ J) (a - ε • (1 : J)) := by
    obtain ⟨x, hx⟩ := hbelow
    exact (isSoS_iff_exists_sq (jmulₗ_comm (J := J)) jmulₗ_jordan
      jmulₗ_formallyReal jmulₗ_inner_assoc (1 : J) jmulₗ_one_mul
      (a - ε • (1 : J))).mpr ⟨x, hx.symm⟩
  have hidem : ∀ j, jmulₗ J (R.frame.p j) (R.frame.p j) = R.frame.p j :=
    R.frame.orthIdem.idem
  have horth : ∀ j k, j ≠ k → jmulₗ J (R.frame.p j) (R.frame.p k) = 0 :=
    R.frame.orthIdem.orth
  intro i
  have hcoeff : 0 ≤ R.eigenvalue i - ε :=
    nonneg_coeff_of_isSoS (jmulₗ_comm (J := J)) jmulₗ_jordan
      jmulₗ_inner_assoc hidem horth hshift hsos
      (R.frame.primitive i).ne_zero
  linarith

/-- eq:peirce. Reciprocal diagonals give inverse quadratic maps on every block. -/
theorem quadratic_reciprocal {n : ℕ} (F : JordanFrame J n) (c : Fin n → ℝ)
    (hc : ∀ i, c i ≠ 0) :
    ∀ x : J, Q (∑ i, (c i)⁻¹ • F.p i) (Q (∑ i, c i • F.p i) x) = x := by
  classical
  have mul_add' (x y z : J) : x * (y + z) = x * y + x * z := by
    rw [EuclideanJordanAlgebra.mul_comm x (y + z), EuclideanJordanAlgebra.add_mul,
      EuclideanJordanAlgebra.mul_comm y x, EuclideanJordanAlgebra.mul_comm z x]
  have mul_smul' (r : ℝ) (x y : J) : x * (r • y) = r • (x * y) := by
    rw [EuclideanJordanAlgebra.mul_comm x (r • y), EuclideanJordanAlgebra.smul_mul,
      EuclideanJordanAlgebra.mul_comm y x]
  have q_add (u x y : J) : Q u (x + y) = Q u x + Q u y := by
    unfold Q
    rw [mul_add' u x y, mul_add' u (u * x) (u * y), mul_add' (u * u) x y]
    module
  have q_smul (u : J) (r : ℝ) (x : J) : Q u (r • x) = r • Q u x := by
    unfold Q
    rw [mul_smul' r u x, mul_smul' r u (u * x), mul_smul' r (u * u) x]
    module
  let a : J := ∑ i, c i • F.p i
  let b : J := ∑ i, (c i)⁻¹ • F.p i
  let L : J →ₗ[ℝ] J :=
    { toFun := fun x => Q b (Q a x)
      map_add' := by
        intro x y
        rw [q_add a, q_add b]
      map_smul' := by
        intro r x
        rw [q_smul a r, q_smul b r]
        rfl }
  have hAtom (i : Fin n) : L (F.p i) = F.p i := by
    have h₁ : Q a (F.p i) = (c i)^2 • F.p i := by
      simpa [a] using q_diagonal F c i
    have h₂ : Q b (F.p i) = ((c i)⁻¹)^2 • F.p i := by
      simpa [b] using q_diagonal F (fun k => (c k)⁻¹) i
    change Q b (Q a (F.p i)) = F.p i
    rw [h₁, q_smul, h₂, smul_smul]
    have hs : (c i)^2 * ((c i)⁻¹)^2 = 1 := by
      field_simp [hc i]
    rw [hs, one_smul]
  have hBlock (i j : Fin n) (hij : i ≠ j) (x : J)
      (hx : x ∈ Block F i j) : L x = x := by
    have h₁ : Q a x = (c i * c j) • x := by
      simpa [a] using q_block F c i j hij x hx
    have h₂ : Q b x = ((c i)⁻¹ * (c j)⁻¹) • x := by
      simpa [b] using q_block F (fun k => (c k)⁻¹) i j hij x hx
    change Q b (Q a x) = x
    rw [h₁, q_smul, h₂, smul_smul]
    have hs : (c i * c j) * ((c i)⁻¹ * (c j)⁻¹) = 1 := by
      field_simp [hc i, hc j]
    rw [hs, one_smul]
  have hgen : ∀ z ∈ ({x | ∃ i, x = F.p i} ∪
      {x | ∃ i j, i ≠ j ∧ x ∈ Block F i j}), L z = z := by
    intro z hz
    rcases hz with hz | hz
    · rcases hz with ⟨i, rfl⟩
      exact hAtom i
    · rcases hz with ⟨i, j, hij, hx⟩
      exact hBlock i j hij z hx
  have hspan : ∀ z ∈ Submodule.span ℝ
      ({x | ∃ i, x = F.p i} ∪ {x | ∃ i j, i ≠ j ∧ x ∈ Block F i j}), L z = z := by
    intro z hz
    exact Submodule.span_induction (p := fun z _ => L z = z)
      (fun y hy => hgen y hy)
      (by change L 0 = 0; exact L.map_zero)
      (fun x y hx hy ihx ihy => by rw [L.map_add, ihx, ihy])
      (fun r x hx ih => by rw [L.map_smul, ih]) hz
  intro x
  apply hspan
  rw [frame_peirce_span F]
  exact Submodule.mem_top

/-- sec:eja, Faraut–Korányi II.3.1. Use the fundamental formula for Q. -/
theorem quadratic_fundamental (x y z : J) :
    Q (Q x y) z = Q x (Q y (Q x z)) := by
  -- Polarize the Jordan identity in its cubic argument.
  have hlin (a b c d : J) :
      a * ((b * c) * d) + b * ((c * a) * d) + c * ((a * b) * d) =
        (b * c) * (a * d) + (c * a) * (b * d) + (a * b) * (c * d) := by
    let j (s : J) := EuclideanJordanAlgebra.jordan s d
    linear_combination (norm := (simp only [add_mul, mul_add, mul_comm]; module))
      (1 / 2 : ℝ) • (j (a + b + c) - j (a + b) - j (b + c) - j (c + a) + j a + j b + j c)
  let T (u v w : J) := u * (v * w) + w * (v * u) - v * (u * w)
  -- Left multiplication acts on the triple product with a minus sign in the middle slot.
  have hT (a u v w : J) :
      a * T u v w = T (a * u) v w - T u (a * v) w + T u v (a * w) := by
    simp only [T, mul_add, mul_sub]
    linear_combination (norm := (simp only [mul_comm]; abel))
      hlin a v w u + hlin a u v w - hlin a u w v
  classical
  obtain ⟨n, F, c, hx⟩ := primitive_spectral_frame x
  let D : J →ₗ[ℝ] J := (2 : ℝ) • (jmulₗ J x).comp (jmulₗ J x) - jmulₗ J (x * x)
  have hD (v : J) : D v = Q x v := rfl
  have hself (v w : J) : inner ℝ (D v) w = inner ℝ v (D w) := by
    simp only [hD, Q, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, EuclideanJordanAlgebra.inner_assoc]
  -- A block is weighted by the product of its two diagonal coefficients.
  let weight (e : Fin n → ℕ) := ∏ i, c i ^ e i
  let S : Set J := {v | ∃ e : Fin n → ℕ,
    (∀ i, F.p i * v = ((e i : ℝ) / 2) • v) ∧ D v = weight e • v}
  have hpow (i : Fin n) (m : ℕ) : weight (fun k => if k = i then m else 0) = c i ^ m := by
    simp only [weight, apply_ite, pow_zero, Fintype.prod_ite_eq']
  have hspan : Submodule.span ℝ S = ⊤ := by
    apply top_unique
    rw [← frame_peirce_span F]
    apply Submodule.span_le.mpr
    intro v hv
    apply Submodule.subset_span
    rcases hv with ⟨i, rfl⟩ | ⟨i, j, hij, hv⟩
    · refine ⟨fun k => if k = i then 2 else 0, ?_, ?_⟩
      · intro k
        by_cases hki : k = i
        · subst k
          simpa using F.orthIdem.idem i
        · simp [hki, F.orthIdem.orth k i hki]
      · simpa only [hD, hx, hpow] using q_diagonal F c i
    · let e : Fin n → ℕ := fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0)
      refine ⟨e, ?_, ?_⟩
      · intro k
        by_cases hki : k = i
        · subst k
          simpa [e, hij] using hv.1
        · by_cases hkj : k = j
          · subst k
            simpa [e, hki] using hv.2
          · have hz := frame_mul_eq_zero_of_eigen_half F hij hki hkj
                (by simpa [one_div] using hv.1) (by simpa [one_div] using hv.2)
            simp [e, hki, hkj, hz]
      · have he : weight e = c i * c j := by
          simp only [weight, e, pow_add, Finset.prod_mul_distrib]
          simpa only [weight, pow_one] using congrArg₂ (· * ·) (hpow i 1) (hpow j 1)
        simpa only [he, hD, hx] using q_block F c i j hij v hv
  have hTu (s : ℝ) (u v w : J) : T (s • u) v w = s • T u v w := by
    simp only [T, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub]
  have hTv (s : ℝ) (u v w : J) : T u (s • v) w = s • T u v w := by
    simp only [T, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub]
  have hTw (s : ℝ) (u v w : J) : T u v (s • w) = s • T u v w := by
    simp only [T, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub]
  let E (u v w r : J) : ℝ := inner ℝ (T (D u) v (D w)) r - inner ℝ (T u (D v) w) (D r)
  -- In the four-linear form, nonzero terms have matching sums of Peirce weights.
  have hgrade (u v w r : J) (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S) (hr : r ∈ S) :
      E u v w r = 0 := by
    obtain ⟨e₁, h₁, d₁⟩ := hu
    obtain ⟨e₂, h₂, d₂⟩ := hv
    obtain ⟨e₃, h₃, d₃⟩ := hw
    obtain ⟨e₄, h₄, d₄⟩ := hr
    simp only [E, d₁, d₂, d₃, d₄, hTu, hTv, hTw, real_inner_smul_left, real_inner_smul_right]
    by_cases hz : inner ℝ (T u v w) r = 0
    · simp [hz]
    · have he (i : Fin n) : e₁ i + e₃ i = e₂ i + e₄ i := by
        have hi := congrArg (fun a : J => inner ℝ a r) (hT (F.p i) u v w)
        simp only [EuclideanJordanAlgebra.inner_assoc, h₁ i, h₂ i, h₃ i, h₄ i,
          hTu, hTv, hTw, inner_add_left, inner_sub_left, real_inner_smul_left,
          real_inner_smul_right] at hi
        have hn : (((e₁ i : ℝ) + (e₃ i : ℝ)) - ((e₂ i : ℝ) + (e₄ i : ℝ))) *
            inner ℝ (T u v w) r = 0 := by
          linear_combination -2 * hi
        have hreal := sub_eq_zero.mp ((mul_eq_zero.mp hn).resolve_right hz)
        exact_mod_cast hreal
      have hm : weight e₁ * weight e₃ = weight e₂ * weight e₄ := by
        simp only [weight, ← Finset.prod_mul_distrib, ← pow_add, he]
      linear_combination (inner ℝ (T u v w) r) * hm
  have extend (f : J → ℝ) (h : ∀ u ∈ S, f u = 0)
      (ha : ∀ u v, f (u + v) = f u + f v)
      (hs : ∀ (s : ℝ) u, f (s • u) = s * f u) (u : J) : f u = 0 := by
    have hu : u ∈ Submodule.span ℝ S := by simp [hspan]
    refine Submodule.span_induction (p := fun v _ => f v = 0) h ?_ ?_ ?_ hu
    · simpa only [zero_smul, zero_mul] using hs 0 (0 : J)
    · intro a b _ _ ih₁ ih₂
      simp only [ha, ih₁, ih₂, add_zero]
    · intro t a _ ih
      simp only [hs, ih, mul_zero]
  have hE (u v w r : J) : E u v w r = 0 := by
    refine extend (fun u => E u v w r) (fun u hu => ?_) ?_ ?_ u
    refine extend (fun v => E u v w r) (fun v hv => ?_) ?_ ?_ v
    refine extend (fun w => E u v w r) (fun w hw => ?_) ?_ ?_ w
    refine extend (fun r => E u v w r) (fun r hr => hgrade u v w r hu hv hw hr) ?_ ?_ r
    all_goals
      intros
      simp only [E, T, map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        inner_add_left, inner_add_right, inner_sub_left, real_inner_smul_left, real_inner_smul_right]
      ring
  have heq : T (D y) z (D y) = D (T y (D z) y) := by
    apply ext_inner_right ℝ
    intro r
    rw [hself]
    exact sub_eq_zero.mp (hE y z y r)
  have hQ (u v : J) : T u v u = Q u v := by
    simp only [T, Q, mul_comm v u, mul_comm v (u * u)]
    module
  simpa only [hQ, hD] using heq

/-- sec:eja. A positive starting point stays positive on a nonsingular path. -/
theorem quadratic_nonsingular_path (p : ℝ → J) (hp : ContinuousOn p (Set.Icc 0 1))
    (hpos : Positive (p 0))
    (hinj : ∀ t ∈ Set.Icc 0 1, Function.Injective (Q (p t))) :
    Positive (p 1) := by
  classical
  let C : Set J := {a | Positive a}
  have hclosed : IsClosed C := by
    have heq : C = ⋂ b : J, ⋂ (_ : Positive b), {a : J | 0 ≤ inner ℝ a b} := by
      ext a
      simp only [C, Set.mem_ofPred_eq, Set.mem_iInter]
      exact square_cone_selfdual a
    rw [heq]
    exact isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.inner continuous_const)
  let B : J →L[ℝ] J →L[ℝ] J :=
    ((LinearMap.toContinuousLinearMap : (J →ₗ[ℝ] J) ≃ₗ[ℝ] (J →L[ℝ] J)).toLinearMap.comp
      (jmulₗ J)).toContinuousLinearMap
  have hB (x y : J) : B x y = x * y := rfl
  have hInterior (a : J) (ha : Positive a) (hInj : Function.Injective (Q a)) :
      a ∈ interior C := by
    obtain ⟨n, F, c, hspec⟩ := primitive_spectral_frame a
    have hAtom (i : Fin n) : Positive (F.p i) := ⟨F.p i, F.orthIdem.idem i⟩
    have hc (i : Fin n) : 0 < c i := by
      have hi : F.p i ≠ 0 := (F.primitive i).2.1
      have hnonneg : 0 ≤ c i := by
        apply nonneg_coeff_of_inner_nonneg jmulₗ_inner_assoc F.orthIdem.idem
          F.orthIdem.orth hspec hi
        rw [real_inner_comm]
        exact (square_cone_selfdual a).mp ha _ (hAtom i)
      refine lt_of_le_of_ne hnonneg ?_
      intro hzero
      apply hi
      apply hInj
      rw [hspec, q_diagonal F c i, ← hzero]
      simp [Q]
    obtain ⟨ε, hε, hle⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ c i := by
      by_cases hn : (Finset.univ : Finset (Fin n)).Nonempty
      · obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ c hn
        exact ⟨c i, hc i, fun j => hi j (Finset.mem_univ j)⟩
      · exact ⟨1, zero_lt_one, fun i => (hn ⟨i, Finset.mem_univ i⟩).elim⟩
    -- The positive spectral gap gives a uniform lower bound on pairings with squares.
    have hlower (x : J) : ε * ‖x‖ ^ 2 ≤ inner ℝ a (x * x) := by
      calc
        _ = ε * inner ℝ (1 : J) (x * x) := by
          rw [← EuclideanJordanAlgebra.inner_assoc', EuclideanJordanAlgebra.one_mul,
            real_inner_self_eq_norm_sq]
        _ = ∑ i, ε * inner ℝ (F.p i) (x * x) := by
          rw [← F.complete, sum_inner, Finset.mul_sum]
        _ ≤ ∑ i, c i * inner ℝ (F.p i) (x * x) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hle i)
            ((square_cone_selfdual _).mp (hAtom i) _ ⟨x, rfl⟩)
        _ = _ := by rw [hspec, sum_inner]; simp only [real_inner_smul_left]
    have hball : {b : J | ‖B (a - b)‖ < ε} ∈ nhds a :=
      (isOpen_lt (B.continuous.comp (continuous_const.sub continuous_id)).norm
        continuous_const).mem_nhds (by simpa using hε)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hball] with b hb
    change ‖B (a - b)‖ < ε at hb
    apply (square_cone_selfdual b).mpr
    rintro _ ⟨x, rfl⟩
    have herr : inner ℝ (a - b) (x * x) ≤ ε * ‖x‖ ^ 2 := by
      rw [← EuclideanJordanAlgebra.inner_assoc', ← hB]
      calc
        _ ≤ ‖B (a - b) x‖ * ‖x‖ := real_inner_le_norm _ _
        _ ≤ ε * ‖x‖ ^ 2 := by
          rw [pow_two, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right ((B (a - b)).le_of_opNorm_le hb.le x) (norm_nonneg x)
    rw [inner_sub_left] at herr
    linarith [hlower x]
  -- The path image lies in the disjoint union of the interior and the complement.
  have hcover : p '' Set.Icc 0 1 ⊆ interior C ∪ Cᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    by_cases h : Positive (p t)
    · exact Or.inl (hInterior _ h (hinj t ht))
    · exact Or.inr h
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := by simp
  have hsub := (isPreconnected_Icc.image p hp).subset_left_of_subset_union
    isOpen_interior hclosed.isOpen_compl (disjoint_compl_right_iff.mpr interior_subset) hcover
    ⟨p 0, ⟨0, h0, rfl⟩, hInterior _ hpos (hinj 0 h0)⟩
  change p 1 ∈ C
  exact interior_subset (hsub ⟨1, by simp, rfl⟩)

/-- sec:eja. Use the fundamental formula along the segment from the unit. -/
theorem quadratic_positive_of_coefficients
    (hfund : ∀ x y z : J, Q (Q x y) z = Q x (Q y (Q x z)))
    (hinv : ∀ (n : ℕ) (F : JordanFrame J n) (c : Fin n → ℝ), (∀ i, c i ≠ 0) →
      ∀ x : J, Q (∑ i, (c i)⁻¹ • F.p i) (Q (∑ i, c i • F.p i) x) = x)
    (hpath : ∀ p : ℝ → J, ContinuousOn p (Set.Icc 0 1) → Positive (p 0) →
      (∀ t ∈ Set.Icc 0 1, Function.Injective (Q (p t))) → Positive (p 1))
    {n : ℕ} (F : JordanFrame J n) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    (x : J) (hx : Positive x) : Positive (Q (∑ i, c i • F.p i) x) := by
  classical
  have inj_diag {m : ℕ} (G : JordanFrame J m) (d : Fin m → ℝ)
      (hd : ∀ i, d i ≠ 0) : Function.Injective (Q (∑ i, d i • G.p i)) :=
    (show Function.LeftInverse (Q (∑ i, (d i)⁻¹ • G.p i)) (Q (∑ i, d i • G.p i)) from
      hinv m G d hd).injective
  let A : J := ∑ i, c i • F.p i
  let a (t : ℝ) : J := ∑ i, (1 - t + t * c i) • F.p i
  have ha : Continuous a := continuous_finsetSum _ fun i _ => by fun_prop
  have ha0 : a 0 = 1 := by simpa [a] using F.complete
  have ha1 : a 1 = A := by simp [a, A]
  have hainj (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : Function.Injective (Q (a t)) := by
    apply inj_diag F
    intro i
    apply ne_of_gt
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos ht0 (hc i))
  let B : J →L[ℝ] J →L[ℝ] J :=
    ((LinearMap.toContinuousLinearMap : (J →ₗ[ℝ] J) ≃ₗ[ℝ] (J →L[ℝ] J)).toLinearMap.comp
      (jmulₗ J)).toContinuousLinearMap
  have cmul {f g : ℝ → J} (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun t => f t * g t) :=
    (B.continuous.comp hf).clm_apply hg
  have cQ {f g : ℝ → J} (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun t => Q (f t) (g t)) :=
    ((continuous_const : Continuous (fun _ : ℝ => (2 : ℝ))).smul
      (cmul hf (cmul hf hg))).sub (cmul (cmul hf hf) hg)
  -- Positivity is preserved along the path for a nonsingular input.
  have hpos (y : J) (hy : Positive y) (hi : Function.Injective (Q y)) : Positive (Q A y) := by
    rw [← ha1]
    refine hpath (fun t => Q (a t) y) (cQ ha continuous_const).continuousOn ?_ ?_
    · simpa [ha0, Q, EuclideanJordanAlgebra.one_mul, two_smul] using hy
    · intro t ht u v huv
      simp only [hfund] at huv
      exact hainj t ht (hi (hainj t ht huv))
  -- Shift the spectrum of x away from zero, then pass to the limit by self-duality.
  let R := resolve x
  have heig (i : Fin R.n) : 0 ≤ R.eigenvalue i := by
    apply nonneg_coeff_of_inner_nonneg jmulₗ_inner_assoc R.frame.orthIdem.idem
      R.frame.orthIdem.orth R.equation (R.frame.primitive i).ne_zero
    rw [real_inner_comm]
    exact (square_cone_selfdual x).mp hx (R.frame.p i) ⟨R.frame.p i, R.frame.orthIdem.idem i⟩
  have hshift (ε : ℝ) (hε : 0 < ε) : Positive (Q A (x + ε • (1 : J))) := by
    apply hpos
    · apply (square_cone_selfdual _).mpr
      intro b hb
      rw [inner_add_left, real_inner_smul_left]
      exact add_nonneg ((square_cone_selfdual x).mp hx b hb)
        (mul_nonneg hε.le ((square_cone_selfdual (1 : J)).mp
          ⟨1, EuclideanJordanAlgebra.one_mul (1 : J)⟩ b hb))
    · simpa only [add_smul, Finset.sum_add_distrib, ← Finset.smul_sum, R.frame.complete,
        ← R.equation] using
        inj_diag R.frame (fun i => R.eigenvalue i + ε)
          (fun i => ne_of_gt (add_pos_of_nonneg_of_pos (heig i) hε))
  apply (square_cone_selfdual _).mpr
  intro b hb
  have hcont : Continuous (fun ε : ℝ => inner ℝ (Q A (x + ε • (1 : J))) b) :=
    (cQ continuous_const (continuous_const.add (continuous_id.smul continuous_const))).inner
      continuous_const
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), Positive (Q A (x + ε • (1 : J))) :=
    Filter.mem_of_superset self_mem_nhdsWithin hshift
  simpa using ge_of_tendsto (hcont.continuousWithinAt (s := Set.Ioi 0) (x := 0))
    (hev.mono fun ε hε => (square_cone_selfdual _).mp hε b hb)

/-- sec:eja. Combine the Peirce inverses, positivity, and the value on the unit. -/
theorem q_order_inverse (a : J) (ha : StrictPositive a) : (∀ x, Q (inverseSqrt a) (Q (sqrt a) x) = x) ∧ (∀ x, Q (sqrt a) (Q (inverseSqrt a) x) = x) ∧ (∀ x, Positive x → Positive (Q (sqrt a) x)) ∧ (∀ x, Positive x → Positive (Q (inverseSqrt a) x)) ∧ Q (sqrt a) 1 = a := by
  let R := resolve a
  let c (i : Fin R.n) := Real.sqrt (R.eigenvalue i)
  have hc (i : Fin R.n) : 0 < c i :=
    Real.sqrt_pos.2 (strict_spectral_coefficients a ha i)
  have hpos (d : Fin R.n → ℝ) (hd : ∀ i, 0 < d i) (x : J) (hx : Positive x) :
      Positive (Q (∑ i, d i • R.frame.p i) x) :=
    quadratic_positive_of_coefficients quadratic_fundamental
      (fun _ F k hk => quadratic_reciprocal F k hk) quadratic_nonsingular_path R.frame d hd x hx
  have ha' : Positive a := by
    obtain ⟨ε, hε, hbelow⟩ := ha
    have hunit : Positive (ε • (1 : J)) := by
      refine ⟨Real.sqrt ε • (1 : J), ?_⟩
      simp [smul_mul_assoc, mul_smul_comm, smul_smul, Real.mul_self_sqrt hε.le,
        EuclideanJordanAlgebra.one_mul]
    have he : a - ε • (1 : J) + ε • (1 : J) = a := sub_add_cancel _ _
    apply (square_cone_selfdual a).2
    intro b hb
    rw [← he, inner_add_left]
    exact add_nonneg ((square_cone_selfdual _).1 hbelow b hb)
      ((square_cone_selfdual _).1 hunit b hb)
  refine ⟨quadratic_reciprocal R.frame c (fun i => (hc i).ne'), ?_,
    hpos c hc, hpos (fun i => (c i)⁻¹) (fun i => inv_pos.2 (hc i)), ?_⟩
  · change ∀ x : J, Q (∑ i, c i • R.frame.p i)
      (Q (∑ i, (c i)⁻¹ • R.frame.p i) x) = x
    simpa only [inv_inv] using
      quadratic_reciprocal R.frame (fun i => (c i)⁻¹) (fun i => inv_ne_zero (hc i).ne')
  · calc
      Q (sqrt a) 1 = sqrt a * sqrt a := by
        simp [Q, EuclideanJordanAlgebra.one_mul, EuclideanJordanAlgebra.mul_comm (sqrt a) 1,
          EuclideanJordanAlgebra.mul_comm (sqrt a * sqrt a) 1, two_smul]
      _ = a := (sqrt_spec a ha').2


end SequentialRules.Split
