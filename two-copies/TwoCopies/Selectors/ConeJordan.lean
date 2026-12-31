module

public import TwoCopies.Selectors.ConeGenerators

@[expose] public section

/-! Build the Euclidean Jordan algebra from a self-dual homogeneous cone. -/

noncomputable section
open scoped BigOperators Polynomial Topology
open Filter EuclideanJordan

namespace TwoCopies.Selectors.Reconstruction

variable {V : Type} [OrderUnitSpace V] [FiniteDimensional ℝ V]

/-- Add generators by taking the scaled limit of
a product of two exponential curves through the identity. Scalar closure
is reparametrization. For a self-dual cone, the adjoint of a cone
automorphism is again one by the polarity formula. -/
theorem cone_generators_are_adjoint_stable
    {d : ℕ} {C : Set (Vec d)}
    (hdual : ∀ x, x ∈ C ↔ ∀ y ∈ C, 0 ≤ inner ℝ x y)
    (hlimit : ∀ (g : ℕ → Vec d ≃ₗ[ℝ] Vec d), (∀ n, ConeOn C (g n)) →
      ∀ (r : ℕ → ℝ), (∀ n, 0 < r n) → Tendsto r atTop (𝓝 0) → ∀ A : ConeOp (Vec d),
      Tendsto (fun n => (r n)⁻¹ • (asOperator (g n) - 1)) atTop (𝓝 A) → coneGenerator C A) :
    ∃ G : Submodule ℝ (ConeOp (Vec d)),
      (∀ A, A ∈ G ↔ coneGenerator C A) ∧ ∀ A ∈ G, A.adjoint ∈ G := by
  let +nondep : NormedAlgebra ℚ (ConeOp (Vec d)) := .restrictScalars ℚ ℝ _
  let expEquiv (Q : ConeOp (Vec d)) : Vec d ≃ₗ[ℝ] Vec d :=
    (ContinuousLinearEquiv.ofUnit (NormedSpace.isUnit_exp Q).unit).toLinearEquiv
  have hexp (Q : ConeOp (Vec d)) : asOperator (expEquiv Q) = NormedSpace.exp Q :=
    (NormedSpace.isUnit_exp Q).unit_spec
  have hadd (A B : ConeOp (Vec d)) (hA : coneGenerator C A) (hB : coneGenerator C B) :
      coneGenerator C (A + B) := by
    let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
    have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
    have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hr' : Tendsto r atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_inf.2 ⟨hr0, tendsto_principal.2 (Eventually.of_forall fun n => (hr n).ne')⟩
    let F (t : ℝ) : ConeOp (Vec d) := NormedSpace.exp (t • A) * NormedSpace.exp (t • B)
    have hF : HasDerivAt F (A + B) 0 := by
      simpa only [F, zero_smul, NormedSpace.exp_zero, one_mul, mul_one] using!
        (hasDerivAt_exp_smul_const A (0 : ℝ)).fun_mul
          (hasDerivAt_exp_smul_const B (0 : ℝ))
    let g (n : ℕ) := (expEquiv (r n • B)).trans (expEquiv (r n • A))
    have hg (n : ℕ) : asOperator (g n) = F (r n) := by
      change asOperator (expEquiv (r n • A)) * asOperator (expEquiv (r n • B)) = _
      simp only [hexp, F]
    refine hlimit g ?_ r hr hr0 (A + B) ?_
    · intro n x
      change (asOperator (g n)) x ∈ C ↔ x ∈ C
      simp only [hg, F, mul_apply_eq_comp, hA (r n), hB (r n)]
    · have hF0 : F 0 = 1 := by simp [F, NormedSpace.exp_zero]
      simpa only [hg, Function.comp_def, zero_add, hF0] using hF.tendsto_slope_zero.comp hr'
  let G : Submodule ℝ (ConeOp (Vec d)) :=
    { carrier := {A | coneGenerator C A}
      zero_mem' := by simp [coneGenerator, NormedSpace.exp_zero]
      add_mem' := fun hA hB => hadd _ _ hA hB
      smul_mem' := by
        intro a A hA t x
        rw [smul_smul]
        exact hA (t * a) x }
  refine ⟨G, fun A => Iff.rfl, ?_⟩
  intro A hA
  change coneGenerator C A at hA
  change coneGenerator C A.adjoint
  have hexpinv (Q : ConeOp (Vec d)) : NormedSpace.exp Q * NormedSpace.exp (-Q) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl Q).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]
  intro t x
  have hstar : NormedSpace.exp (t • A.adjoint) = (NormedSpace.exp (t • A)).adjoint := by
    simp only [← ContinuousLinearMap.star_eq_adjoint, NormedSpace.star_exp, star_smul,
      star_trivial]
  rw [hstar]
  constructor
  · intro hx
    apply (hdual x).2
    intro y hy
    have h := (hdual _).1 hx (NormedSpace.exp ((-t) • A) y) ((hA (-t) y).2 hy)
    rw [ContinuousLinearMap.adjoint_inner_left, ← mul_apply_eq_comp,
      neg_smul, hexpinv] at h
    exact h
  · intro hx
    apply (hdual _).2
    intro y hy
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact (hdual x).1 hx _ ((hA t y).2 hy)

/-- Conjugate a generator by the exponential of
another. The generator subspace is closed in finite dimension. Differentiate
the conjugation curve at zero using its scaled difference in the subspace. -/
theorem cone_generators_bracket_closed {d : ℕ} {C : Set (Vec d)}
    (G : Submodule ℝ (ConeOp (Vec d))) (hG : ∀ A, A ∈ G ↔ coneGenerator C A) :
    ∀ A ∈ G, ∀ B ∈ G, opBracket A B ∈ G := by
  intro A hA B hB
  let F : ℝ → ConeOp (Vec d) :=
    (fun t => NormedSpace.exp (t • A) * B) *
      (fun t => NormedSpace.exp (t • (-A)))
  let +nondep : NormedAlgebra ℚ (ConeOp (Vec d)) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hgenA := (hG A).mp hA
  have hgenB := (hG B).mp hB
  have hconj (t : ℝ) : coneGenerator C (F t) := by
    have hcomm : Commute (t • A) (t • (-A)) := by
      change (t • A) * (t • (-A)) = (t • (-A)) * (t • A)
      simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_neg, neg_mul]
    let U : (ConeOp (Vec d))ˣ := {
      val := NormedSpace.exp (t • A)
      inv := NormedSpace.exp (t • (-A))
      val_inv := by
        calc
          NormedSpace.exp (t • A) * NormedSpace.exp (t • (-A)) =
              NormedSpace.exp ((t • A) + (t • (-A))) :=
            (NormedSpace.exp_add_of_commute hcomm).symm
          _ = 1 := by simp
      inv_val := by
        calc
          NormedSpace.exp (t • (-A)) * NormedSpace.exp (t • A) =
              NormedSpace.exp ((t • (-A)) + (t • A)) :=
            (NormedSpace.exp_add_of_commute hcomm.symm).symm
          _ = 1 := by simp }
    have hscale (s : ℝ) :
        s • (U * B * (↑(U⁻¹) : ConeOp (Vec d))) =
          U * (s • B) * (↑(U⁻¹) : ConeOp (Vec d)) := by
      simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_assoc]
    have hexp (s : ℝ) :
        NormedSpace.exp (s • (U * B * (↑(U⁻¹) : ConeOp (Vec d)))) =
          U * NormedSpace.exp (s • B) * (↑(U⁻¹) : ConeOp (Vec d)) := by
      rw [hscale, NormedSpace.exp_units_conj U (s • B)]
    intro s x
    rw [show F t = U * B * (↑(U⁻¹) : ConeOp (Vec d)) by simp [F, U]]
    rw [hexp]
    change (↑U : ConeOp (Vec d))
      (NormedSpace.exp (s • B) ((↑(U⁻¹) : ConeOp (Vec d)) x)) ∈ C ↔ x ∈ C
    have hleft := hgenA t (NormedSpace.exp (s • B) ((↑(U⁻¹) : ConeOp (Vec d)) x))
    have hmid := hgenB s ((↑(U⁻¹) : ConeOp (Vec d)) x)
    have hright : (↑(U⁻¹) : ConeOp (Vec d)) x ∈ C ↔ x ∈ C := by
      change NormedSpace.exp (t • (-A)) x ∈ C ↔ x ∈ C
      have ht := hgenA (-t) x
      simpa [neg_smul] using ht
    exact hleft.trans (hmid.trans hright)
  have hF (t : ℝ) : F t ∈ G := (hG (F t)).2 (hconj t)
  have hEA : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A)) A 0 := by
    simpa using hasDerivAt_exp_smul_const A (0 : ℝ)
  have hEN : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • (-A))) (-A) 0 := by
    simpa using hasDerivAt_exp_smul_const (-A) (0 : ℝ)
  have hprod : HasDerivAt
      (fun t : ℝ => NormedSpace.exp (t • A) * B) (A * B) 0 := by
    simpa using hEA.mul_const B
  have hder : HasDerivAt F (opBracket A B) 0 := by
    simpa [F, opBracket, sub_eq_add_neg] using hprod.mul hEN
  have hquot : Tendsto (fun t : ℝ => t⁻¹ • (F t - F 0))
      (𝓝[≠] 0) (𝓝 (opBracket A B)) := by
    simpa using hder.tendsto_slope_zero
  have hquot_mem : ∀ t, t⁻¹ • (F t - F 0) ∈ G := by
    intro t
    exact G.smul_mem _ (G.sub_mem (hF t) (hF 0))
  have hclosed : IsClosed (G : Set (ConeOp (Vec d))) :=
    G.closed_of_finiteDimensional
  exact hclosed.mem_of_tendsto hquot (Filter.Eventually.of_forall hquot_mem)

/-- The orthogonal cone automorphisms form a
compact group. Minimize the strictly convex squared Euclidean norm on the
convex hull of the orbit of an interior point. The compact convex hull
stays in the interior, and its unique minimizer is fixed. -/
theorem orthogonal_cone_group_fixed_point {d : ℕ} {C : Set (Vec d)} {u : Vec d}
    (hC : ProperCone C u) :
    ∃ w ∈ interior C, ∀ A : ConeOp (Vec d), Isometry A →
      (∀ x, A x ∈ C ↔ x ∈ C) → A w = w := by
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp hC.unit_interior)
  -- Use the centers of radius-r balls contained in C, with a fixed norm bound.
  let K : Set (Vec d) := Metric.closedBall 0 ‖u‖ ∩
    ⋂ z ∈ Metric.closedBall (0 : Vec d) r, (fun x : Vec d => x + z) ⁻¹' C
  have hK (x : Vec d) : x ∈ K ↔ ‖x‖ ≤ ‖u‖ ∧ ∀ z : Vec d, ‖z‖ ≤ r → x + z ∈ C := by
    simp only [K, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, mem_closedBall_zero_iff]
  have hcompact : IsCompact K :=
    (isCompact_closedBall _ _).inter_right
      (isClosed_biInter fun z _ => hC.closed.preimage (continuous_id.add continuous_const))
  have hconvC : Convex ℝ C := fun x hx y hy a b ha hb _ =>
    hC.add_mem _ (hC.smul_mem a ha x hx) _ (hC.smul_mem b hb y hy)
  have hconvex : Convex ℝ K :=
    (convex_closedBall (0 : Vec d) ‖u‖).inter
      (convex_iInter₂ fun z _ => hconvC.translate_preimage_left z)
  have hu : u ∈ K := (hK u).2 ⟨le_rfl, fun z hz =>
    hball (by simpa only [mem_closedBall_iff_norm, add_sub_cancel_left] using hz)⟩
  obtain ⟨w, hw, hmin⟩ := hcompact.exists_isMinOn ⟨u, hu⟩ (continuous_norm.pow 2).continuousOn
  have hwK := (hK w).mp hw
  refine ⟨w, mem_interior_iff_mem_nhds.mpr
    (Metric.nhds_basis_closedBall.mem_iff.mpr ⟨r, hr, ?_⟩), ?_⟩
  · intro y hy
    simpa only [add_comm w, sub_add_cancel] using
      hwK.2 (y - w) (mem_closedBall_iff_norm.mp hy)
  intro A hA hpres
  have hsurj : Function.Surjective A :=
    LinearMap.surjective_of_injective (f := A.toLinearMap) hA.injective
  have hAnorm (x : Vec d) : ‖A x‖ = ‖x‖ := hA.norm_map_of_map_zero A.map_zero x
  have hAw : A w ∈ K := by
    refine (hK _).2 ⟨hAnorm w ▸ hwK.1, ?_⟩
    intro z hz
    obtain ⟨y, rfl⟩ := hsurj z
    rw [hAnorm] at hz
    rw [← map_add]
    exact (hpres _).mpr (hwK.2 y hz)
  -- If A w differs from w, their midpoint has smaller squared norm.
  have hm : ‖w‖ ^ 2 ≤ ‖midpoint ℝ w (A w)‖ ^ 2 :=
    isMinOn_iff.mp hmin _ (hconvex.midpoint_mem hw hAw)
  rw [midpoint_eq_smul_add, invOf_eq_inv, norm_smul] at hm
  norm_num [mul_pow, Real.norm_eq_abs] at hm
  have hpar := parallelogram_law_with_norm ℝ w (A w)
  rw [hAnorm] at hpar
  by_contra hne
  have hpos : 0 < ‖w - A w‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hne)))
  nlinarith only [hm, hpar, hpos]

/-- At the chosen fixed point w every skew
generator vanishes by differentiating its orthogonal exponential orbit.
For a symmetric generator with Aw=0, its exponential fixes w and so is
bounded at all times by the cone-interval estimate. A nonzero real
eigenvalue would yield exponential growth in one time direction. -/
theorem cone_generator_evaluation_kernel {d : ℕ} {C : Set (Vec d)} {w : Vec d}
    (hfixed : ∀ A : ConeOp (Vec d), Isometry A → (∀ x, A x ∈ C ↔ x ∈ C) → A w = w)
    (hbound : ∃ M : ℝ, ∀ g : Vec d ≃ₗ[ℝ] Vec d, ConeOn C g → g w = w → ‖asOperator g‖ ≤ M) :
    (∀ A : ConeOp (Vec d), coneGenerator C A → A.adjoint = -A → A w = 0) ∧
    (∀ A : ConeOp (Vec d), coneGenerator C A → SymmetricOperator A → A w = 0 → A = 0) := by
  let _ : NormedAlgebra ℚ (ConeOp (Vec d)) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hderiv (A : ConeOp (Vec d)) (x : Vec d) (t : ℝ) :
      HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A) x)
        (NormedSpace.exp (t • A) (A x)) t :=
    (ContinuousLinearMap.apply ℝ (Vec d) x).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const A t)
  have hkill (A : ConeOp (Vec d)) (x : Vec d)
      (h : ∀ t : ℝ, NormedSpace.exp (t • A) x = x) : A x = 0 := by
    have hd : HasDerivAt (fun _ : ℝ => x) (A x) 0 := by
      simpa only [zero_smul, NormedSpace.exp_zero, one_apply_eq_self, h] using hderiv A x 0
    exact hd.unique (hasDerivAt_const 0 x)
  constructor
  · intro A hA hskew
    apply hkill A w
    intro t
    have hu : NormedSpace.exp (t • A) ∈ unitary (ConeOp (Vec d)) := by
      apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
      rw [skewAdjoint.mem_iff, star_smul, star_trivial, ContinuousLinearMap.star_eq_adjoint,
        hskew, smul_neg]
    exact hfixed _ ((ContinuousLinearMap.isometry_iff_adjoint_comp_self _).2
      (Unitary.mem_iff.mp hu).1) (hA t)
  · intro A hA hsym hw
    let B (t : ℝ) : ConeOp (Vec d) := NormedSpace.exp (t • A)
    have hBw (t : ℝ) : B t w = w := by
      have hd (s : ℝ) : HasDerivAt (fun t => B t w) 0 s := by
        simpa only [hw, map_zero] using hderiv A w s
      simpa [B, NormedSpace.exp_zero] using
        is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
    obtain ⟨M, hM⟩ := hbound
    have hBnorm (t : ℝ) : ‖B t‖ ≤ M := by
      have hu := NormedSpace.isUnit_exp (t • A)
      let g : Vec d ≃ₗ[ℝ] Vec d := (ContinuousLinearEquiv.ofUnit hu.unit).toLinearEquiv
      have hg : asOperator g = B t := hu.unit_spec
      rw [← hg]
      apply hM g
      · intro x
        change asOperator g x ∈ C ↔ x ∈ C
        rw [hg]
        exact hA t x
      · change asOperator g w = w
        rw [hg, hBw]
    have hBs (t : ℝ) : (B t).adjoint = B t := by
      change star (NormedSpace.exp (t • A)) = NormedSpace.exp (t • A)
      rw [NormedSpace.star_exp, star_smul, star_trivial, ContinuousLinearMap.star_eq_adjoint, hsym]
    have hBpow (t : ℝ) (n : ℕ) : B ((n : ℝ) * t) = B t ^ n := by
      change NormedSpace.exp (((n : ℝ) * t) • A) = _
      rw [← smul_smul, Nat.cast_smul_eq_nsmul, NormedSpace.exp_nsmul]
    have hcontract (t : ℝ) : ‖B t‖ ≤ 1 := by
      by_contra! ht
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M ht
      have hle : ‖B t‖ ^ n ≤ ‖B t‖ ^ (2 ^ n : ℕ) :=
        pow_le_pow_right₀ ht.le n.lt_two_pow_self.le
      have hs := hBnorm ((↑(2 ^ n : ℕ) : ℝ) * t)
      have hsa : IsSelfAdjoint (B t) := ContinuousLinearMap.isSelfAdjoint_iff'.2 (hBs t)
      rw [hBpow, hsa.norm_pow_two_pow] at hs
      exact (hle.trans hs).not_gt hn
    have hBadd (s t : ℝ) : B (s + t) = B s * B t := by
      change NormedSpace.exp ((s + t) • A) = _
      rw [add_smul]
      exact NormedSpace.exp_add_of_commute (((Commute.refl A).smul_left s).smul_right t)
    have hBi (t : ℝ) : Isometry (B t) := by
      apply (AddMonoidHomClass.isometry_iff_norm (B t)).2
      intro x
      have hle (s : ℝ) (y : Vec d) : ‖B s y‖ ≤ ‖y‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans (by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (hcontract s) (norm_nonneg y))
      refine le_antisymm (hle t x) ?_
      have hinv : B (-t) * B t = 1 := by
        rw [← hBadd, neg_add_cancel]
        simp [B, NormedSpace.exp_zero]
      calc
        ‖x‖ = ‖B (-t) (B t x)‖ := by
          change ‖x‖ = ‖(B (-t) * B t) x‖
          rw [hinv, one_apply_eq_self]
        _ ≤ ‖B t x‖ := hle (-t) (B t x)
    have hB1 (t : ℝ) : B t = 1 := by
      have h := (ContinuousLinearMap.isometry_iff_adjoint_comp_self _).mp (hBi (t / 2))
      rw [hBs] at h
      rw [show t = t / 2 + t / 2 by ring, hBadd]
      exact h
    apply ContinuousLinearMap.ext
    intro x
    exact hkill A x (fun t => by change B t x = x; rw [hB1, one_apply_eq_self])

/-- Split each generator into its self-adjoint
and skew-adjoint parts. Evaluation kills the skew part, so its restriction
to the symmetric subspace is a linear bijection. Take the inverse. -/
theorem symmetric_generator_section {d : ℕ} {w : Vec d}
    (G : Submodule ℝ (ConeOp (Vec d))) (hstar : ∀ A ∈ G, A.adjoint ∈ G)
    (hsurj : ∀ x : Vec d, ∃ A ∈ G, A w = x)
    (hskew : ∀ A ∈ G, A.adjoint = -A → A w = 0)
    (hinj : ∀ A ∈ G, SymmetricOperator A → A w = 0 → A = 0) :
    ∃ L : Vec d →ₗ[ℝ] ConeOp (Vec d),
      (∀ x, L x ∈ G ∧ SymmetricOperator (L x) ∧ L x w = x) ∧
      ∀ x A, A ∈ G → SymmetricOperator A → A w = x → L x = A := by
  let S : Submodule ℝ (ConeOp (Vec d)) :=
    { carrier := {A | A ∈ G ∧ SymmetricOperator A}
      zero_mem' := by
        constructor
        · exact G.zero_mem
        · change (0 : ConeOp (Vec d)).adjoint = 0
          simp
      add_mem' := by
        intro A B hA hB
        refine ⟨G.add_mem hA.1 hB.1, ?_⟩
        change (A + B).adjoint = A + B
        rw [map_add, hA.2, hB.2]
      smul_mem' := by
        intro r A hA
        refine ⟨G.smul_mem r hA.1, ?_⟩
        change (r • A).adjoint = r • A
        rw [map_smul, hA.2] }
  let ev : S →ₗ[ℝ] Vec d :=
    { toFun := fun A => (A : ConeOp (Vec d)) w
      map_add' := by intro A B; simp
      map_smul' := by intro r A; simp }
  have hinj' : Function.Injective ev := by
    intro A B h
    apply Subtype.ext
    have hmem : (A : ConeOp (Vec d)) - B ∈ G := G.sub_mem A.property.1 B.property.1
    have hsym : SymmetricOperator ((A : ConeOp (Vec d)) - (B : ConeOp (Vec d))) := by
      change (((A : ConeOp (Vec d)) - (B : ConeOp (Vec d))).adjoint =
        (A : ConeOp (Vec d)) - (B : ConeOp (Vec d)))
      rw [map_sub, A.property.2, B.property.2]
    have hz : ((A : ConeOp (Vec d)) - B) w = 0 := by
      dsimp [ev] at h
      exact sub_eq_zero.mpr h
    have heq := hinj (A - B) hmem hsym hz
    exact sub_eq_zero.mp heq
  have hsurj' : Function.Surjective ev := by
    intro x
    obtain ⟨A, hA, hAw⟩ := hsurj x
    have hskewmem : A - A.adjoint ∈ G := G.sub_mem hA (hstar A hA)
    have hskew_eq : (A - A.adjoint).adjoint = -(A - A.adjoint) := by
      simp [map_sub, ContinuousLinearMap.adjoint_adjoint]
    have hAw' : A.adjoint w = x := by
      have hz := hskew (A - A.adjoint) hskewmem hskew_eq
      have hEq : A w = A.adjoint w := by
        have : A w - A.adjoint w = 0 := by simpa using hz
        exact sub_eq_zero.mp this
      rw [← hEq, hAw]
    let B : ConeOp (Vec d) := (1 / 2 : ℝ) • (A + A.adjoint)
    have hBmem : B ∈ G := G.smul_mem _ (G.add_mem hA (hstar A hA))
    have hBsym : SymmetricOperator B := by
      dsimp [B, SymmetricOperator]
      rw [map_smul, map_add, ContinuousLinearMap.adjoint_adjoint, add_comm]
    refine ⟨⟨B, hBmem, hBsym⟩, ?_⟩
    change (1 / 2 : ℝ) • (A w + A.adjoint w) = x
    rw [hAw, hAw', ← two_smul ℝ x, smul_smul]
    norm_num
  let e : S ≃ₗ[ℝ] Vec d := LinearEquiv.ofBijective ev ⟨hinj', hsurj'⟩
  refine ⟨S.subtype.comp e.symm.toLinearMap, ?_, ?_⟩
  · intro x
    refine ⟨(e.symm x).property.1, (e.symm x).property.2, ?_⟩
    exact e.apply_symm_apply x
  · intro x A hA hAs hAw
    have hA' : (⟨A, hA, hAs⟩ : S) = e.symm x := by
      apply hinj'
      calc
        ev ⟨A, hA, hAs⟩ = x := by simpa [ev] using hAw
        _ = ev (e.symm x) := (e.apply_symm_apply x).symm
    change ((e.symm x : S) : ConeOp (Vec d)) = A
    exact (congrArg Subtype.val hA').symm

/-- Commutativity follows by applying the skew
bracket of Lx and Ly to w. The bracket of a skew element D and Lx is
symmetric, and evaluation gives D x; uniqueness identifies it with
L(D x), which is the derivation identity. -/
theorem generator_commutativity_and_derivations {d : ℕ} {w : Vec d}
    (G : Submodule ℝ (ConeOp (Vec d))) (hbracket : ∀ A ∈ G, ∀ B ∈ G, opBracket A B ∈ G)
    (hskew : ∀ A ∈ G, A.adjoint = -A → A w = 0)
    (L : Vec d →ₗ[ℝ] ConeOp (Vec d))
    (hL : ∀ x, L x ∈ G ∧ SymmetricOperator (L x) ∧ L x w = x)
    (hunique : ∀ x A, A ∈ G → SymmetricOperator A → A w = x → L x = A) :
    (∀ x y, L x y = L y x) ∧
      ∀ x y z v, opBracket (L x) (L y) (L z v) =
        L (opBracket (L x) (L y) z) v + L z (opBracket (L x) (L y) v) := by
  constructor
  · intro x y
    let D : ConeOp (Vec d) := opBracket (L x) (L y)
    have hDmem : D ∈ G := hbracket (L x) (hL x).1 (L y) (hL y).1
    have hDskew : D.adjoint = -D := by
      change star ((L x) * (L y) - (L y) * (L x)) = _
      simp [D, opBracket, ContinuousLinearMap.star_eq_adjoint, star_sub, star_mul,
        (hL x).2.1, (hL y).2.1]
    have hDw : D w = 0 := hskew D hDmem hDskew
    have heval : D w = L x y - L y x := by
      dsimp [D, opBracket]
      simp [(hL x).2.2, (hL y).2.2]
    rw [heval] at hDw
    exact sub_eq_zero.mp hDw
  · intro x y z v
    let D : ConeOp (Vec d) := opBracket (L x) (L y)
    have hDmem : D ∈ G := hbracket (L x) (hL x).1 (L y) (hL y).1
    have hDskew : D.adjoint = -D := by
      change star ((L x) * (L y) - (L y) * (L x)) = _
      simp [D, opBracket, ContinuousLinearMap.star_eq_adjoint, star_sub, star_mul,
        (hL x).2.1, (hL y).2.1]
    have hDw : D w = 0 := hskew D hDmem hDskew
    have hcomm_mem : opBracket D (L z) ∈ G :=
      hbracket D hDmem (L z) (hL z).1
    have hcomm_symm : SymmetricOperator (opBracket D (L z)) := by
      change star (D * (L z) - (L z) * D) = _
      change star D = -D at hDskew
      simp [opBracket, ContinuousLinearMap.star_eq_adjoint, star_sub, star_mul, hDskew, (hL z).2.1]
      abel
    have hcomm_w : opBracket D (L z) w = D z := by
      dsimp [opBracket]
      simp [(hL z).2.2, hDw]
    have heq := hunique (D z) (opBracket D (L z)) hcomm_mem hcomm_symm hcomm_w
    have happly := congrArg (fun T : ConeOp (Vec d) => T v) heq
    change L (D z) v = D (L z v) - L z (D v) at happly
    change D (L z v) = L (D z) v + L z (D v)
    calc
      D (L z v) = (D (L z v) - L z (D v)) + L z (D v) := by abel
      _ = L (D z) v + L z (D v) := by rw [← happly]

/-- Apply the derivation [Lx,Ly] to x² and
expand as an identity in y. Rearrange to 3 Lx L(x²) = 2 Lx³ + L(x³),
where the right side is self-adjoint. Taking adjoints gives the Jordan identity. -/
theorem self_adjoint_derivations_jordan {d : ℕ} (L : Vec d →ₗ[ℝ] ConeOp (Vec d))
    (hsymm : ∀ x, SymmetricOperator (L x)) (hcomm : ∀ x y, L x y = L y x)
    (hder : ∀ x y z v, opBracket (L x) (L y) (L z v) =
      L (opBracket (L x) (L y) z) v + L z (opBracket (L x) (L y) v)) :
    ∀ x y, L x (L (L x x) y) = L (L x x) (L x y) := by
  intro x y
  let A : ConeOp (Vec d) := L x
  let B : ConeOp (Vec d) := L (L x x)
  let C : ConeOp (Vec d) := L (L x (L x x))
  have hrel : (3 : ℝ) • (A * B) = (2 : ℝ) • (A ^ 3) + C := by
    apply ContinuousLinearMap.ext
    intro z
    have hderiv := hder x z x x
    have hfirst := hcomm z x
    have hsecond := hcomm z (L x x)
    have hthird := hcomm z (L x (L x x))
    have hmove := hcomm (opBracket A (L z) x) x
    rw [hmove] at hderiv
    have hstep : A (B z) - C z =
        (2 : ℝ) • (A (A (A z)) - A (B z)) := by
      simpa [A, B, C, opBracket, hfirst, hsecond, hthird, two_smul,
        ContinuousLinearMap.mul_def] using hderiv
    have hpoint : (3 : ℝ) • A (B z) = (2 : ℝ) • A (A (A z)) + C z := by
      calc
        (3 : ℝ) • A (B z) =
            (A (B z) - C z) + (2 : ℝ) • A (B z) + C z := by module
        _ = (2 : ℝ) • (A (A (A z)) - A (B z)) +
            (2 : ℝ) • A (B z) + C z := by rw [hstep]
        _ = (2 : ℝ) • ((A (A (A z)) - A (B z)) + A (B z)) + C z := by
          rw [← smul_add]
        _ = (2 : ℝ) • A (A (A z)) + C z := by simp
    simpa [A, B, C, pow_succ, ContinuousLinearMap.mul_def] using hpoint
  have hA : A.adjoint = A := hsymm x
  have hB : B.adjoint = B := hsymm (L x x)
  have hC : C.adjoint = C := hsymm (L x (L x x))
  have hA3 : (A ^ 3).adjoint = A ^ 3 := by
    rw [show A ^ 3 = A * A * A by norm_num [pow_succ]]
    simp [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp, hA,
      ContinuousLinearMap.comp_assoc]
  have hself3 : ((3 : ℝ) • (A * B)).adjoint = (3 : ℝ) • (A * B) := by
    calc
      ((3 : ℝ) • (A * B)).adjoint = ((2 : ℝ) • (A ^ 3) + C).adjoint :=
        congrArg ContinuousLinearMap.adjoint hrel
      _ = (2 : ℝ) • (A ^ 3) + C := by simp [hA3, hC]
      _ = (3 : ℝ) • (A * B) := hrel.symm
  have hscaled : (3 : ℝ) • (A * B).adjoint = (3 : ℝ) • (A * B) := by
    simpa using hself3
  have hAB : (A * B).adjoint = A * B := by
    have hcancel := congrArg (fun T : ConeOp (Vec d) => (3 : ℝ)⁻¹ • T) hscaled
    simpa [smul_smul] using hcancel
  have hAB' : (A * B).adjoint = B * A := by
    simp [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp, hA, hB]
  have hcommute : A * B = B * A := hAB.symm.trans hAB'
  simpa [A, B] using congrArg (fun T : ConeOp (Vec d) => T y) hcommute

/-- For the recovered EJA, resolve x in a
complete Jordan frame. In that frame exp(Lz) 1 has coefficients exp(zᵢ).
Take zᵢ = log(xᵢ² + ε) and send ε to zero in the closed cone. -/
theorem squares_in_generator_cone {d : ℕ} [EuclideanJordanAlgebra (Vec d)]
    {C : Set (Vec d)} (hclosed : IsClosed C) (hu : (1 : Vec d) ∈ C)
    (L : Vec d →ₗ[ℝ] ConeOp (Vec d)) (hL : ∀ x y, L x y = x * y)
    (hgen : ∀ x, coneGenerator C (L x)) : ∀ x : Vec d, x * x ∈ C := by
  classical
  intro x
  obtain ⟨n, F, lam, hx⟩ := TwoCopies.primitive_spectral_frame x
  have hp (i j : Fin n) : F.p j * F.p i = if j = i then F.p i else 0 := by
    by_cases h : j = i
    · subst j
      simp [F.orthIdem.idem]
    · simp [h, F.orthIdem.orth j i h]
  have hmul (i : Fin n) : (∑ j, lam j • F.p j) * F.p i = lam i • F.p i := by
    rw [Finset.sum_mul]
    simp [smul_mul_assoc, hp]
  have hsquare : x * x = ∑ i, lam i ^ 2 • F.p i := by
    rw [hx, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_comm, mul_smul_comm, hmul]
    simp [smul_smul, pow_two]
  have hexp_eigen (A : Vec d →L[ℝ] Vec d) (v : Vec d) (c : ℝ)
      (hv : A v = c • v) : NormedSpace.exp A v = Real.exp c • v := by
    have hpw : ∀ k : ℕ, (A ^ k) v = c ^ k • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ']
        simp only [mul_apply_eq_comp]
        rw [ih, map_smul, hv]
        simp [pow_succ, smul_smul, mul_comm]
    have hsumA : Summable (fun k : ℕ => ((Nat.factorial k : ℝ)⁻¹) • A ^ k) :=
      NormedSpace.expSeries_summable_of_mem_ball' (𝕂 := ℝ) A
        ((NormedSpace.expSeries_radius_eq_top ℝ (Vec d →L[ℝ] Vec d)).symm ▸ edist_lt_top _ _)
    have hsumc : Summable (fun k : ℕ => ((Nat.factorial k : ℝ)⁻¹) • c ^ k) :=
      NormedSpace.expSeries_summable_of_mem_ball' (𝕂 := ℝ) c
        ((NormedSpace.expSeries_radius_eq_top ℝ ℝ).symm ▸ edist_lt_top _ _)
    calc
      NormedSpace.exp A v = (∑' k : ℕ, ((Nat.factorial k : ℝ)⁻¹) • A ^ k) v := by
        rw [NormedSpace.exp_eq_tsum ℝ]
      _ = ∑' k : ℕ, (((Nat.factorial k : ℝ)⁻¹) • A ^ k) v := by
        simpa using (ContinuousLinearMap.apply ℝ (Vec d) v).map_tsum hsumA
      _ = ∑' k : ℕ, (((Nat.factorial k : ℝ)⁻¹) • c ^ k) • v := by
        apply tsum_congr
        intro k
        rw [smul_apply, hpw k]
        simp [smul_smul]
      _ = (∑' k : ℕ, ((Nat.factorial k : ℝ)⁻¹) • c ^ k) • v :=
        hsumc.tsum_smul_const v
      _ = Real.exp c • v := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  have hposmem (e : ℝ) (he : 0 < e) : x * x + e • (1 : Vec d) ∈ C := by
    let z : Vec d := ∑ i, Real.log (lam i ^ 2 + e) • F.p i
    have hzi (i : Fin n) : z * F.p i = Real.log (lam i ^ 2 + e) • F.p i := by
      dsimp [z]
      rw [Finset.sum_mul]
      simp [smul_mul_assoc, hp]
    have heigen (i : Fin n) : (L z) (F.p i) = Real.log (lam i ^ 2 + e) • F.p i := by
      rw [hL]
      exact hzi i
    have hsum : (∑ i, F.p i) = (1 : Vec d) := F.complete
    have hmem : NormedSpace.exp (L z) (1 : Vec d) ∈ C := by
      simpa using (hgen z 1 (1 : Vec d)).2 hu
    have hcalc : NormedSpace.exp (L z) (1 : Vec d) = x * x + e • (1 : Vec d) := by
      calc
        NormedSpace.exp (L z) (1 : Vec d) = ∑ i, NormedSpace.exp (L z) (F.p i) := by
          rw [← hsum, map_sum]
        _ = ∑ i, Real.exp (Real.log (lam i ^ 2 + e)) • F.p i := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hexp_eigen (L z) (F.p i) (Real.log (lam i ^ 2 + e)) (heigen i)
        _ = ∑ i, (lam i ^ 2 + e) • F.p i := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Real.exp_log (by positivity)]
        _ = x * x + e • (1 : Vec d) := by
          calc
            ∑ i, (lam i ^ 2 + e) • F.p i =
                (∑ i, lam i ^ 2 • F.p i) + (∑ i, e • F.p i) := by
                  simp only [add_smul, Finset.sum_add_distrib]
            _ = (∑ i, lam i ^ 2 • F.p i) + e • (∑ i, F.p i) := by
                  rw [← Finset.smul_sum]
            _ = x * x + e • (1 : Vec d) := by rw [hsquare, hsum]
    rw [← hcalc]
    exact hmem
  have hcont : Tendsto (fun e : ℝ => x * x + e • (1 : Vec d)) (𝓝[>] (0 : ℝ)) (𝓝 (x * x)) := by
    have hc : ContinuousAt (fun e : ℝ => x * x + e • (1 : Vec d)) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact hclosed.mem_of_tendsto hcont
    (Filter.Eventually.mono self_mem_nhdsWithin fun e he => hposmem e he)

/-- Self-duality makes every vector of C pair
nonnegatively with each Jordan idempotent, which is a square already in C.
Read the coefficients in a complete spectral frame and take square roots. -/
theorem dual_cone_elements_are_squares {d : ℕ} [EuclideanJordanAlgebra (Vec d)]
    {C : Set (Vec d)} (hdual : ∀ x, x ∈ C ↔ ∀ y ∈ C, 0 ≤ inner ℝ x y)
    (hsquare : ∀ x : Vec d, x * x ∈ C) : ∀ x ∈ C, Positive x := by
  intro x hx
  apply (TwoCopies.square_cone_selfdual (J := Vec d) x).2
  rintro y ⟨z, rfl⟩
  exact (hdual x).mp hx (z * z) (hsquare z)

/-- Assemble the infinitesimal proof of
Koecher–Vinberg. Build the Jordan product at the fixed interior point and
move the original order unit there by a cone automorphism. -/
theorem koecher_vinberg (harch : ArchimedeanCone V) (hnorm : OrderNorm V)
    (hhom : homogeneous V) (hdual : selfDual V) :
    ∃ A : Object, ∃ e : V ≃ₗ[ℝ] A.V,
      e (orderUnit V) = 1 ∧ ∀ x, 0 ≤ x ↔ Positive (e x) := by
  obtain ⟨I⟩ := self_dual_cone_coordinates hdual
  let E := Vec I.d
  let C := I.cone
  let u := I.equiv (orderUnit V)
  let hcont := I.equiv.toContinuousLinearEquiv
  have hpre : I.equiv ⁻¹' C = {x : V | 0 ≤ x} := Set.ext I.cone_iff
  obtain ⟨hclosed, hinterior⟩ := order_cone_topology harch hnorm
  have hpos (x : V) : I.equiv x ∈ interior C ↔ strictlyPositive x := by
    rw [hinterior x, ← hpre]
    change x ∈ hcont.toHomeomorph ⁻¹' interior C ↔ x ∈ interior (hcont.toHomeomorph ⁻¹' C)
    rw [hcont.toHomeomorph.preimage_interior]
  have hu' : strictlyPositive (orderUnit V) := ⟨1, one_pos, by simp⟩
  have hC : ProperCone C u := by
    refine ⟨?_, ?_, ?_, ?_, ?_, (hpos _).2 hu'⟩
    · rw [← hcont.toHomeomorph.isClosed_preimage]
      change IsClosed (I.equiv ⁻¹' C)
      rwa [hpre]
    · simpa only [map_zero] using (I.cone_iff 0).2 le_rfl
    · intro x hx y hy
      obtain ⟨x, rfl⟩ := I.equiv.surjective x
      obtain ⟨y, rfl⟩ := I.equiv.surjective y
      rw [← map_add]
      exact (I.cone_iff _).2 (OrderUnitSpace.add_nonneg ((I.cone_iff _).1 hx) ((I.cone_iff _).1 hy))
    · intro t ht x hx
      obtain ⟨x, rfl⟩ := I.equiv.surjective x
      rw [← map_smul]
      exact (I.cone_iff _).2 (OrderUnitSpace.smul_nonneg' ht ((I.cone_iff _).1 hx))
    · intro x hx hx'
      obtain ⟨x, rfl⟩ := I.equiv.surjective x
      have hneg : 0 ≤ -x := (I.cone_iff _).1 (by simpa only [map_neg] using hx')
      have hxle : x ≤ 0 := by
        have hl := OrderUnitSpace.neg_le_neg hneg
        simpa only [neg_neg, neg_zero] using hl
      rw [le_antisymm hxle ((I.cone_iff _).1 hx), map_zero]
  have htrans (v : E) (hv : v ∈ interior C) : ∃ g : E ≃ₗ[ℝ] E, ConeOn C g ∧ g u = v := by
    obtain ⟨x, rfl⟩ := I.equiv.surjective v
    obtain ⟨g, hg, hgpos⟩ := hhom x ((hpos x).1 hv)
    refine ⟨(I.equiv.symm.trans g).trans I.equiv, ?_, ?_⟩
    · intro y
      obtain ⟨y, rfl⟩ := I.equiv.surjective y
      change I.equiv (g (I.equiv.symm (I.equiv y))) ∈ C ↔ I.equiv y ∈ C
      rw [I.equiv.symm_apply_apply]
      exact (I.cone_iff _).trans ((hgpos y).trans (I.cone_iff y).symm)
    · simp [u, hg]
  obtain ⟨w, hw, hfixed⟩ := orthogonal_cone_group_fixed_point hC
  obtain ⟨f, hf, hfw⟩ := htrans w hw
  have hwC : ProperCone C w := {hC with unit_interior := hw}
  have hwtrans (v : E) (hv : v ∈ interior C) : ∃ g : E ≃ₗ[ℝ] E, ConeOn C g ∧ g w = v := by
    obtain ⟨g, hg, hgu⟩ := htrans v hv
    refine ⟨f.symm.trans g, ?_, ?_⟩
    · intro y
      exact (hg (f.symm y)).trans (by simpa using (hf (f.symm y)).symm)
    · simp [← hfw, hgu]
  have hbound := nearby_lifts_uniformly_bounded hwC
  have hlim := scaled_limits_generate hC.closed scaled_operator_powers_tendsto
  obtain ⟨G, hG, hstar⟩ := cone_generators_are_adjoint_stable I.self_dual hlim
  have hcompact := compact_lifts_near_unit hwC hbound
  obtain ⟨M, hM⟩ := hbound
  have hMw := hM.self_of_nhds
  obtain ⟨hskew, hinj⟩ := cone_generator_evaluation_kernel hfixed
    ⟨M, fun g hg hgw => (hMw g hg hgw).1⟩
  have hsurj (x : E) : ∃ A ∈ G, A w = x := by
    obtain ⟨r, g, hr, hzero, hg, hmin, hid⟩ :=
      nearest_lifts_converge_to_identity hwC hwtrans hcompact x
    obtain ⟨A, hA, hAw⟩ := nearest_lifts_give_generator hlim x r g hr hzero hg hmin hid
    exact ⟨A, (hG A).2 hA, hAw⟩
  have hsk (A : ConeOp E) (hA : A ∈ G) := hskew A ((hG A).1 hA)
  obtain ⟨L, hL, huniq⟩ := symmetric_generator_section G hstar hsurj hsk
    (fun A hA => hinj A ((hG A).1 hA))
  obtain ⟨hcomm, hder⟩ := generator_commutativity_and_derivations G
    (cone_generators_bracket_closed G hG) hsk L hL huniq
  have hgen (x : E) := (hG (L x)).1 (hL x).1
  let : EuclideanJordanAlgebra E :=
    { mul := fun x y => L x y
      one := w
      mul_comm := hcomm
      add_mul := fun x y z => by change L (x + y) z = _; rw [map_add]; rfl
      smul_mul := fun r x y => by change L (r • x) y = _; rw [map_smul]; rfl
      one_mul := fun x => (hcomm w x).trans (hL x).2.2
      jordan := self_adjoint_derivations_jordan L (fun x => (hL x).2.1) hcomm hder
      inner_assoc := fun x y z => by
        change inner ℝ (L x y) z = inner ℝ y (L x z)
        rw [← ContinuousLinearMap.adjoint_inner_right, (hL x).2.1] }
  let A : Object := { V := E }
  have hsq := squares_in_generator_cone hC.closed (interior_subset hw) L (fun _ _ => rfl) hgen
  refine ⟨A, I.equiv.trans f, hfw, fun x => ?_⟩
  change 0 ≤ x ↔ Positive (f (I.equiv x))
  rw [← I.cone_iff x, ← hf (I.equiv x)]
  exact ⟨dual_cone_elements_are_squares I.self_dual hsq _, fun ⟨y, hy⟩ => hy ▸ hsq y⟩

end TwoCopies.Selectors.Reconstruction
