module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import SequentialRules.Lib.Established


@[expose] public section

noncomputable section
open scoped BigOperators
open EuclideanJordan
namespace SequentialRules.Split

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

/-- sec:eja. Optimize the pairing over the compact automorphism orbit. -/
theorem orbit_commutes (a b : J) :
    ∃ g : J ≃ₗ[ℝ] J, JordanAuto g ∧
      ∀ z : J, g a * (b * z) = b * (g a * z) := by
  classical
  have hc := EuclideanJordanAlgebra.mul_comm (J := J)
  -- Polarize the Jordan identity to show that commutators of left multiplications
  -- are derivations.
  have hlin (r s t w : J) :
      r * ((s * t) * w) + s * ((t * r) * w) + t * ((r * s) * w) =
        (s * t) * (r * w) + (t * r) * (s * w) + (r * s) * (t * w) := by
    let : IsCommJordan J :=
      ⟨fun p q => by simpa only [hc] using (EuclideanJordanAlgebra.jordan p q).symm⟩
    have h := DFunLike.congr_fun (two_nsmul_lie_lmul_lmul_add_add_eq_zero r s t) w
    change (2 : ℕ) • ((r * ((s * t) * w) - (s * t) * (r * w)) +
        (s * ((t * r) * w) - (t * r) * (s * w)) +
        (t * ((r * s) * w) - (r * s) * (t * w))) = 0 at h
    rw [two_nsmul, ← two_smul ℝ] at h
    have hz := (smul_eq_zero.mp h).resolve_left (by norm_num : (2 : ℝ) ≠ 0)
    linear_combination (norm := abel) hz
  let B : J →L[ℝ] J →L[ℝ] J :=
    ((LinearMap.toContinuousLinearMap : (J →ₗ[ℝ] J) ≃ₗ[ℝ] (J →L[ℝ] J)).toLinearMap.comp
      (jmulₗ J)).toContinuousLinearMap
  have hB (x y : J) : B x y = x * y := rfl
  let D (r s : J) : J →L[ℝ] J := (B r).comp (B s) - (B s).comp (B r)
  have hD (r s x : J) : D r s x = r * (s * x) - s * (r * x) := rfl
  have hder (r s : J) : Derivation (D r s).toLinearMap := by
    intro x y
    change D r s (x * y) = D r s x * y + x * D r s y
    have h₁ := hlin r x y s
    have h₂ := hlin s x y r
    simp only [hD, mul_sub, hc] at h₁ h₂ ⊢
    linear_combination (norm := abel) h₁ - h₂
  have hpair (r s x y : J) : inner ℝ (D r s x) y = inner ℝ (D x y r) s := by
    simp only [hD, inner_sub_left]
    congr 1
    · rw [EuclideanJordanAlgebra.inner_assoc r, hc s x,
        EuclideanJordanAlgebra.inner_assoc x, hc r y, real_inner_comm]
    · rw [EuclideanJordanAlgebra.inner_assoc s, hc s y,
        ← EuclideanJordanAlgebra.inner_assoc y, hc r x]
  have hdiag (r s x : J) : inner ℝ (D r s x) x = 0 := by
    rw [hpair, hD, sub_self, inner_zero_left]
  -- The exponential flow preserves the squared norm, since its derivative vanishes.
  let flow (r s : J) (t : ℝ) : J →L[ℝ] J := NormedSpace.exp (t • D r s)
  have hzero (r s x : J) : flow r s 0 x = x := by simp [flow]
  have hflow (r s x : J) (t : ℝ) :
      HasDerivAt (fun u => flow r s u x) (D r s (flow r s t x)) t := by
    simpa [flow] using (hasDerivAt_exp_smul_const' (D r s) t).clm_apply (hasDerivAt_const t x)
  have hnorm (r s x : J) (t : ℝ) : ‖flow r s t x‖ = ‖x‖ := by
    have hd (u : ℝ) : HasDerivAt (fun v => inner ℝ (flow r s v x) (flow r s v x)) 0 u := by
      simpa only [real_inner_comm (D r s (flow r s u x)) (flow r s u x), hdiag, zero_add] using
        (hflow r s x u).inner ℝ (hflow r s x u)
    have he := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
      (fun u => (hd u).deriv) t 0
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa only [hzero, real_inner_self_eq_norm_sq] using he
  -- It suffices to optimize over the isometric Jordan automorphisms.
  let S : Set (J →L[ℝ] J) :=
    {f | f 1 = 1 ∧ (∀ x y, f (x * y) = f x * f y) ∧ ∀ x, ‖f x‖ = ‖x‖}
  have heval (x : J) : Continuous (fun f : J →L[ℝ] J => f x) :=
    (ContinuousLinearMap.apply ℝ J x).continuous
  have hclosed : IsClosed S := by
    simp only [S, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_eq (heval 1) continuous_const).inter
      ((isClosed_iInter fun x => isClosed_iInter fun y => ?_).inter
        (isClosed_iInter fun x => isClosed_eq (heval x).norm continuous_const))
    apply isClosed_eq (heval (x * y))
    simpa only [Function.comp_apply, hB] using (B.continuous.comp (heval x)).clm_apply (heval y)
  have hbounded : Bornology.IsBounded S := by
    refine (Metric.isBounded_closedBall (x := (0 : J →L[ℝ] J)) (r := 1)).subset ?_
    intro f hf
    apply mem_closedBall_zero_iff.mpr
    exact f.opNorm_le_bound zero_le_one (fun x => by rw [one_mul, hf.2.2 x])
  have hK : IsCompact S := Metric.isCompact_of_isClosed_isBounded hclosed hbounded
  have hne : S.Nonempty := ⟨ContinuousLinearMap.id ℝ J, rfl, fun _ _ => rfl, fun _ => rfl⟩
  have hcont : Continuous (fun f : J →L[ℝ] J => inner ℝ (f a) b) :=
    (heval a).inner continuous_const
  obtain ⟨f, hf, hmax⟩ := hK.exists_isMaxOn hne hcont.continuousOn
  have hinj : Function.Injective f := (AddMonoidHomClass.isometry_of_norm f hf.2.2).injective
  let g : J ≃ₗ[ℝ] J := LinearEquiv.ofInjectiveEndo f.toLinearMap hinj
  refine ⟨g, ⟨hf.1, hf.2.1⟩, ?_⟩
  -- Each commutator generates a curve through the maximizing automorphism.
  have hstationary (r s : J) : inner ℝ (D r s (f a)) b = 0 := by
    let p : ℝ → ℝ := fun t => inner ℝ (flow r s t (f a)) b
    have hm (t : ℝ) : p t ≤ p 0 := by
      obtain ⟨k, hk, he⟩ := SequentialRules.derivations_exponentiate (D r s) (hder r s) t
      have he' (x : J) : k x = flow r s t x := he x
      have heS : (flow r s t).comp f ∈ S := by
        refine ⟨?_, ?_, fun x => (hnorm r s (f x) t).trans (hf.2.2 x)⟩
        · simpa only [ContinuousLinearMap.comp_apply, hf.1, ← he'] using hk.1
        · intro x y
          simpa only [ContinuousLinearMap.comp_apply, hf.2.1, ← he'] using hk.2 (f x) (f y)
      simpa only [p, hzero, ContinuousLinearMap.comp_apply] using isMaxOn_iff.mp hmax _ heS
    have hloc : IsLocalMax p 0 := Filter.Eventually.of_forall hm
    apply hloc.hasDerivAt_eq_zero
    simpa only [p, hzero, inner_zero_right, zero_add] using
      (hflow r s (f a) 0).inner ℝ (hasDerivAt_const 0 b)
  -- Test the commutator with its own value using the pairing identity.
  intro z
  change f a * (b * z) = b * (f a * z)
  have hz := hstationary z (D (f a) b z)
  rw [hpair] at hz
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

/-- If left multiplication by x commutes with left multiplication by a diagonal
element with distinct coefficients, x is diagonal in that frame. -/
theorem commuting_diagonal {m : ℕ} (G : JordanFrame J m) (d : Fin m → ℝ)
    (hd : Function.Injective d) (x : J)
    (h : ∀ z : J, x * ((∑ i, d i • G.p i) * z) = (∑ i, d i • G.p i) * (x * z)) :
    Diagonal G.p x := by
  classical
  let a : J := ∑ i, d i • G.p i
  have ha (i : Fin m) : a * G.p i = d i • G.p i := by
    dsimp [a]
    rw [Finset.sum_mul]
    simp only [smul_mul_assoc]
    rw [Finset.sum_eq_single i]
    · simp [G.orthIdem.idem i]
    · intro j _ hji
      simp [G.orthIdem.orth j i hji]
    · simp
  have ha_block (i j : Fin m) (hij : i ≠ j) (y : J)
      (hy : y ∈ Block G i j) : a * y = ((d i + d j) / 2) • y := by
    have hi := hy.1
    have hj := hy.2
    have hz (k : Fin m) (hki : k ≠ i) (hkj : k ≠ j) : G.p k * y = 0 :=
      frame_mul_eq_zero_of_eigen_half G hij hki hkj
        (by simpa [one_div] using hi) (by simpa [one_div] using hj)
    dsimp [a]
    rw [Finset.sum_mul]
    simp only [smul_mul_assoc]
    rw [← Finset.sum_subset (s₂ := Finset.univ) (s₁ := {i, j}) (by simp)
      (by intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [hz k hk.1 hk.2])]
    simp [hij, hi, hj, smul_smul, ← add_smul]
    congr 1
    ring
  have hblock_orth (i j : Fin m) (hij : i ≠ j) (y : J)
      (hy : y ∈ Block G i j) : inner ℝ x y = 0 := by
    have hi := hy.1
    have hAy := ha_block i j hij y hy
    have hcomm := h y
    rw [hAy, mul_smul_comm] at hcomm
    have heig := hcomm.symm
    have hself : inner ℝ (a * (x * y)) (G.p i) =
        inner ℝ (x * y) (a * G.p i) := by
      exact EuclideanJordanAlgebra.inner_assoc a (x * y) (G.p i)
    have hpair : (((d i + d j) / 2) * inner ℝ (x * y) (G.p i)) =
        d i * inner ℝ (x * y) (G.p i) := by
      calc
        ((d i + d j) / 2) * inner ℝ (x * y) (G.p i) =
            inner ℝ (((d i + d j) / 2) • (x * y)) (G.p i) := by
              rw [real_inner_smul_left]
        _ = inner ℝ (a * (x * y)) (G.p i) := by rw [← heig]
        _ = inner ℝ (x * y) (a * G.p i) := hself
        _ = inner ℝ (x * y) (d i • G.p i) := by rw [ha i]
        _ = d i * inner ℝ (x * y) (G.p i) := by rw [real_inner_smul_right]
    have hcoef : d i ≠ (d i + d j) / 2 := by
      intro hc
      apply hij
      apply hd
      nlinarith
    have hpzero : inner ℝ (x * y) (G.p i) = 0 := by
      by_contra hn
      have heq : (d i + d j) / 2 = d i := mul_right_cancel₀ hn hpair
      exact hcoef heq.symm
    have hinner : inner ℝ (x * y) (G.p i) =
        (1 / 2 : ℝ) * inner ℝ x y := by
      calc
        inner ℝ (x * y) (G.p i) = inner ℝ (y * x) (G.p i) := by
          rw [EuclideanJordanAlgebra.mul_comm x y]
        _ = inner ℝ x (y * G.p i) := EuclideanJordanAlgebra.inner_assoc y x (G.p i)
        _ = inner ℝ x ((1 / 2 : ℝ) • y) := by
          rw [EuclideanJordanAlgebra.mul_comm y (G.p i), hi]
        _ = (1 / 2 : ℝ) * inner ℝ x y := by rw [real_inner_smul_right]
    rw [hinner] at hpzero
    nlinarith
  have hatom_block (k i j : Fin m) (hij : i ≠ j) (y : J)
      (hy : y ∈ Block G i j) : inner ℝ (G.p k) y = 0 := by
    have hself (v : J) : inner ℝ (G.p k * G.p k) v =
        inner ℝ (G.p k) (G.p k * v) :=
      EuclideanJordanAlgebra.inner_assoc (G.p k) (G.p k) v
    by_cases hki : k = i
    · subst k
      have heq : inner ℝ (G.p i) y = (1 / 2 : ℝ) * inner ℝ (G.p i) y := by
        calc
          inner ℝ (G.p i) y = inner ℝ (G.p i * G.p i) y := by rw [G.orthIdem.idem i]
          _ = inner ℝ (G.p i) (G.p i * y) := hself y
          _ = (1 / 2 : ℝ) * inner ℝ (G.p i) y := by
            rw [hy.1, real_inner_smul_right]
      nlinarith
    · by_cases hkj : k = j
      · subst k
        have heq : inner ℝ (G.p j) y = (1 / 2 : ℝ) * inner ℝ (G.p j) y := by
          calc
            inner ℝ (G.p j) y = inner ℝ (G.p j * G.p j) y := by rw [G.orthIdem.idem j]
            _ = inner ℝ (G.p j) (G.p j * y) := hself y
            _ = (1 / 2 : ℝ) * inner ℝ (G.p j) y := by
              rw [hy.2, real_inner_smul_right]
        nlinarith
      · have hz : G.p k * y = 0 := frame_mul_eq_zero_of_eigen_half G hij
          hki hkj
          (by simpa [one_div] using hy.1) (by simpa [one_div] using hy.2)
        calc
          inner ℝ (G.p k) y = inner ℝ (G.p k * G.p k) y := by rw [G.orthIdem.idem k]
          _ = inner ℝ (G.p k) (G.p k * y) := hself y
          _ = 0 := by rw [hz]; simp
  let c : Fin m → ℝ := fun i => inner ℝ x (G.p i) / inner ℝ (G.p i) (G.p i)
  let s : J := ∑ i, c i • G.p i
  have hden (i : Fin m) : inner ℝ (G.p i) (G.p i) ≠ 0 := by
    intro he
    exact (G.primitive i).ne_zero (inner_self_eq_zero.mp he)
  have horth (i j : Fin m) (hij : i ≠ j) : inner ℝ (G.p i) (G.p j) = 0 := by
    have h := EuclideanJordanAlgebra.inner_assoc (G.p i) (G.p i) (G.p j)
    rw [G.orthIdem.idem i, G.orthIdem.orth i j hij] at h
    simpa using h
  have hs_atom (j : Fin m) : inner ℝ s (G.p j) = inner ℝ x (G.p j) := by
    dsimp [s, c]
    rw [sum_inner]
    simp only [real_inner_smul_left]
    rw [Finset.sum_eq_single j]
    · exact div_mul_cancel₀ _ (hden j)
    · intro i _ hij
      simp [horth i j hij]
    · simp
  let r : J := x - s
  have hr_atom (j : Fin m) : inner ℝ r (G.p j) = 0 := by
    dsimp [r]
    rw [inner_sub_left, hs_atom]
    simp
  have hr_block (i j : Fin m) (hij : i ≠ j) (y : J)
      (hy : y ∈ Block G i j) : inner ℝ r y = 0 := by
    dsimp [r, s]
    rw [inner_sub_left]
    have hs_y : inner ℝ (∑ k, c k • G.p k) y = 0 := by
      rw [sum_inner]
      simp only [real_inner_smul_left]
      apply Finset.sum_eq_zero
      intro k _
      rw [hatom_block k i j hij y hy]
      simp
    rw [hs_y, hblock_orth i j hij y hy]
    simp
  have hr_all : ∀ y : J, inner ℝ r y = 0 := by
    intro y
    have hspan := SequentialRules.frame_peirce_span G
    have hy : y ∈ Submodule.span ℝ
        ({z | ∃ i, z = G.p i} ∪ {z | ∃ i j, i ≠ j ∧ z ∈ Block G i j}) := by
      rw [hspan]
      exact Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem z hz =>
        rcases hz with hz | hz
        · rcases hz with ⟨i, rfl⟩
          exact hr_atom i
        · rcases hz with ⟨i, j, hij, hz⟩
          exact hr_block i j hij z hz
    | zero => simp
    | add u v hu hv hu' hv' =>
        rw [inner_add_right, hu', hv']
        simp
    | smul t u hu hu' =>
        rw [real_inner_smul_right, hu']
        simp
  have hr0 : r = 0 := inner_self_eq_zero.mp (hr_all r)
  refine ⟨c, ?_⟩
  dsimp [r, s] at hr0 ⊢
  exact sub_eq_zero.mp hr0

/-- sec:eja. Recover atoms from distinct spectral values. -/
theorem identify_diagonal_atoms {n m : ℕ} (F : JordanFrame J n) (G : JordanFrame J m)
    (c : Fin n → ℝ) (hc : Function.Injective c)
    (g : J ≃ₗ[ℝ] J) (hg : JordanAuto g)
    (h : Diagonal G.p (g (∑ i, c i • F.p i))) :
    ∃ e : Fin n ≃ Fin m, ∀ i, g (F.p i) = G.p (e i) := by
  classical
  obtain ⟨d, hd⟩ := h
  let a : J := ∑ j, d j • G.p j
  change g (∑ i, c i • F.p i) = a at hd
  let p : Fin n → J := fun i => g (F.p i)
  have hp : ∑ i, p i = 1 := by
    change (∑ i, g (F.p i)) = 1
    rw [← map_sum, F.complete, hg.1]
  have hne (i : Fin n) : p i ≠ 0 := by
    intro hi
    exact (F.primitive i).ne_zero (g.injective (hi.trans g.map_zero.symm))
  have weighted_mul {k : ℕ} (A : JordanFrame J k) (s : Finset (Fin k))
      (l : Fin k → ℝ) (i : Fin k) (hi : i ∈ s) :
      (∑ j ∈ s, l j • A.p j) * A.p i = l i • A.p i := by
    rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i hi]
    · rw [smul_mul_assoc, A.orthIdem.idem i]
    · intro j _ hji
      rw [smul_mul_assoc, A.orthIdem.orth j i hji, smul_zero]
  let L : Module.End ℝ J := jmulₗ J a
  have hLp (i : Fin n) : p i ∈ L.eigenspace (c i) := by
    rw [Module.End.mem_eigenspace_iff]
    change a * g (F.p i) = c i • g (F.p i)
    rw [← hd, ← hg.2, weighted_mul F _ c i (Finset.mem_univ i), map_smul]
  have hLG (j : Fin m) : G.p j ∈ L.eigenspace (d j) := by
    rw [Module.End.mem_eigenspace_iff]
    exact weighted_mul G _ d j (Finset.mem_univ j)
  -- Group the two decompositions of the unit by eigenvalue.
  let S : Finset ℝ := Finset.univ.image c ∪ Finset.univ.image d
  let U : ℝ → J := fun r => ∑ i ∈ Finset.univ.filter (fun i => c i = r), p i
  let V : ℝ → J := fun r => ∑ j ∈ Finset.univ.filter (fun j => d j = r), G.p j
  have hcS (i : Fin n) : c i ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem c (Finset.mem_univ i))
  have hdS (j : Fin m) : d j ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem d (Finset.mem_univ j))
  have hUV : ∀ r ∈ S, U r = V r := by
    refine (iSupIndep_iff_finsetSum_eq_imp_eq L.eigenspace).mp L.eigenspaces_iSupIndep S U V ?_ ?_
    · intro r _
      constructor <;> apply Submodule.sum_mem
      · intro i hi
        simpa only [(Finset.mem_filter.mp hi).2] using hLp i
      · intro j hj
        simpa only [(Finset.mem_filter.mp hj).2] using hLG j
    · dsimp only [U, V]
      rw [Finset.sum_fiberwise_of_maps_to (fun i _ => hcS i) p,
        Finset.sum_fiberwise_of_maps_to (fun j _ => hdS j) G.p, hp, G.complete]
  have hsum (i : Fin n) : p i = V (c i) := by
    rw [← hUV (c i) (hcS i)]
    symm
    apply Finset.sum_eq_single_of_mem i (by simp)
    intro k hk hki
    exact (hki (hc (Finset.mem_filter.mp hk).2)).elim
  -- Use the one-dimensional Peirce-one space of F.p i to identify its matching atom.
  have hmatch (i : Fin n) : ∃ j : Fin m, d j = c i ∧ p i = G.p j := by
    have hsome : (Finset.univ.filter fun j => d j = c i).Nonempty := by
      apply Finset.nonempty_of_ne_empty
      intro hempty
      exact hne i ((hsum i).trans (by simp [V, hempty]))
    obtain ⟨j, hj⟩ := hsome
    have hmul : p i * G.p j = G.p j := by
      rw [hsum i]
      simpa only [V, one_smul] using weighted_mul G _ (fun _ => 1) j hj
    have hx : g.symm (G.p j) ∈ frameBlockRaw F i i := by
      have hz : F.p i * g.symm (G.p j) = g.symm (G.p j) := by
        apply g.injective
        simpa only [hg.2, LinearEquiv.apply_symm_apply] using hmul
      simpa [frameBlockRaw, blockCoef] using hz
    rw [frameBlockRaw_self_eq_span] at hx
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hx
    have hr' : r • p i = G.p j := by
      simpa only [map_smul, LinearEquiv.apply_symm_apply] using congrArg g hr
    have hr1 : r = 1 := by
      apply (smul_left_inj (G.primitive j).ne_zero).mp
      calc
        r • G.p j = (r • p i) * G.p j := by rw [smul_mul_assoc, hmul]
        _ = (1 : ℝ) • G.p j := by rw [one_smul, hr', G.orthIdem.idem j]
    exact ⟨j, (Finset.mem_filter.mp hj).2, by simpa only [hr1, one_smul] using hr'⟩
  choose f hval hf using hmatch
  have hf_inj : Function.Injective f := by
    intro i k hik
    exact hc (by rw [← hval i, ← hval k, hik])
  -- Completeness rules out any unmatched atom of G.
  have hf_surj : Function.Surjective f := by
    intro j
    by_contra hj
    have hz : (∑ i, p i) * G.p j = 0 := by
      rw [Finset.sum_mul]
      apply Finset.sum_eq_zero
      intro i _
      rw [hf i, G.orthIdem.orth _ _ (fun h => hj ⟨i, h⟩)]
    rw [hp, EuclideanJordanAlgebra.one_mul] at hz
    exact (G.primitive j).ne_zero hz
  exact ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, hf⟩

/-- sec:eja. Match differently indexed frames before comparing their sizes. -/
theorem match_frames {n m : ℕ} (F : JordanFrame J n) (G : JordanFrame J m) :
    ∃ g : J ≃ₗ[ℝ] J, JordanAuto g ∧ ∃ e : Fin n ≃ Fin m, ∀ i, g (F.p i) = G.p (e i) := by
  let c (i : Fin n) : ℝ := i.val
  let d (i : Fin m) : ℝ := i.val
  have hc : Function.Injective c := by
    intro i j hij
    apply Fin.ext
    change (i.val : ℝ) = (j.val : ℝ) at hij
    exact_mod_cast hij
  have hd : Function.Injective d := by
    intro i j hij
    apply Fin.ext
    change (i.val : ℝ) = (j.val : ℝ) at hij
    exact_mod_cast hij
  obtain ⟨g, hg, h⟩ := orbit_commutes (∑ i, c i • F.p i) (∑ i, d i • G.p i)
  exact ⟨g, hg, identify_diagonal_atoms F G c hc g hg (commuting_diagonal G d hd _ h)⟩

/-- sec:eja. The equal-index case of frame matching. -/
theorem frame_conjugacy (hJ : Simple J) {n : ℕ} (F G : JordanFrame J n) : ∃ g : J ≃ₗ[ℝ] J, JordanAuto g ∧ ∃ σ : Equiv.Perm (Fin n), ∀ i, g (F.p i) = G.p (σ i) := by
  exact match_frames F G

/-- sec:eja. Complete an orthogonal family and refine it to primitives. -/
theorem orthogonal_family_refines {n : ℕ} (p : Fin n → J) (hp : IsOrthIdemFamily p)
    (hn : ∀ i, p i ≠ 0) : ∃ m, Nonempty (JordanFrame J m) ∧ n ≤ m := by
  classical
  let s : J := ∑ i, p i
  have hsum_mul (i : Fin n) : p i * s = p i := by
    dsimp [s]
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · simp [hp.idem i]
    · intro j hj hji
      rw [hp.orth i j (Ne.symm hji)]
    · simp
  have hs : Idempotent s := by
    have hsum_mul' (i : Fin n) : p i * (∑ j, p j) = p i := by
      simpa only [s] using hsum_mul i
    change (∑ i, p i) * (∑ i, p i) = ∑ i, p i
    rw [Finset.sum_mul]
    simp_rw [hsum_mul']
  have hs' : s * s = s := hs
  have hone (x : J) : x * (1 : J) = x := by
    rw [EuclideanJordanAlgebra.mul_comm, EuclideanJordanAlgebra.one_mul]
  let u : J := 1 - s
  have hu : Idempotent u := by
    change (1 - s) * (1 - s) = 1 - s
    calc
      (1 - s) * (1 - s) = (1 : J) * (1 - s) - s * (1 - s) := by rw [sub_mul]
      _ = (1 - s) - (s - s * s) := by rw [EuclideanJordanAlgebra.one_mul, mul_sub, hone, hs']
      _ = 1 - s := by rw [hs']; abel
  have hpu (i : Fin n) : p i * u = 0 := by
    dsimp [u]
    rw [mul_sub, hone, hsum_mul, sub_self]
  let c : Option (Fin n) → J := fun i => i.elim u p
  have hc : IsOrthIdemFamily c := by
    refine ⟨?_, ?_⟩
    · intro i
      cases i with
      | none =>
        change u * u = u
        exact hu
      | some i => simpa [c] using hp.idem i
    · intro i j hij
      cases i with
      | none =>
        cases j with
        | none => exact (hij rfl).elim
        | some j =>
          have h : u * p j = 0 := by rw [EuclideanJordanAlgebra.mul_comm]; exact hpu j
          simpa [c] using h
      | some i =>
        cases j with
        | none => simpa [c] using hpu i
        | some j =>
          have hij' : i ≠ j := by
            intro h
            exact hij (congrArg Option.some h)
          simpa [c] using hp.orth i j hij'
  have pieces (i : Option (Fin n)) :
      ∃ (k : ℕ) (q : Fin k → J), IsOrthIdemFamily q ∧
        (∀ j, IsPrimitive (q j)) ∧ (∀ j, c i * q j = q j) ∧ (∑ j, q j) = c i := by
    by_cases hi : c i = 0
    · refine ⟨0, Fin.elim0, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
      · intro j
        exact Fin.elim0 j
      · intro j k hjk
        exact Fin.elim0 j
      · intro j
        exact Fin.elim0 j
      · intro j
        exact Fin.elim0 j
      · simp [hi]
    · exact SequentialRules.idempotent_has_primitive_frame (hc.idem i) hi
  choose k q hq hprim hone' htotal using pieces
  let I := Σ i : Option (Fin n), Fin (k i)
  let r : I → J := fun t => q t.1 t.2
  have hr : IsOrthIdemFamily r := by
    refine ⟨?_, ?_⟩
    · intro t
      exact (hq t.1).idem t.2
    · intro s t hst
      obtain ⟨i, a⟩ := s
      obtain ⟨j, b⟩ := t
      by_cases hij : i = j
      · subst j
        apply (hq i).orth a b
        intro hab
        apply hst
        cases hab
        rfl
      · have hci : c i * q j b = 0 := by
          have h := eigen_one_mul_zero (hc.idem j) (hone' j b)
            (hc.orth j i (Ne.symm hij))
          simpa only [EuclideanJordanAlgebra.mul_comm] using h
        exact eigen_one_mul_zero (hc.idem i) (hone' i a) hci
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  have hframe : Nonempty (JordanFrame J (Fintype.card I)) := by
    refine ⟨⟨fun i => r (e i), ?_, ?_, ?_⟩⟩
    · exact ⟨fun i => hr.idem (e i), fun i j hij =>
        hr.orth (e i) (e j) (fun h => hij (e.injective h))⟩
    · intro i
      exact hprim (e i).1 (e i).2
    · rw [Equiv.sum_comp e, Fintype.sum_sigma]
      simp only [r]
      simp_rw [htotal]
      rw [Fintype.sum_option]
      simp only [c, Option.elim_none, Option.elim_some]
      dsimp [u, s]
      abel
  have hpos : ∀ i : Fin n, 0 < k (some i) := by
    intro i
    by_contra hk
    have hk0 : k (some i) = 0 := Nat.eq_zero_of_not_pos hk
    have hz : p i = 0 := by
      have hsum0 : (∑ j : Fin (k (some i)), q (some i) j) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hlt : j.val < 0 := by simpa [hk0] using j.isLt
        have hfalse : False := by omega
        exact hfalse.elim
      have h := htotal (some i)
      rw [hsum0] at h
      simpa [c] using h.symm
    exact hn i hz
  have hinj : Function.Injective (fun i : Fin n =>
      (⟨some i, (⟨0, hpos i⟩ : Fin (k (some i)))⟩ : I)) := by
    intro i j h
    exact Option.some.inj (congrArg (fun t : I => t.1) h)
  have hle : n ≤ Fintype.card I := by
    have hh : Fintype.card (Fin n) ≤ Fintype.card I :=
      Fintype.card_le_of_injective _ hinj
    simpa only [Fintype.card_fin] using hh
  exact ⟨Fintype.card I, hframe, hle⟩

/-- sec:eja. Compare the frame to a refinement of each orthogonal family. -/
theorem frame_rank {n : ℕ} (F : JordanFrame J n) : n = EuclideanJordan.rank J := by
  apply le_antisymm F.card_le_rank
  apply csSup_le ⟨0, zero_mem_orthIdemCards⟩
  intro k hk
  obtain ⟨p, hp, hn⟩ := hk
  obtain ⟨m, ⟨G⟩, hkm⟩ := orthogonal_family_refines p hp hn
  obtain ⟨_, _, e, _⟩ := match_frames G F
  have hmn : m = n := by simpa using Fintype.card_congr e
  exact hmn ▸ hkm


end SequentialRules.Split
