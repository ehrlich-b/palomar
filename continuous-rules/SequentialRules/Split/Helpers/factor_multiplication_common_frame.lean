module

public import SequentialRules.PhysicsDefinitions


@[expose] public section

noncomputable section
open scoped BigOperators
open EuclideanJordan
open scoped ComplexOrder
namespace SequentialRules.Split.Helpers.Core

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem factor_multiplication_common_frame {n : ℕ} (M : ComplexModel J n) (a b : J) (ha : IsEffect a) (hb : IsEffect b)
    (h : Commute (M.map a) (M.map b)) :
    ∃ (m : ℕ) (F : JordanFrame J m) (u v : Fin m → ℝ),
      (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i) ∧ a = (∑ i, u i • F.p i) ∧ b = ∑ i, v i • F.p i := by
  classical
  have map_jmul (x y : J) :
      M.map (x * y) = (1 / 2 : ℝ) • (M.map x * M.map y + M.map y * M.map x) :=
    M.product x y
  have map_one : M.map 1 = 1 := by
    ext i j
    rw [M.unit, Matrix.one_apply]
  have map_mul {x y : J} (hc : Commute (M.map x) (M.map y)) :
      M.map (x * y) = M.map x * M.map y := by
    rw [map_jmul, ← hc.eq, ← two_smul ℝ, smul_smul]
    norm_num
  have comm_mul {x y : J} (hx : Commute (M.map x) (M.map b))
      (hy : Commute (M.map y) (M.map b)) : Commute (M.map (x * y)) (M.map b) := by
    rw [map_jmul]
    exact ((hx.mul_left hy).add_left (hy.mul_left hx)).smul_left _
  obtain ⟨k, p, l, hp, hp1, hal⟩ := spectral_resolution_complete' a
  let D (f : Fin k → ℝ) : J := ∑ i, f i • p i
  have d_one : D 1 = 1 := by simpa [D] using hp1
  have d_sub (f g : Fin k → ℝ) : D (f - g) = D f - D g := by
    simp only [D, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  have d_smul (c : ℝ) (f : Fin k → ℝ) : D (c • f) = c • D f := by
    simp only [D, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  have d_mul (f g : Fin k → ℝ) : D (f * g) = D f * D g := by
    simp only [D, Pi.mul_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [smul_mul_assoc, mul_smul_comm, hp.idem i, smul_smul]
    · intro j _ hji
      rw [smul_mul_assoc, mul_smul_comm, hp.orth i j hji.symm, smul_zero, smul_zero]
    · simp
  -- Group the spectral idempotents of a by their eigenvalue.
  let S : Finset ℝ := Finset.univ.image l
  let I := ↥S
  let label (i : Fin k) : I := ⟨l i, Finset.mem_image_of_mem l (Finset.mem_univ i)⟩
  let d (t : I) (i : Fin k) : ℝ := if label i = t then 1 else 0
  let q (t : I) : J := D (d t)
  have hqi (t : I) : q t * q t = q t := by
    simp only [q, ← d_mul]
    congr 1
    funext i
    by_cases hi : label i = t <;> simp [d, hi]
  have hqo (s t : I) (hst : s ≠ t) : q s * q t = 0 := by
    have hst' : d s * d t = 0 := by
      funext i
      by_cases hi : label i = s <;> simp [d, hi, hst]
    change D (d s) * D (d t) = 0
    rw [← d_mul, hst']
    simp [D]
  have hqsum (w : I → ℝ) : (∑ t, w t • q t) = D (fun i => w (label i)) := by
    simp only [q, D, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [d, mul_ite, ite_smul, mul_one, mul_zero, zero_smul]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  have hq1 : ∑ t, q t = 1 := by
    simpa only [Pi.one_apply, one_smul] using (hqsum (1 : I → ℝ)).trans d_one
  have haq : a = ∑ t : I, (t : ℝ) • q t := hal.trans (hqsum Subtype.val).symm
  -- Lagrange interpolation shows each grouped idempotent commutes with b in the model.
  have hqc (t : I) : Commute (M.map (q t)) (M.map b) := by
    have hc_one : Commute (M.map (D 1)) (M.map b) := by
      simp only [d_one, map_one, Commute.one_left]
    have hc_l : Commute (M.map (D l)) (M.map b) := by
      simpa only [D, ← hal] using h
    let f (r : ℝ) : Fin k → ℝ := ((t : ℝ) - r)⁻¹ • (l - r • 1)
    have hf (r : ℝ) : Commute (M.map (D (f r))) (M.map b) := by
      simp only [f, d_smul, d_sub, map_smul, map_sub]
      exact (hc_l.sub_left (hc_one.smul_left r)).smul_left _
    have hprod (s : Finset ℝ) : Commute (M.map (D (∏ r ∈ s, f r))) (M.map b) := by
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.prod_empty] using hc_one
      | insert r s hr ih =>
        rw [Finset.prod_insert hr, d_mul]
        exact comm_mul (hf r) ih
    suffices hd : d t = ∏ r ∈ S.erase (t : ℝ), f r by
      simpa only [q, hd] using hprod (S.erase (t : ℝ))
    funext i
    simp only [d, Finset.prod_apply]
    by_cases hi : label i = t
    · rw [if_pos hi]
      symm
      apply Finset.prod_eq_one
      intro r hr
      have hli : l i = (t : ℝ) := congrArg Subtype.val hi
      have htr : (t : ℝ) - r ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hr).1.symm
      simp [f, hli, htr]
    · rw [if_neg hi]
      symm
      have hli : l i ≠ (t : ℝ) := fun hv => hi (Subtype.ext hv)
      have hr : l i ∈ S.erase (t : ℝ) := Finset.mem_erase.mpr ⟨hli, (label i).property⟩
      exact Finset.prod_eq_zero hr (by simp [f])
  let y (t : I) : J := q t * b
  have hbq : b = ∑ t, y t := by
    change b = ∑ t, q t * b
    rw [← Finset.sum_mul, hq1, EuclideanJordanAlgebra.one_mul]
  have hy (t : I) : q t * y t = y t := by
    have hm : M.map (y t) = M.map (q t) * M.map b := map_mul (hqc t)
    have hc : Commute (M.map (q t)) (M.map (y t)) := by
      rw [hm]
      exact (Commute.refl _).mul_right (hqc t)
    apply M.injective
    rw [map_mul hc, hm, ← mul_assoc, ← map_mul (Commute.refl (M.map (q t))), hqi t]
  -- Diagonalize the component of b in each Peirce-one subalgebra.
  have pieces (t : I) :
      ∃ (r : ℕ) (G : JordanFrame ↥(peirceOneSub (hqi t)) r) (v : Fin r → ℝ),
        (⟨y t, hy t⟩ : ↥(peirceOneSub (hqi t))) = ∑ i, v i • G.p i :=
    primitive_spectral_frame _
  choose r G v hv using pieces
  let R (t : I) (i : Fin (r t)) : J := (G t).p i
  have hrone (t : I) (i : Fin (r t)) : q t * R t i = R t i := ((G t).p i).property
  have hrq (t : I) : (∑ i, R t i) = q t := by
    simp only [R, ← AddSubmonoidClass.coe_finsetSum, (G t).complete, coe_one_peirceOneSub]
  have hry (t : I) : y t = ∑ i, v t i • R t i := by
    simpa only [R, AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul] using
      congrArg (fun z : ↥(peirceOneSub (hqi t)) => (z : J)) (hv t)
  let K := Σ t : I, Fin (r t)
  let P (z : K) : J := R z.1 z.2
  have hP : IsOrthIdemFamily P := by
    constructor
    · intro z
      exact congrArg Subtype.val ((G z.1).orthIdem.idem z.2)
    · rintro ⟨s, i⟩ ⟨t, j⟩ hst
      by_cases he : s = t
      · subst t
        exact congrArg Subtype.val ((G s).orthIdem.orth i j (fun hij => hst (by cases hij; rfl)))
      · have hz : q s * R t j = 0 := by
          simpa only [mul_comm] using eigen_one_mul_zero (hqi t) (hrone t j) (hqo t s (Ne.symm he))
        exact eigen_one_mul_zero (hqi s) (hrone s i) hz
  let e : Fin (Fintype.card K) ≃ K := (Fintype.equivFin K).symm
  let F : JordanFrame J (Fintype.card K) := by
    refine ⟨fun i => P (e i), ⟨fun i => hP.idem (e i), ?_⟩, ?_, ?_⟩
    · intro i j hij
      exact hP.orth (e i) (e j) (fun h' => hij (e.injective h'))
    · intro i
      exact isPrimitive_coe_of_peirceOne (hqi (e i).1) ((G (e i).1).primitive (e i).2)
    · rw [Equiv.sum_comp e, Fintype.sum_sigma]
      simp only [P, hrq, hq1]
  let u (i : Fin (Fintype.card K)) : ℝ := ((e i).1 : ℝ)
  let w (i : Fin (Fintype.card K)) : ℝ := v (e i).1 (e i).2
  have hau : a = ∑ i, u i • F.p i := by
    change a = ∑ i, ((e i).1 : ℝ) • P (e i)
    rw [Equiv.sum_comp e (fun z => (z.1 : ℝ) • P z), Fintype.sum_sigma]
    simpa only [P, ← Finset.smul_sum, hrq] using haq
  have hbw : b = ∑ i, w i • F.p i := by
    change b = ∑ i, v (e i).1 (e i).2 • P (e i)
    rw [Equiv.sum_comp e (fun z => v z.1 z.2 • P z), Fintype.sum_sigma]
    simpa only [P, ← hry] using hbq
  have coeff_nonneg (x : J) (hx : Positive x) (c : Fin (Fintype.card K) → ℝ)
      (hxc : x = ∑ i, c i • F.p i) (i : Fin (Fintype.card K)) : 0 ≤ c i := by
    obtain ⟨z, hz⟩ := hx
    have hSoS := (isSoS_iff_exists_sq jmulₗ_comm jmulₗ_jordan jmulₗ_formallyReal
      jmulₗ_inner_assoc (1 : J) jmulₗ_one_mul x).mpr ⟨z, hz.symm⟩
    exact nonneg_coeff_of_isSoS jmulₗ_comm jmulₗ_jordan jmulₗ_inner_assoc
      F.orthIdem.idem F.orthIdem.orth hxc hSoS (F.primitive i).ne_zero
  exact ⟨Fintype.card K, F, u, w, coeff_nonneg a ha.1 u hau, coeff_nonneg b hb.1 w hbw, hau, hbw⟩

end SequentialRules.Split.Helpers.Core
