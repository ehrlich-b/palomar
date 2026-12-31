module

public import SequentialRules.Master.Differential
public import SequentialRules.Split.Foundation.FrameCalculus


@[expose] public section

noncomputable section
open EuclideanJordan
namespace SequentialRules.Master

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem twist_effect {n : ℕ} (F : JordanFrame J n) (r : Fin n → ℝ)
    (hr : ∀ i, r i ≤ 0) : IsEffect (twistElt F r) ∧ StrictPositive (twistElt F r) := by
  let C : COS J n := ⟨F.p, F.p_ne_zero, F.orthIdem.idem, F.orthIdem.orth, F.complete⟩
  refine ⟨Split.cos_partial_effects C (fun i => Real.exp (r i))
    (fun i => ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (hr i)⟩) Finset.univ,
    Real.exp (-‖r‖), Real.exp_pos _, ?_⟩
  have hsub : twistElt F r - Real.exp (-‖r‖) • (1 : J) =
      ∑ i, (Real.exp (r i) - Real.exp (-‖r‖)) • F.p i := by
    simp only [twistElt, sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, F.complete]
  unfold Below
  rw [hsub]
  apply (square_cone_selfdual _).mpr
  intro y hy
  rw [sum_inner]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [real_inner_smul_left]
  have h : |r i| ≤ ‖r‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm r i
  exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (abs_le.mp h).1))
    ((square_cone_selfdual _).mp ⟨_, F.orthIdem.idem i⟩ y hy)

omit [FiniteDimensional ℝ J] in
theorem twist_add {n : ℕ} (F : JordanFrame J n) (r s : Fin n → ℝ) :
    twistElt F (r + s) = twistElt F r * twistElt F s := by
  unfold twistElt
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [Pi.add_apply, Real.exp_add, smul_mul_assoc, mul_smul_comm, F.orthIdem.idem, smul_smul]
  · intro j _ hji
    rw [smul_mul_assoc, mul_smul_comm, F.orthIdem.orth i j hji.symm, smul_zero, smul_zero]
  · simp

/-- Shift all coordinates by the same amount to reach the negative cone.
The scalar action is trivial, so two different shifts give the same map. -/
theorem extend_cone_action (P : SequentialProduct J) {n : ℕ} (F : JordanFrame J n)
    (hAuto : ∀ a, IsEffect a → StrictPositive a →
      ∃ g : J ≃ₗ[ℝ] J, JordanAuto g ∧ (∀ x, g x = theta P a x) ∧
        ∀ b, IsEffect b → P.sp a b = Q (sqrt a) (g b))
    (hFix : ∀ (C : COS J n) (a y : J), IsEffect a → StrictPositive a →
      Diagonal C.p a → Diagonal C.p y → theta P a y = y)
    (hCont : ∀ x, ContinuousOn (fun a => theta P a x) {a | IsEffect a ∧ StrictPositive a})
    (hComp : ∀ (C : COS J n) (a b x : J), IsEffect a → IsEffect b →
      StrictPositive a → StrictPositive b → Diagonal C.p a → Diagonal C.p b →
      theta P (a * b) x = theta P a (theta P b x) ∧
      theta P a (theta P b x) = theta P b (theta P a x))
    (hScalar : ∀ q b : J, Idempotent q → q*b = 0 → ∀ t : ℝ, 0 < t →
      IsEffect (t • q+b) → StrictPositive (t • q+b) →
      ∀ y, q*y = y → theta P (t • q+b) y = y) : Nonempty (FrameAction P F) := by
  let C : COS J n := ⟨F.p, F.p_ne_zero, F.orthIdem.idem, F.orthIdem.orth, F.complete⟩
  let T := fun r => theta P (twistElt F r)
  have hd (r : Fin n → ℝ) : Diagonal C.p (twistElt F r) := ⟨fun i => Real.exp (r i), rfl⟩
  have comp (r s : Fin n → ℝ) (hr : ∀ i, r i ≤ 0) (hs : ∀ i, s i ≤ 0) (x : J) :
      T (r+s) x = T r (T s x) := by
    obtain ⟨ha, hi⟩ := twist_effect F r hr
    obtain ⟨hb, hj⟩ := twist_effect F s hs
    dsimp only [T]
    rw [twist_add]
    exact (hComp C _ _ x ha hb hi hj (hd r) (hd s)).1
  have scalar (c : ℝ) (hc : c ≤ 0) (x : J) : T (fun _ => c) x = x := by
    have h := twist_effect F (fun _ => c) (fun _ => hc)
    have he : twistElt F (fun _ => c) = Real.exp c • (1 : J) + 0 := by
      rw [twistElt, ← Finset.smul_sum, F.complete, add_zero]
    dsimp only [T]
    rw [he] at h ⊢
    exact hScalar 1 0 (EuclideanJordanAlgebra.one_mul _) (mul_zero _) _
      (Real.exp_pos _) h.1 h.2 x (EuclideanJordanAlgebra.one_mul _)
  let v (r : Fin n → ℝ) : Fin n → ℝ := fun _ => -‖r‖
  let w (r : Fin n → ℝ) := r + v r
  have hv (r : Fin n → ℝ) (i : Fin n) : v r i ≤ 0 := neg_nonpos.mpr (norm_nonneg _)
  have hw (r : Fin n → ℝ) (i : Fin n) : w r i ≤ 0 := by
    have hi : |r i| ≤ ‖r‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm r i
    change r i + -‖r‖ ≤ 0
    rw [← sub_eq_add_neg]
    exact sub_nonpos.mpr (abs_le.mp hi).2
  have shift (r s : Fin n → ℝ) (hr : ∀ i, r i ≤ 0) (x : J) : T (r+v s) x = T r x := by
    rw [comp r _ hr (hv s), show T (v s) x = x from scalar _ (neg_nonpos.mpr (norm_nonneg s)) x]
  have hm (r s : Fin n → ℝ) (x : J) : T (w (r+s)) x = T (w r) (T (w s) x) := by
    have hsum (i : Fin n) : (w r + w s) i ≤ 0 := add_nonpos (hw r i) (hw s i)
    rw [← comp _ _ (hw r) (hw s), ← shift _ (r+s) hsum, ← shift _ r (hw (r+s)),
      ← shift (w (r+s) + v r) s (fun i => add_nonpos (hw (r+s) i) (hv r i))]
    apply congrArg (fun z => T z x)
    dsimp only [w]
    abel
  choose g hg he _hsp using fun r => hAuto _ (twist_effect F (w r) (hw r)).1
    (twist_effect F (w r) (hw r)).2
  let A (r : Fin n → ℝ) := (g r).toLinearMap.toContinuousLinearMap
  have hA (r : Fin n → ℝ) (x : J) : A r x = T (w r) x := he r x
  refine ⟨⟨A, ?_, ?_, ?_, ?_, fun r => (hg r).2, ?_, ?_⟩⟩
  · rw [continuous_clm_apply]
    intro x
    have ha : Continuous fun r => twistElt F (w r) := by
      unfold twistElt
      apply continuous_finsetSum
      intro i _
      change Continuous (fun r : Fin n → ℝ => Real.exp (r i + -‖r‖) • F.p i)
      fun_prop
    simp only [hA]
    exact (hCont x).comp_continuous ha (fun r => twist_effect F _ (hw r))
  · ext x
    rw [hA, show w 0 = (fun _ => 0) by ext i; simp [w, v], scalar _ le_rfl]
    rfl
  · intro r s
    ext x
    rw [ContinuousLinearMap.comp_apply, hA, hA, hA, hm]
  · intro r hr x
    exact (hA r x).trans (shift r r hr x)
  · intro r i
    obtain ⟨ha, hi⟩ := twist_effect F _ (hw r)
    rw [hA]
    apply hFix C _ _ ha hi (hd _)
    exact ⟨fun j => if j = i then 1 else 0, by simp [C, ite_smul]⟩
  · intro r i j hij hrij x hx
    let q := F.p i + F.p j
    let a := twistElt F (w r)
    let c := Real.exp (w r i)
    have hq : q * q = q := by
      simp only [q, add_mul, mul_add, F.orthIdem.idem, F.orthIdem.orth i j hij,
        F.orthIdem.orth j i hij.symm, add_zero, zero_add]
    have hqx : q * x = x := by
      dsimp only [q]
      rw [add_mul, hx.1, hx.2, ← add_smul]
      norm_num
    have hqa : q * a = c • q := by
      have eig (k : Fin n) : F.p k * a = Real.exp (w r k) • F.p k := by
        dsimp only [a, twistElt]
        rw [Finset.mul_sum, Finset.sum_eq_single k]
        · rw [mul_smul_comm, F.orthIdem.idem]
        · intro l _ hl
          rw [mul_smul_comm, F.orthIdem.orth k l hl.symm, smul_zero]
        · simp
      have he : w r i = w r j := by simp only [w, v, Pi.add_apply, hrij]
      simp only [q, c, add_mul, eig, he, smul_add]
    have hz : q * (a - c • q) = 0 := by rw [mul_sub, hqa, mul_smul_comm, hq, sub_self]
    have he : c • q + (a - c • q) = a := by abel
    obtain ⟨ha, hi⟩ := twist_effect F _ (hw r)
    have hf := hScalar q (a - c • q) hq hz c (Real.exp_pos _)
      (he.symm ▸ (show IsEffect a from ha)) (he.symm ▸ (show StrictPositive a from hi)) x hqx
    rw [he] at hf
    exact (hA r x).trans hf

end SequentialRules.Master
