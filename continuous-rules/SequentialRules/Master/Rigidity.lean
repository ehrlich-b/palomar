module

public import SequentialRules.Master.Generator
public import SequentialRules.Master.Coordinates


@[expose] public section

noncomputable section
open EuclideanJordan
namespace SequentialRules.Master

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

/-- Triviality of the skew centre forces the entire differential to vanish. -/
theorem model_differential_zero {K : Type} [NonAssocRing K] [StarRing K]
    [Module ℝ K] [Nontrivial K] {m : ℕ} (M : MatrixModel J K (· * ·) star 1 m)
    (hreal : ∀ x : K, star x = x → ∃ r : ℝ, x = r • (1 : K))
    (hsize : (∀ x y : K, x ≠ 0 → ∃ c : ℝ, y = c • x) ∨ 3 ≤ m)
    (center : ∀ γ : K, γ = -star γ → (∀ z, γ * z = z * γ) → γ = 0)
    {n : ℕ} (F : JordanFrame J n)
    (D : (Fin n → ℝ) →L[ℝ] (J →L[ℝ] J)) (hD : FrameDifferential F D) (r : Fin n → ℝ) :
    D r = 0 := by
  obtain ⟨hmn, N, hN⟩ := labelled_model M hreal F
  have hsize' : (∀ x y : K, x ≠ 0 → ∃ c : ℝ, y = c • x) ∨ 3 ≤ n :=
    hsize.imp_right fun h => h.trans hmn.le
  obtain ⟨γ, him, hc, hgen⟩ := frame_generator F hsize' N.map N.injective hN
    N.product (fun x => Matrix.IsHermitian.ext ((N.range _).mp ⟨x, rfl⟩))
    (fun X hX => (N.range X).mpr hX.apply) D hD
  have hz := center γ him hc
  have hker : Submodule.span ℝ ({x | ∃ i, x = F.p i} ∪
      {x | ∃ i j, i ≠ j ∧ x ∈ Block F i j}) ≤ (D r).toLinearMap.ker := by
    apply Submodule.span_le.mpr
    rintro x (⟨i, rfl⟩ | ⟨i, j, hij, hx⟩)
    · exact hD.2.1 r i
    · change D r x = 0
      have hs : coordSlot star i j (0 : K) = 0 := by
        ext a b
        simp [coordSlot]
      apply N.injective
      rw [hgen r i j x hij hx, hz, zero_mul, hs, smul_zero, map_zero]
  rw [frame_peirce_span F, top_le_iff] at hker
  ext x
  have hx : x ∈ (D r).toLinearMap.ker := by rw [hker]; trivial
  exact hx

/-- The octonion operations are supplied locally. The underlying product of
quaternions has a different pointwise multiplication. -/
theorem albert_differential_zero (M : AlbertModel J) {n : ℕ} (F : JordanFrame J n)
    (D : (Fin n → ℝ) →L[ℝ] (J →L[ℝ] J)) (hD : FrameDifferential F D) (r : Fin n → ℝ) :
    D r = 0 := by
  let R : NonAssocRing Oct :=
    { toAddCommGroup := inferInstance
      one := octOne
      mul := octMul
      natCast := fun n => ((n : Quaternion ℝ), 0)
      natCast_zero := by
        change ((↑(0 : ℕ), 0) : Oct) = 0
        simp
      natCast_succ := fun n => by
        change ((↑(n + 1), 0) : Oct) = ((↑n, 0) : Oct) + octOne
        simp [octOne]
      intCast := fun n => ((n : Quaternion ℝ), 0)
      intCast_ofNat := fun n => by
        change ((↑(Int.ofNat n), 0) : Oct) = (↑n, 0)
        simp
      intCast_negSucc := fun n => by
        change ((↑(Int.negSucc n), 0) : Oct) = -((↑(n + 1), 0) : Oct)
        simp
      zero_mul := fun x => by
        change octMul 0 x = 0
        apply Prod.ext <;> simp [octMul]
      mul_zero := fun x => by
        change octMul x 0 = 0
        apply Prod.ext <;> simp [octMul]
      one_mul := fun x => by
        change octMul octOne x = x
        simp [octOne, octMul]
      mul_one := fun x => by
        change octMul x octOne = x
        simp [octOne, octMul]
      left_distrib := fun x y z => by
        change octMul x (y + z) = octMul x y + octMul x z
        apply Prod.ext <;> simp [octMul, mul_add, add_mul] <;> abel
      right_distrib := fun x y z => by
        change octMul (x + y) z = octMul x z + octMul y z
        apply Prod.ext <;> simp [octMul, mul_add, add_mul] <;> abel }
  have hinv : Function.Involutive octConj := by
    intro x
    simp [octConj]
  have hmul (x y : Oct) : octConj (octMul x y) = octMul (octConj y) (octConj x) := by
    apply Prod.ext <;> simp [octConj, octMul, add_comm]
  have hadd (x y : Oct) : octConj (x + y) = octConj x + octConj y := by
    simp [octConj, add_comm]
  let S := @StarRing.mk Oct R.toNonUnitalNonAssocRing.toNonUnitalNonAssocSemiring
    (@StarMul.mk Oct ⟨octMul⟩ (@InvolutiveStar.mk Oct ⟨octConj⟩ hinv) hmul) hadd
  have realPart (x : Oct) (hx : octConj x = x) : ∃ r : ℝ, x = r • octOne := by
    have h1 : star x.1 = x.1 := congrArg Prod.fst hx
    have h2 : -x.2 = x.2 := congrArg Prod.snd hx
    have hz : x.2 = 0 := by
      have hs : (2 : ℝ) • x.2 = 0 := by
        rw [two_smul]
        exact neg_eq_iff_add_eq_zero.mp h2
      exact (smul_eq_zero.mp hs).resolve_left (by norm_num)
    refine ⟨x.1.re, ?_⟩
    apply Prod.ext
    · change x.1 = x.1.re • (1 : Quaternion ℝ)
      simpa only [← Quaternion.coe_one, ← Quaternion.coe_smul, smul_eq_mul, mul_one] using
        Quaternion.star_eq_self.mp h1
    · change x.2 = x.1.re • (0 : Quaternion ℝ)
      rw [hz, smul_zero]
  have center (γ : Oct) (h : γ = -octConj γ) (hc : ∀ z, octMul γ z = octMul z γ) :
      γ = 0 := by
    have imag : γ.1 = -star γ.1 := congrArg Prod.fst h
    exact octonion_center γ (Quaternion.star_eq_neg.mp (neg_eq_iff_eq_neg.mpr imag).symm) hc
  exact @model_differential_zero J _ _ _ _ Oct R S (inferInstance : Module ℝ Oct)
    (inferInstance : Nontrivial Oct) 3 M realPart (.inr le_rfl) center n F D hD r

theorem rigid_differential
    (h : (∃ n, 2 ≤ n ∧ Nonempty (RealModel J n)) ∨
      (∃ n, 3 ≤ n ∧ Nonempty (QuaternionModel J n)) ∨ Nonempty (AlbertModel J))
    {n : ℕ} (F : JordanFrame J n) (D : (Fin n → ℝ) →L[ℝ] (J →L[ℝ] J))
    (hD : FrameDifferential F D) (r : Fin n → ℝ) : D r = 0 := by
  rcases h with ⟨m, _, ⟨M⟩⟩ | ⟨m, hm, ⟨M⟩⟩ | hA
  · refine model_differential_zero (K := ℝ) M (fun x _ => ⟨x, by simp⟩)
      (.inl ?_) ?_ F D hD r
    · exact fun x y hx => ⟨y/x, by rw [smul_eq_mul, div_mul_cancel₀ _ hx]⟩
    · intro γ hγ _
      change γ = -γ at hγ
      linarith
  · refine model_differential_zero (K := Quaternion ℝ) M ?_ (.inr hm) ?_ F D hD r
    · intro x hx
      refine ⟨x.re, ?_⟩
      simpa only [← Quaternion.coe_one, ← Quaternion.coe_smul, smul_eq_mul, mul_one] using
        Quaternion.star_eq_self.mp hx
    · intro γ hγ hc
      exact quaternion_center γ (Quaternion.star_eq_neg.mp (neg_eq_iff_eq_neg.mpr hγ).symm) hc
  · obtain ⟨M⟩ := hA
    exact albert_differential_zero M F D hD r

end SequentialRules.Master
