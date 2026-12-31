module

public import TwoCopies.JordanClass.Frames

@[expose] public section

noncomputable section
open EuclideanJordan
namespace TwoCopies.ProofReady

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem coefficient_composition {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} {U : Spokes hn F}
    (S : Slots U) :
    NormComposition (coefficients S) coeffPair := by
  refine ⟨coeff_bilinear S, base_unit_laws S, ?_, coeff_norm S, fun _ => rfl⟩
  have h : first hn ≠ second hn := by
    intro he
    exact Nat.zero_ne_one (congrArg Fin.val he)
  have hne : F.p (first hn) + F.p (second hn) ≠ 0 := by
    intro he
    have hz := congrArg (fun z => F.p (first hn) * z) he
    rw [mul_add, F.orthIdem.idem, F.orthIdem.orth _ _ h, add_zero, mul_zero] at hz
    exact (F.primitive _).ne_zero hz
  apply smul_left_injective ℝ hne
  simp only [one_smul]
  exact (peirce_square F h (baseUnit U)).symm.trans (U.square _ h.symm)

theorem octonion_endpoint {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} {U : Spokes hn F}
    (S : Slots U) (H : NormComposition (coefficients S) coeffPair)
    (E : AlgebraEmbedding octAlg (coefficients S)) :
    n = 3 ∧ Function.Surjective E.linear := by
  obtain ⟨x, y, z, hxyz⟩ := octonion_nonassoc
  constructor
  · by_contra h
    apply hxyz
    apply E.injective
    simp only [E.mul]
    exact coeff_associative S (by omega) _ _ _
  · by_contra h
    exact hxyz (proper_image_associative S H E h x y z)

theorem coefficient_cases {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} {U : Spokes hn F}
    (S : Slots U) (H : NormComposition (coefficients S) coeffPair) :
    (∃ E : AlgebraEmbedding realAlg (coefficients S), Function.Surjective E.linear) ∨
    (∃ E : AlgebraEmbedding complexAlg (coefficients S), Function.Surjective E.linear) ∨
    (∃ E : AlgebraEmbedding quaternionAlg (coefficients S), Function.Surjective E.linear) ∨
    (n = 3 ∧ ∃ E : AlgebraEmbedding octAlg (coefficients S), Function.Surjective E.linear) := by
  obtain ⟨R⟩ := real_embedding S H
  by_cases hR : Function.Surjective R.linear
  · exact Or.inl ⟨R, hR⟩
  obtain ⟨i, hi, pi⟩ := perpendicular_unit S R hR
  obtain ⟨R', _⟩ := double_embedding S H R i hi pi
  obtain ⟨C⟩ := double_real S R'
  by_cases hC : Function.Surjective C.linear
  · exact Or.inr (.inl ⟨C, hC⟩)
  obtain ⟨j, hj, pj⟩ := perpendicular_unit S C hC
  obtain ⟨C', _⟩ := double_embedding S H C j hj pj
  obtain ⟨Q⟩ := double_complex S C'
  by_cases hQ : Function.Surjective Q.linear
  · exact Or.inr (.inr (.inl ⟨Q, hQ⟩))
  obtain ⟨k, hk, pk⟩ := perpendicular_unit S Q hQ
  obtain ⟨O, _⟩ := double_embedding S H Q k hk pk
  obtain ⟨h3, hO⟩ := octonion_endpoint S H O
  exact Or.inr (.inr (.inr ⟨h3, O, hO⟩))

theorem peirce_degree (hJ : Simple J) {n : ℕ} (hn : 3 ≤ n) (F : JordanFrame J n) :
    ∃ d : ℕ, (d = 1 ∨ d = 2 ∨ d = 4 ∨ (d = 8 ∧ n = 3)) ∧
      ∀ i j : Fin n, i ≠ j → Module.finrank ℝ ↥(frameBlockRaw F i j) = d := by
  obtain ⟨U, ⟨S⟩, hdim⟩ := uniform_slots hJ hn F
  refine ⟨Module.finrank ℝ (Coeff hn F), ?_, hdim⟩
  have dim {K : Type} [AddCommGroup K] [Module ℝ K] {A : ScalarAlgebra K}
      (E : AlgebraEmbedding A (coefficients S)) (hE : Function.Surjective E.linear) :
      Module.finrank ℝ (Coeff hn F) = Module.finrank ℝ K :=
    (LinearEquiv.ofBijective E.linear ⟨E.injective, hE⟩).finrank_eq.symm
  rcases coefficient_cases S (coefficient_composition S) with
    ⟨E, hE⟩ | ⟨E, hE⟩ | ⟨E, hE⟩ | ⟨h3, E, hE⟩
  · exact Or.inl ((dim E hE).trans (Module.finrank_self ℝ))
  · exact Or.inr (.inl ((dim E hE).trans Complex.finrank_real_complex))
  · refine Or.inr (.inr (.inl ?_))
    rw [dim E hE, Quaternion.finrank_eq_four]
  · refine Or.inr (.inr (.inr ⟨?_, h3⟩))
    norm_num [dim E hE, Oct, Module.finrank_prod, Quaternion.finrank_eq_four]

end TwoCopies.ProofReady
