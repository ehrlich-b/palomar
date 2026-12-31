module

public import TwoCopies.JordanClass.Matrices

@[expose] public section

noncomputable section
open EuclideanJordan
namespace TwoCopies.ProofReady

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem model_of_coefficients {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} {U : Spokes hn F}
    (S : Slots U) (H : NormComposition (coefficients S) coeffPair)
    {K : Type} [AddCommGroup K] [Module ℝ K] {A : ScalarAlgebra K}
    (E : AlgebraEmbedding A (coefficients S)) (hE : Function.Surjective E.linear) :
    Nonempty (MatrixModel J K A.mul A.star A.one n) := by
  obtain ⟨T⟩ := matrix_coordinate_map S H E hE
  exact ⟨{
    map := T.map
    injective := matrix_injective S H E hE T
    range := matrix_range S H E hE T
    unit := matrix_unit S E T
    product := matrix_full_product S H E hE T
  }⟩

theorem realize_high_rank (hJ : Simple J) {n : ℕ} (hn : 3 ≤ n)
    (F : JordanFrame J n) :
    Realizes J (.real n (by omega)) ∨ Realizes J (.complex n hn) ∨
    Realizes J (.quaternion n hn) ∨ (n = 3 ∧ Realizes J .albert) := by
  obtain ⟨U, ⟨S⟩, _⟩ := uniform_slots hJ hn F
  have H := coefficient_composition S
  rcases coefficient_cases S H with ⟨E, hE⟩ | ⟨E, hE⟩ | ⟨E, hE⟩ | ⟨h3, E, hE⟩
  · exact Or.inl (model_of_coefficients S H E hE)
  · exact Or.inr (.inl (model_of_coefficients S H E hE))
  · exact Or.inr (.inr (.inl (model_of_coefficients S H E hE)))
  · subst n
    exact Or.inr (.inr (.inr ⟨rfl, model_of_coefficients S H E hE⟩))

theorem jvnw_from_frame (hJ : Simple J) : ∃ ℓ : Label, Realizes J ℓ := by
  let : Nontrivial J := hJ.1
  obtain ⟨n, ⟨F⟩⟩ := exists_jordanFrame' J
  have hpos := F.card_pos one_ne_zero_of_nontrivial
  rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | hn
  · exact ⟨.scalar, rank_one_model F⟩
  · rcases realize_rank_two hJ F with h | ⟨d, hd, h⟩
    · exact ⟨.real 2 (by decide), h⟩
    · exact ⟨.spin d hd, h⟩
  · rcases realize_high_rank hJ hn F with h | h | h | ⟨_, h⟩
    · exact ⟨.real n (by omega), h⟩
    · exact ⟨.complex n hn, h⟩
    · exact ⟨.quaternion n hn, h⟩
    · exact ⟨.albert, h⟩

end TwoCopies.ProofReady
