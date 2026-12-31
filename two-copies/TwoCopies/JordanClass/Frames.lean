module

public import TwoCopies.JordanClass.ProofReady

@[expose] public section

noncomputable section
open EuclideanJordan
namespace TwoCopies.ProofReady

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem complete_peirce_links (hJ : Simple J) {n : ℕ} (F : JordanFrame J n)
    (i j : Fin n) (hij : i ≠ j) :
    ∃ u : frameBlockRaw F i j, (u : J) * u = F.p i + F.p j := by
  have path := peirce_connected hJ F i j
  induction path with
  | refl => exact (hij rfl).elim
  | @tail k j _ edge ih =>
    obtain ⟨hkj, x, hx⟩ := edge
    by_cases hik : i = k
    · subst k
      exact normalize_link F hij x hx
    obtain ⟨u, hu⟩ := ih hik
    refine normalize_link F hij
      ⟨(u : J) * x, frameBlockRaw_mul_middle F hik hkj hij u.property x.property⟩ ?_
    change (u : J) * x ≠ 0
    intro hz
    apply hx
    rw [← peirce_link_inverse F hik hkj hij u hu x, hz, smul_zero, mul_zero, smul_zero]

theorem realize_rank_two (hJ : Simple J) (F : JordanFrame J 2) :
    Realizes J (.real 2 (by decide)) ∨ ∃ d : ℕ, ∃ hd : 3 ≤ d, Realizes J (.spin d hd) := by
  have model := rank_two_spin_model F (rank_two_trace F (rank_two_atom_norm hJ))
  obtain ⟨u, hu⟩ := complete_peirce_links hJ F 0 1 (by decide)
  have hd := rank_two_dimension F (rank_two_atom_norm hJ F) u hu
  rcases hd.eq_or_lt with h | h
  · rw [← h] at model
    exact Or.inl (spin_real_rank_two.mp model)
  · exact Or.inr ⟨_, h, model⟩

theorem uniform_slots (hJ : Simple J) {n : ℕ} (hn : 3 ≤ n) (F : JordanFrame J n) :
    ∃ U : Spokes hn F, Nonempty (Slots U) ∧
      ∀ i j : Fin n, i ≠ j →
        Module.finrank ℝ ↥(frameBlockRaw F i j) = Module.finrank ℝ (Coeff hn F) := by
  let U : Spokes hn F := {
    link := fun j hj => (complete_peirce_links hJ F (first hn) j hj.symm).choose
    square := fun j hj => (complete_peirce_links hJ F (first hn) j hj.symm).choose_spec
  }
  obtain ⟨S⟩ := spoke_coordinates U
  refine ⟨U, ⟨S⟩, fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact (S.upper i j h).finrank_eq.symm
  · rw [frameBlockRaw_comm F i j]
    exact (S.upper j i h).finrank_eq.symm

end TwoCopies.ProofReady
