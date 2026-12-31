module

public import SequentialRules.Split.Foundation.Frames
public import SequentialRules.AssemblyTypes


@[expose] public section

noncomputable section
open EuclideanJordan
namespace SequentialRules
variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

/-- Count a complete frame by its scalar coordinates in the spin model. -/
theorem spin_rank_le_two {d : ℕ} (M : SpinModel J d) : EuclideanJordan.rank J ≤ 2 := by
  obtain ⟨n, F, _, _⟩ := primitive_spectral_frame (1 : J)
  rw [← Split.frame_rank F]
  -- Every nonzero idempotent has scalar coordinate at least one half.
  have hhalf (x : Spin d) (hx : spinMul x x = x) (hxne : x ≠ 0) :
      (1 / 2 : ℝ) ≤ x.1 := by
    by_cases hv : x.2 = 0
    · have ht0 : x.1 ≠ 0 := fun ht => hxne (Prod.ext ht hv)
      have ht : x.1 * x.1 = x.1 := by
        simpa only [spinMul, hv, inner_zero_left, add_zero] using congrArg Prod.fst hx
      have hz : x.1 * (x.1 - 1) = 0 := by rw [mul_sub, mul_one, ht, sub_self]
      linarith [(mul_eq_zero.mp hz).resolve_left ht0]
    · have hv' : x.1 • x.2 + x.1 • x.2 = x.2 := congrArg Prod.snd hx
      have hz : (x.1 + x.1 - 1) • x.2 = 0 := by
        rw [sub_smul, add_smul, one_smul, hv', sub_self]
      linarith [(smul_eq_zero.mp hz).resolve_right hv]
  let t : J →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ (Vec d)).comp M.equiv.toLinearMap
  have htotal : (n : ℝ) * (1 / 2) ≤ 1 := calc
    (n : ℝ) * (1 / 2) = ∑ _ : Fin n, (1 / 2 : ℝ) := by simp [nsmul_eq_mul]
    _ ≤ ∑ i, t (F.p i) := by
      refine Finset.sum_le_sum fun i _ => hhalf (M.equiv (F.p i)) ?_ ?_
      · rw [← M.mul, F.orthIdem.idem]
      · exact fun h => F.p_ne_zero i (M.equiv.injective (h.trans M.equiv.map_zero.symm))
    _ = 1 := by
      rw [← map_sum, F.complete]
      exact congrArg Prod.fst M.unit
  exact_mod_cast (show (n : ℝ) ≤ 2 by linarith)

/-- Reduction with the three paper inputs explicit, including their dimensional guards. -/
theorem master_of_classifications
    (hRigid : ∀ P : SequentialProduct J,
      ((∃ n, 2 ≤ n ∧ Nonempty (RealModel J n)) ∨
       (∃ n, 3 ≤ n ∧ Nonempty (QuaternionModel J n)) ∨ Nonempty (AlbertModel J)) → Rigid P)
    (hComplex : ∀ (P : SequentialProduct J) {n : ℕ} (M : ComplexModel J n),
      3 ≤ n → ∃! t : ℝ, Twist M t P.sp)
    (hModels : Simple J → ∃ ℓ : Label, Realizes J ℓ)
    (hJ : Simple J) (hrank : 3 ≤ EuclideanJordan.rank J) (P : SequentialProduct J) :
    (¬ HasComplexModel J → Rigid P) ∧
      ∀ n (M : ComplexModel J n), 3 ≤ n → ∃! t : ℝ, Twist M t P.sp := by
  refine ⟨fun hNo => ?_, fun _ M hn => hComplex P M hn⟩
  obtain ⟨ℓ, hℓ⟩ := hModels hJ
  cases ℓ with
  | scalar =>
    obtain ⟨M⟩ := (show Nonempty (RealModel J 1) from hℓ)
    have hd := LinearMap.finrank_le_finrank_of_injective M.injective
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self] at hd
    have := rank_le_finrank (J := J)
    omega
  | real n hn => exact hRigid P (.inl ⟨n, hn, hℓ⟩)
  | complex n hn => exact (hNo ⟨n, by omega, hℓ⟩).elim
  | quaternion n hn => exact hRigid P (.inr (.inl ⟨n, hn, hℓ⟩))
  | albert => exact hRigid P (.inr (.inr hℓ))
  | spin d _ =>
    obtain ⟨M⟩ := (show Nonempty (SpinModel J d) from hℓ)
    have := spin_rank_le_two M
    omega

end SequentialRules
