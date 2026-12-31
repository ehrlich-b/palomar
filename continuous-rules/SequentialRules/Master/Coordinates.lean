module

public import SequentialRules.Split.Foundation.Frames


@[expose] public section

noncomputable section
open EuclideanJordan
namespace SequentialRules.Master

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

omit [FiniteDimensional ℝ J] in
/-- Lift the standard diagonal into a labelled frame. Its corners are real lines. -/
theorem diagonal_frame {K : Type} [NonAssocRing K] [StarRing K] [Module ℝ K] [Nontrivial K]
    {m : ℕ} (M : MatrixModel J K (· * ·) star 1 m)
    (hreal : ∀ x : K, star x = x → ∃ r : ℝ, x = r • (1 : K)) :
    ∃ G : JordanFrame J m, ∀ i, M.map (G.p i) = Matrix.single i i 1 := by
  classical
  have lift (i : Fin m) : ∃ x, M.map x = Matrix.single i i 1 := by
    apply (M.range _).mpr
    apply Matrix.IsHermitian.apply
    simp [Matrix.IsHermitian]
  choose p hp using lift
  have prod (x y : J) : M.map (x*y) =
      (1/2 : ℝ) • (M.map x * M.map y + M.map y * M.map x) := M.product x y
  have idem (i : Fin m) : p i * p i = p i := by
    apply M.injective
    rw [prod, hp, Matrix.single_mul_single_same, one_mul, ← two_smul ℝ, smul_smul]
    norm_num
  have orth (i j : Fin m) (hij : i ≠ j) : p i * p j = 0 := by
    apply M.injective
    simp [prod, hp, hij, hij.symm]
  have nonzero (i : Fin m) : p i ≠ 0 := by
    intro h
    have he := congrArg (fun X : Matrix (Fin m) (Fin m) K => X i i) (hp i)
    simp [h] at he
  have half_zero (z : K) (h : (1/2 : ℝ) • z = z) : z = 0 := by
    have he := congrArg (fun x : K => (2 : ℝ) • x) h
    rw [smul_smul, show (2 : ℝ) * (1/2) = 1 by norm_num, one_smul, two_smul] at he
    exact add_left_cancel (show z + z = z + 0 by simpa only [add_zero] using he.symm)
  have corner (i : Fin m) (x : J) (hx : p i * x = x) : ∃ r : ℝ, x = r • p i := by
    obtain ⟨r, hr⟩ := hreal _ ((M.range _).mp ⟨x, rfl⟩ i i)
    refine ⟨r, M.injective ?_⟩
    rw [map_smul, hp]
    apply Matrix.ext
    intro j k
    have he := (prod (p i) x).symm.trans (congrArg M.map hx)
    rw [hp] at he
    have h := congrArg (fun X : Matrix (Fin m) (Fin m) K => X j k) he
    simp only [Matrix.smul_apply, Matrix.add_apply] at h
    by_cases hj : j = i <;> by_cases hk : k = i
    · subst j
      subst k
      simpa only [Matrix.smul_apply, Matrix.single_apply_same] using hr
    · subst j
      have hz : (1/2 : ℝ) • M.map x i k = M.map x i k := by simpa [hk] using h
      simpa [hk, Ne.symm hk] using half_zero _ hz
    · subst k
      have hz : (1/2 : ℝ) • M.map x j i = M.map x j i := by simpa [hj] using h
      simpa [hj, Ne.symm hj] using half_zero _ hz
    · simpa [hj, hk, Ne.symm hj, Ne.symm hk] using h.symm
  refine ⟨⟨p, ⟨idem, orth⟩, ?_, ?_⟩, hp⟩
  · intro i
    refine ⟨idem i, nonzero i, fun x hx hfix => ?_⟩
    obtain ⟨r, rfl⟩ := corner i x hfix
    rw [smul_mul_assoc, mul_smul_comm, idem, smul_smul] at hx
    have h := smul_left_injective ℝ (nonzero i) hx
    rcases mul_eq_zero.mp (show r * (r - 1) = 0 by rw [mul_sub, h, mul_one, sub_self]) with h0 | h1
    · left
      rw [h0, zero_smul]
    · right
      rw [sub_eq_zero.mp h1, one_smul]
  · apply M.injective
    rw [map_sum]
    ext i j
    rw [Matrix.sum_apply, M.unit]
    simp [hp, Matrix.single_apply, ite_and, eq_comm]

/-- Match an arbitrary spectral frame to the standard one before reading coordinates.
No simplicity or choice of an ordering on the spectrum is needed. -/
theorem labelled_model {K : Type} [NonAssocRing K] [StarRing K] [Module ℝ K] [Nontrivial K]
    {m n : ℕ} (M : MatrixModel J K (· * ·) star 1 m)
    (hreal : ∀ x : K, star x = x → ∃ r : ℝ, x = r • (1 : K))
    (F : JordanFrame J n) :
    m = n ∧ ∃ N : MatrixModel J K (· * ·) star 1 n, ∀ i, N.map (F.p i) = coordDiag i := by
  classical
  obtain ⟨G, hG⟩ := diagonal_frame M hreal
  obtain ⟨g, hg, e, he⟩ := Split.match_frames F G
  let B : J →ₗ[ℝ] Matrix (Fin n) (Fin n) K :=
    { toFun := fun x => (M.map (g x)).submatrix e e
      map_add' := fun x y => by ext i j; simp
      map_smul' := fun c x => by ext i j; simp }
  have B_apply (x : J) (i j : Fin n) : B x i j = M.map (g x) (e i) (e j) := rfl
  have hB (i : Fin n) : B (F.p i) = coordDiag i := by
    ext j k
    simp only [B_apply, he, hG, Matrix.single_apply, coordDiag, e.injective.eq_iff]
    simp [eq_comm]
  refine ⟨(Split.frame_rank G).trans (Split.frame_rank F).symm, ⟨B, ?_, ?_, ?_, ?_⟩, hB⟩
  · intro x y h
    apply g.injective
    apply M.injective
    ext i j
    obtain ⟨a, rfl⟩ := e.surjective i
    obtain ⟨b, rfl⟩ := e.surjective j
    exact congrArg (fun X : Matrix (Fin n) (Fin n) K => X a b) h
  · intro X
    constructor
    · rintro ⟨x, rfl⟩ i j
      exact (M.range _).mp ⟨g x, rfl⟩ (e i) (e j)
    · intro hx
      obtain ⟨x, h⟩ := (M.range (X.submatrix e.symm e.symm)).mpr
        (fun i j => hx (e.symm i) (e.symm j))
      refine ⟨g.symm x, ?_⟩
      ext i j
      simp [B_apply, h]
  · intro i j
    simp [B_apply, hg.1, M.unit]
  · intro x y
    ext i j
    simp only [B_apply, hg.2, M.product, Matrix.smul_apply, Matrix.add_apply, rawMatMul]
    congr 2
    · exact (Equiv.sum_comp e (fun k => M.map (g x) (e i) k * M.map (g y) k (e j))).symm
    · exact (Equiv.sum_comp e (fun k => M.map (g y) (e i) k * M.map (g x) k (e j))).symm

end SequentialRules.Master
