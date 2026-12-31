module

public import SequentialRules.Selectors.MatrixModel
public import SequentialRules.Selectors.Cubic
public import SequentialRules.Selectors.Octonions



/-! The cubic characteristic equation on three by three Hermitian matrices.
No associativity of octonion multiplication is needed. -/
noncomputable section
namespace SequentialRules.Selectors
namespace Albert

private theorem sum_three {B : Type} [AddCommMonoid B] (f : Fin 3 → B) (i j k : Fin 3)
    (h : i ≠ j) (g : j ≠ k) (l : k ≠ i) : ∑ a, f a = f i + f j + f k := by
  have he : ({i, j, k} : Finset (Fin 3)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [h, g, l.symm]
  rw [← he, Finset.sum_insert (by simp [h, l.symm]), Finset.sum_insert (by simp [g]),
    Finset.sum_singleton, add_assoc]

private abbrev D := octScalars
local notation "F" => Fin 3
local infixl:70 " ⋆ₒ " => octScalars.mul
variable (x : D.herm 3)
local notation "X" => x.val
local notation "Y" => D.raw x.val x.val

private def a (i : F) := D.re (X i i)
private def b (i j : F) := D.re (X i j ⋆ₒ X j i)
private def c (i j k : F) := D.re (X i j ⋆ₒ (X j k ⋆ₒ X k i))

private theorem flip (i j : F) : b x i j = b x j i := D.symm _ _

private theorem cycle (i j k : F) : c x i j k = c x j k i := by
  unfold c
  rw [D.symm, D.assoc]

private theorem scalar (i : F) : X i i = a x i • D.e := D.fixed _ (x.property i i)

private theorem norm (i j : F) : X i j ⋆ₒ X j i = b x i j • D.e := by
  unfold b
  rw [← x.property j i]
  exact oct_norm _

private theorem cancel (i k : F) (z : Oct) : X i k ⋆ₒ (X k i ⋆ₒ z) = b x i k • z := by
  unfold b
  rw [← x.property k i]
  exact oct_cancel _ _

private theorem squares (i j k : F) (h : i ≠ j) (g : j ≠ k) (l : k ≠ i) :
    Y i i = (a x i ^ 2 + b x i j + b x i k) • D.e := by
  change (∑ m, X i m ⋆ₒ X m i) = _
  rw [sum_three _ i j k h g l, norm x i j, norm x i k, scalar x i]
  simp only [map_smul, LinearMap.smul_apply, D.left]
  module

private theorem cross (i j k : F) (h : i ≠ j) (g : j ≠ k) (l : k ≠ i) :
    Y i j = (a x i + a x j) • X i j + (X i k ⋆ₒ X k j) := by
  change (∑ m, X i m ⋆ₒ X m j) = _
  rw [sum_three _ i j k h g l, scalar x i, scalar x j]
  simp only [map_smul, LinearMap.smul_apply, D.left, D.right, add_smul]

private theorem trace (i j k : F) (h : i ≠ j) (g : j ≠ k) (l : k ≠ i) :
    D.tr X = a x i + a x j + a x k := sum_three (a x) i j k h g l

private theorem quadratic (i j k : F) (h : i ≠ j) (g : j ≠ k) (l : k ≠ i) :
    D.q X = b x i j + b x i k + b x j k - a x i * a x j - a x i * a x k - a x j * a x k := by
  have ht : D.tr Y = D.re (Y i i) + D.re (Y j j) + D.re (Y k k) :=
    sum_three (fun u => D.re (Y u u)) i j k h g l
  rw [Scalars.q, D.square, ht, trace x i j k h g l, squares x i j k h g l,
    squares x j k i g l h, squares x k i j l h g, flip x j i, flip x k i, flip x k j]
  simp only [map_smul, smul_eq_mul, D.re_e]
  ring

private theorem off (i j : F) (h : i ≠ j) :
    D.raw X Y i j = D.tr X • Y i j + D.q X • X i j := by
  obtain ⟨k, g, l⟩ := (by decide : ∀ i j : F, i ≠ j → ∃ k : F, j ≠ k ∧ k ≠ i) i j h
  change (∑ m, X i m ⋆ₒ Y m j) = _
  rw [sum_three _ i j k h g l, trace x i j k h g l, quadratic x i j k h g l,
    cross x i j k h g l, squares x j k i g l h, cross x k j i g.symm h.symm l.symm,
    flip x j i, scalar x i]
  simp only [map_smul, LinearMap.smul_apply, D.left, D.right, map_add, cancel x]
  module

private def det (i j k : F) := a x i * a x j * a x k - a x i * b x j k -
  a x j * b x i k - a x k * b x i j + c x i j k + c x i k j

private theorem rotate (i j k : F) : det x i j k = det x j k i := by
  unfold det
  rw [flip x k i, flip x j i, cycle x i j k, cycle x j i k]
  ring

private theorem real_diag (i j k : F) (h : i ≠ j) (g : j ≠ k) (l : k ≠ i) :
    D.re (D.raw X Y i i) =
      D.tr X * D.re (Y i i) + D.q X * D.re (X i i) + det x i j k := by
  change D.re (∑ m, X i m ⋆ₒ Y m i) = _
  rw [sum_three _ i j k h g l, trace x i j k h g l, quadratic x i j k h g l,
    squares x i j k h g l, cross x j i k h.symm l.symm g.symm,
    cross x k i j l h g, scalar x i]
  simp only [map_smul, LinearMap.smul_apply, D.left, map_add, smul_eq_mul, D.re_e]
  unfold det b c
  ring

private theorem diagonal (i : F) :
    D.re (D.raw X Y i i) =
      D.tr X * D.re (Y i i) + D.q X * D.re (X i i) + det x 0 1 2 := by
  fin_cases i
  · exact real_diag x 0 1 2 (by decide) (by decide) (by decide)
  · rw [rotate x 0 1 2]
    exact real_diag x 1 2 0 (by decide) (by decide) (by decide)
  · rw [rotate x 0 1 2, rotate x 1 2 0]
    exact real_diag x 2 0 1 (by decide) (by decide) (by decide)

private theorem re_bar (z : Oct) : D.re (D.bar z) = D.re z := by
  change (star z.1).re = z.1.re
  exact Quaternion.re_star _

private theorem characteristic :
    D.sym Y X = D.tr X • Y + D.q X • X + det x 0 1 2 • D.diag 3 := by
  have hy : Y ∈ D.herm 3 := D.square X ▸ D.sym_mem x.property x.property
  have hadj (i j : F) : D.raw Y X i j = D.bar (D.raw X Y j i) :=
    (D.adjoint x.property hy i j).symm
  apply Matrix.ext
  intro i j
  by_cases h : i = j
  · subst j
    have hs := D.sym_mem hy x.property
    have hr : D.re (D.sym Y X i i) = D.re (D.raw X Y i i) := by
      rw [Scalars.sym, Matrix.smul_apply, Matrix.add_apply, hadj, map_smul,
        map_add, re_bar, smul_eq_mul]
      ring
    rw [D.fixed _ (hs i i), hr, diagonal x i]
    simp only [Matrix.add_apply, Matrix.smul_apply, Scalars.diag, Matrix.diagonal_apply_eq]
    rw [add_smul, add_smul, mul_smul, mul_smul, ← D.fixed _ (hy i i),
      ← D.fixed _ (x.property i i)]
  · rw [Scalars.sym, Matrix.smul_apply, Matrix.add_apply, hadj, off x i j h, off x j i (Ne.symm h),
      map_add, map_smul, map_smul, hy i j, x.property i j]
    simp only [Matrix.add_apply, Matrix.smul_apply, Scalars.diag, Matrix.diagonal_apply_ne _ h]
    module

public theorem cubic : octScalars.Cubic := by
  intro z hz
  refine ⟨det ⟨z, hz⟩ 0 1 2, ?_⟩
  rw [octScalars.square]
  exact characteristic ⟨z, hz⟩

end Albert

public theorem albert_model : ∃ A : Object, Simple A.V ∧ Nonempty (AlbertModel A.V) :=
  octScalars.model (by decide : 0 < 3) (octScalars.jordan_of_cubic Albert.cubic)

end SequentialRules.Selectors
