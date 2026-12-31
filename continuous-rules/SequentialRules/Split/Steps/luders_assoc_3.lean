module

public import SequentialRules.Lib.Established

@[expose] public section


noncomputable section
open EuclideanJordan
open scoped BigOperators

namespace SequentialRules.Split.Steps.Core

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem luders_assoc_3 {m : ℕ} (F : JordanFrame J m) (a b c : J) (ha : Positive a) (hb : Positive b)
       (hda : Diagonal F.p a) (hdb : Diagonal F.p b) :
       Q (sqrt a) (Q (sqrt b) c) = Q (sqrt (a * b)) c := by
  classical
  have eig {n : ℕ} {x : J} (G : JordanFrame J n) {l : Fin n → ℝ}
      (h : x = ∑ j, l j • G.p j) (i : Fin n) : x * G.p i = l i • G.p i := by
    rw [h, Finset.sum_mul, Finset.sum_eq_single i]
    · rw [smul_mul_assoc, G.orthIdem.idem i]
    · intro j _ hji
      rw [smul_mul_assoc, G.orthIdem.orth j i hji, smul_zero]
    · simp
  -- Pairing with an eigenvector gives the same value in any spectral frame.
  have sqrt_diag (x : J) {n : ℕ} (G : JordanFrame J n) (l : Fin n → ℝ)
      (h : x = ∑ i, l i • G.p i) : sqrt x = ∑ i, Real.sqrt (l i) • G.p i := by
    have pair {k : ℕ} (H : JordanFrame J k) (μ : Fin k → ℝ)
        (hH : x = ∑ i, μ i • H.p i) (v : J) (t : ℝ) (hv : x * v = t • v) :
        inner ℝ v (∑ i, Real.sqrt (μ i) • H.p i) = Real.sqrt t * inner ℝ v 1 := by
      rw [← H.complete]
      simp only [inner_sum, real_inner_smul_right, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : t = μ i
      · rw [hi]
      · have hn := EuclideanJordanAlgebra.inner_assoc x v (H.p i)
        rw [hv, eig H hH i, real_inner_smul_left, real_inner_smul_right] at hn
        have hz : inner ℝ v (H.p i) = 0 :=
          not_ne_iff.mp fun hp => hi (mul_right_cancel₀ hp hn)
        simp [hz]
    let R := resolve x
    let d : J := (∑ i, Real.sqrt (R.eigenvalue i) • R.frame.p i) -
      ∑ i, Real.sqrt (l i) • G.p i
    have hd (v : J) (t : ℝ) (hv : x * v = t • v) : inner ℝ v d = 0 := by
      dsimp only [d]
      rw [inner_sub_right, pair R.frame R.eigenvalue R.equation v t hv, pair G l h v t hv,
        sub_self]
    have hR (i : Fin R.n) : inner ℝ (R.frame.p i) d = 0 := hd _ _ (eig R.frame R.equation i)
    have hG (i : Fin n) : inner ℝ (G.p i) d = 0 := hd _ _ (eig G h i)
    have hz : d = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      change inner ℝ ((∑ i, Real.sqrt (R.eigenvalue i) • R.frame.p i) -
        ∑ i, Real.sqrt (l i) • G.p i) d = 0
      simp [inner_sub_left, sum_inner, real_inner_smul_left, hR, hG]
    exact sub_eq_zero.mp hz
  obtain ⟨l, hl⟩ := hda
  obtain ⟨k, hk⟩ := hdb
  have coeff_nonneg (x : J) (μ : Fin m → ℝ) (hx : x = ∑ i, μ i • F.p i)
      (hpos : Positive x) (i : Fin m) : 0 ≤ μ i := by
    have hn := (square_cone_selfdual x).mp hpos (F.p i) ⟨F.p i, F.orthIdem.idem i⟩
    have hi := EuclideanJordanAlgebra.inner_assoc (F.p i) x (F.p i)
    rw [mul_comm (F.p i) x, eig F hx i, F.orthIdem.idem i, real_inner_smul_left] at hi
    rw [← hi] at hn
    exact nonneg_of_mul_nonneg_left hn (real_inner_self_pos.mpr (F.primitive i).ne_zero)
  have hab : a * b = ∑ i, (l i * k i) • F.p i := by
    rw [hk, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_smul_comm, eig F hl i, smul_smul, mul_comm (k i) (l i)]
  rw [sqrt_diag a F l hl, sqrt_diag b F k hk, sqrt_diag (a * b) F (fun i => l i * k i) hab]
  have hprod (i : Fin m) : Real.sqrt (l i * k i) = Real.sqrt (l i) * Real.sqrt (k i) := by
    have hl' := coeff_nonneg a l hl ha i
    have hk' := coeff_nonneg b k hk hb i
    apply (Real.sqrt_eq_iff_eq_sq (mul_nonneg hl' hk')
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr
    rw [mul_pow, Real.sq_sqrt hl', Real.sq_sqrt hk']
  simp_rw [hprod]
  let u : Fin m → ℝ := fun i => Real.sqrt (l i)
  let v : Fin m → ℝ := fun i => Real.sqrt (k i)
  change Q (∑ i, u i • F.p i) (Q (∑ i, v i • F.p i) c) =
    Q (∑ i, (u i * v i) • F.p i) c
  have qadd (x y z : J) : Q x (y + z) = Q x y + Q x z := by
    simp only [Q, mul_add, smul_add]
    abel
  have qsmul (x y : J) (r : ℝ) : Q x (r • y) = r • Q x y := by
    simp only [Q, mul_smul_comm, smul_sub, smul_comm (2 : ℝ) r]
  have hc : c ∈ Submodule.span ℝ
      ({x | ∃ i, x = F.p i} ∪ {x | ∃ i j, i ≠ j ∧ x ∈ Block F i j}) := by
    rw [frame_peirce_span F]
    trivial
  induction hc using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩ | ⟨i, j, hij, hx⟩
    · simp only [q_diagonal, qsmul, smul_smul, mul_pow, mul_comm]
    · simp only [q_block F _ i j hij x hx, qsmul, smul_smul]
      congr 1
      ring
  | zero => simp [Q]
  | add x y _ _ ihx ihy => simp only [qadd, ihx, ihy]
  | smul r x _ ih => simp only [qsmul, ih]

end SequentialRules.Split.Steps.Core
