module

public import SequentialRules.Lib.Established

@[expose] public section


noncomputable section
open EuclideanJordan
open scoped BigOperators

namespace SequentialRules.Split.Steps.Core

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem luders_assoc_2 {m : ℕ} (F : JordanFrame J m) (a b : J) (ha : Positive a)
       (hda : Diagonal F.p a) (hdb : Diagonal F.p b) : luders a b = a * b := by
  classical
  obtain ⟨lam, hlam⟩ := hda
  obtain ⟨μ, hμ⟩ := hdb
  let R : Resolution a := resolve a
  let S : Resolution a := ⟨m, F, lam, hlam⟩
  let ev (T : Resolution a) (f : ℝ → ℝ) : J :=
    ∑ i, f (T.eigenvalue i) • T.frame.p i
  have heig (T : Resolution a) (i : Fin T.n) :
      a * T.frame.p i = T.eigenvalue i • T.frame.p i := by
    calc
      a * T.frame.p i =
          (∑ k, T.eigenvalue k • T.frame.p k) * T.frame.p i :=
        congrArg (fun z : J => z * T.frame.p i) T.equation
      _ = T.eigenvalue i • T.frame.p i := by
        rw [Finset.sum_mul]
        simp only [smul_mul_assoc]
        rw [Finset.sum_eq_single i]
        · simp [T.frame.orthIdem.idem i]
        · intro j _ hji
          simp [T.frame.orthIdem.orth j i hji]
        · simp
  have hinner (T U : Resolution a) (f : ℝ → ℝ) (j : Fin U.n) :
      inner ℝ (ev T f) (U.frame.p j) =
        f (U.eigenvalue j) * inner ℝ (1 : J) (U.frame.p j) := by
    dsimp only [ev]
    rw [← T.frame.complete]
    simp only [sum_inner, real_inner_smul_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : T.eigenvalue i = U.eigenvalue j
    · rw [h]
    · have he := EuclideanJordanAlgebra.inner_assoc a (T.frame.p i) (U.frame.p j)
      rw [heig T i, heig U j, real_inner_smul_left, real_inner_smul_right] at he
      have hz : (T.eigenvalue i - U.eigenvalue j) *
          inner ℝ (T.frame.p i) (U.frame.p j) = 0 := by
        rw [sub_mul, he, sub_self]
      have hzero : inner ℝ (T.frame.p i) (U.frame.p j) = 0 := by
        have hne : T.eigenvalue i - U.eigenvalue j ≠ 0 := sub_ne_zero.mpr h
        exact (mul_eq_zero.mp hz).resolve_left hne
      simp [hzero]
  have hev (T U : Resolution a) (f : ℝ → ℝ) : ev T f = ev U f := by
    let w := ev T f - ev U f
    have horth (V : Resolution a) (j : Fin V.n) :
        inner ℝ w (V.frame.p j) = 0 := by
      change inner ℝ (ev T f - ev U f) (V.frame.p j) = 0
      rw [inner_sub_left, hinner T V f j, hinner U V f j, sub_self]
    have hsum (V : Resolution a) : inner ℝ w (ev V f) = 0 := by
      simp [ev, inner_sum, real_inner_smul_right, horth V]
    apply sub_eq_zero.mp
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp (by
      change inner ℝ w (ev T f - ev U f) = 0
      rw [inner_sub_right, hsum T, hsum U, sub_self])
  have hsqrt : sqrt a = ∑ i, Real.sqrt (lam i) • F.p i := by
    change ev R Real.sqrt = ev S Real.sqrt
    exact hev R S Real.sqrt
  have hunit (i : Fin m) : 0 < inner ℝ (1 : J) (F.p i) := by
    have hrel : inner ℝ (F.p i) (F.p i) = inner ℝ (1 : J) (F.p i) := by
      have h := EuclideanJordanAlgebra.inner_assoc (F.p i) (1 : J) (F.p i)
      simpa [EuclideanJordanAlgebra.mul_comm, EuclideanJordanAlgebra.one_mul,
        F.orthIdem.idem i] using h
    rw [← hrel]
    have hneq : inner ℝ (F.p i) (F.p i) ≠ 0 := by
      intro hz
      exact (F.primitive i).ne_zero ((inner_self_eq_zero (𝕜 := ℝ)).mp hz)
    have hnn : 0 ≤ inner ℝ (F.p i) (F.p i) := real_inner_self_nonneg
    exact lt_of_le_of_ne hnn (Ne.symm hneq)
  have hlamnonneg (i : Fin m) : 0 ≤ lam i := by
    have hp : Positive (F.p i) := ⟨F.p i, F.orthIdem.idem i⟩
    have hpos := (SequentialRules.square_cone_selfdual (J := J) a).mp ha (F.p i) hp
    have hrel : inner ℝ a (F.p i) = lam i * inner ℝ (1 : J) (F.p i) := by
      calc
        inner ℝ a (F.p i) = inner ℝ (F.p i) a := real_inner_comm _ _
        _ = inner ℝ (a * F.p i) (1 : J) := by
          have h := EuclideanJordanAlgebra.inner_assoc a (F.p i) (1 : J)
          have hmul : a * (1 : J) = a := by
            calc
              a * (1 : J) = (1 : J) * a := EuclideanJordanAlgebra.mul_comm _ _
              _ = a := EuclideanJordanAlgebra.one_mul _
          rw [hmul] at h
          exact h.symm
        _ = inner ℝ (lam i • F.p i) (1 : J) := by rw [heig S i]
        _ = lam i * inner ℝ (1 : J) (F.p i) := by
          rw [real_inner_smul_left, real_inner_comm (F.p i) (1 : J)]
    have hprod : 0 ≤ lam i * inner ℝ (1 : J) (F.p i) := by
      rw [← hrel]
      exact hpos
    by_contra hn
    have hneg : lam i < 0 := lt_of_not_ge hn
    have hmul : lam i * inner ℝ (1 : J) (F.p i) < 0 :=
      mul_neg_of_neg_of_pos hneg (hunit i)
    linarith
  have hmulSum (x : J) (v : Fin m → J) :
      x * (∑ i, μ i • v i) = ∑ i, μ i • (x * v i) := by
    calc
      x * (∑ i, μ i • v i) = (∑ i, μ i • v i) * x := EuclideanJordanAlgebra.mul_comm _ _
      _ = ∑ i, (μ i • v i) * x := by rw [Finset.sum_mul]
      _ = ∑ i, μ i • (x * v i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [smul_mul_assoc, EuclideanJordanAlgebra.mul_comm]
  have hqsum (x : J) :
      Q x (∑ i, μ i • F.p i) = ∑ i, μ i • Q x (F.p i) := by
    unfold Q
    rw [hmulSum x F.p, hmulSum x (fun i => x * F.p i),
      hmulSum (x * x) F.p]
    simp only [Finset.smul_sum, Finset.sum_sub_distrib, smul_sub, smul_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    ring
  have hqatom (i : Fin m) :
      Q (∑ k, Real.sqrt (lam k) • F.p k) (F.p i) = lam i • F.p i := by
    rw [SequentialRules.q_diagonal, Real.sq_sqrt (hlamnonneg i)]
  have heigF (i : Fin m) : a * F.p i = lam i • F.p i := by
    simpa [S] using heig S i
  have hab : a * b = ∑ i, (μ i * lam i) • F.p i := by
    calc
      a * b = a * (∑ i, μ i • F.p i) := by rw [hμ]
      _ = ∑ i, μ i • (a * F.p i) := hmulSum a F.p
      _ = ∑ i, μ i • (lam i • F.p i) := by simp_rw [heigF]
      _ = ∑ i, (μ i * lam i) • F.p i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [smul_smul]
  calc
    luders a b = Q (sqrt a) b := rfl
    _ = Q (∑ i, Real.sqrt (lam i) • F.p i) b := by rw [hsqrt]
    _ = Q (∑ i, Real.sqrt (lam i) • F.p i) (∑ i, μ i • F.p i) := by rw [hμ]
    _ = ∑ i, μ i • Q (∑ k, Real.sqrt (lam k) • F.p k) (F.p i) := hqsum _
    _ = ∑ i, (μ i * lam i) • F.p i := by simp_rw [hqatom, smul_smul]
    _ = a * b := hab.symm


end SequentialRules.Split.Steps.Core
