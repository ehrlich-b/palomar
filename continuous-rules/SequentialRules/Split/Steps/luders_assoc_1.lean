module

public import SequentialRules.Lib.Established

@[expose] public section


noncomputable section
open EuclideanJordan
open scoped BigOperators

namespace SequentialRules.Split.Steps.Core

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem luders_assoc_1 (a b : J) (h : Commute (jmulₗ J a) (jmulₗ J b)) :
       ∃ (m : ℕ) (F : JordanFrame J m), Diagonal F.p a ∧ Diagonal F.p b := by
  classical
  obtain ⟨n, F, lam, ha⟩ := primitive_spectral_frame a
  have atom (r : Fin n → ℝ) (i : Fin n) :
      (∑ k, r k • F.p k) * F.p i = r i • F.p i := by
    rw [Finset.sum_mul, Finset.sum_eq_single i]
    · rw [smul_mul_assoc, F.orthIdem.idem i]
    · intro k _ hki
      rw [smul_mul_assoc, F.orthIdem.orth k i hki, smul_zero]
    · simp
  have block (r : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) {x : J}
      (hx : x ∈ Block F i j) :
      (∑ k, r k • F.p k) * x = ((r i + r j) / 2) • x := by
    have hz (k : Fin n) (hki : k ≠ i) (hkj : k ≠ j) : F.p k * x = 0 :=
      frame_mul_eq_zero_of_eigen_half F hij hki hkj (by simpa [one_div] using hx.1)
        (by simpa [one_div] using hx.2)
    rw [Finset.sum_mul]
    simp only [smul_mul_assoc]
    rw [← Finset.sum_subset (s₂ := Finset.univ) (s₁ := {i, j}) (by simp)
      (by intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [hz k hk.1 hk.2])]
    simp [hij, hx.1, hx.2, smul_smul, ← add_smul]
    congr 1; ring
  have move (u v x : J) : inner ℝ (u * v) x = inner ℝ v (u * x) := by
    rw [EuclideanJordanAlgebra.inner_assoc]
  -- The mixed blocks with distinct coefficients are orthogonal to b.
  have cross {i j : Fin n} (hij : lam i ≠ lam j) {x : J} (hx : x ∈ Block F i j) :
      inner ℝ b x = 0 := by
    have hi : i ≠ j := fun e => hij (congrArg lam e)
    have comm : a * (b * F.p i) = b * (a * F.p i) :=
      congrArg (fun T : J →ₗ[ℝ] J => T (F.p i)) h.eq
    have hh := congrArg (fun y : J => inner ℝ y x) comm
    have hax : a * x = ((lam i + lam j) / 2) • x := ha ▸ block lam hi hx
    have hap : a * F.p i = lam i • F.p i := ha ▸ atom lam i
    rw [move a, hax, real_inner_smul_right, hap, mul_smul_comm, real_inner_smul_left,
      mul_comm b (F.p i), move (F.p i), hx.1, real_inner_smul_right] at hh
    by_contra hne
    have hn : (1 / 2 : ℝ) * inner ℝ b x ≠ 0 := mul_ne_zero (by norm_num) hne
    have he := mul_right_cancel₀ hn hh
    exact hij (by linarith)
  -- Coalesce the atoms of a that have the same coefficient.
  let s := Finset.univ.image lam
  let d (t : s) (i : Fin n) : ℝ := if lam i = (t : ℝ) then 1 else 0
  let c (t : s) : J := ∑ i, d t i • F.p i
  have grouped (r : ℝ → ℝ) : (∑ t : s, r t • c t) = ∑ i, r (lam i) • F.p i := by
    simp only [c, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    let t : s := ⟨lam i, Finset.mem_image_of_mem lam (Finset.mem_univ i)⟩
    rw [Finset.sum_eq_single t]
    · simp [d, t]
    · intro u _ hu
      have hh : lam i ≠ (u : ℝ) := fun e => hu (Subtype.ext e.symm)
      simp [d, hh]
    · simp
  have hcSum : (∑ t : s, c t) = 1 := by
    simpa using (grouped (fun _ => 1)).trans (by simpa using F.complete)
  have hca : a = ∑ t : s, (t : ℝ) • c t := ha.trans (grouped id).symm
  have cprod (t u : s) : c t * c u = ∑ i, (d u i * d t i) • F.p i := by
    simp only [c, Finset.mul_sum, mul_smul_comm, atom, smul_smul]
  have hco : IsOrthIdemFamily c := by
    constructor
    · intro t
      rw [cprod]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : lam i = (t : ℝ) <;> simp [d, hi]
    · intro t u htu
      rw [cprod]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : lam i = (u : ℝ)
      · simp [d, hi, Ne.symm htu]
      · simp [d, hi]
  -- Each c t * b belongs to the Peirce-one algebra with unit c t.
  have corner (t : s) : c t * (c t * b) = c t * b := by
    let y := c t * (c t * b) - c t * b
    apply sub_eq_zero.mp
    change y = 0
    have eval (x : J) (r : ℝ) (hr : c t * x = r • x) :
        inner ℝ y x = (r * r - r) * inner ℝ b x := by
      simp only [y, inner_sub_left, move (c t)]
      rw [hr, mul_smul_comm, hr, smul_smul]
      simp only [real_inner_smul_right]
      ring
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    have hle : Submodule.span ℝ
        ({x | ∃ i, x = F.p i} ∪ {x | ∃ i j, i ≠ j ∧ x ∈ Block F i j}) ≤
        LinearMap.ker (innerₗ J y) := by
      apply Submodule.span_le.mpr
      rintro x (⟨i, rfl⟩ | ⟨i, j, hij, hx⟩)
      · change inner ℝ y (F.p i) = 0
        rw [eval _ _ (atom (d t) i)]
        by_cases hi : lam i = (t : ℝ) <;> simp [d, hi]
      · change inner ℝ y x = 0
        rw [eval _ _ (block (d t) hij hx)]
        by_cases he : lam i = lam j
        · by_cases hi : lam j = (t : ℝ) <;> norm_num [d, he, hi]
        · rw [cross he hx, mul_zero]
    rw [frame_peirce_span F] at hle
    exact hle (Submodule.mem_top (x := y))
  have pieces (t : s) : ∃ (k : ℕ) (p : Fin k → J) (mu : Fin k → ℝ),
      IsOrthIdemFamily p ∧ (∀ i, IsPrimitive (p i)) ∧ (∀ i, c t * p i = p i) ∧
      (∑ i, p i) = c t ∧ c t * b = ∑ i, mu i • p i := by
    let hc := hco.idem t
    obtain ⟨k, G, mu, hmu⟩ :=
      primitive_spectral_frame (J := ↥(peirceOneSub hc)) ⟨c t * b, corner t⟩
    refine ⟨k, fun i => (G.p i : J), mu, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro i
      exact congrArg Subtype.val (G.orthIdem.idem i)
    · intro i j hij
      exact congrArg Subtype.val (G.orthIdem.orth i j hij)
    · intro i
      exact isPrimitive_coe_of_peirceOne hc (G.primitive i)
    · intro i
      exact (G.p i).property
    · rw [← AddSubmonoidClass.coe_finsetSum, G.complete]
      exact coe_one_peirceOneSub hc
    · simpa using congrArg (fun z : ↥(peirceOneSub hc) => (z : J)) hmu
  choose k p mu hp hprim hone htotal hb using pieces
  let I := Σ t : s, Fin (k t)
  let r : I → J := fun i => p i.1 i.2
  have hr : IsOrthIdemFamily r := by
    constructor
    · intro t
      exact (hp t.1).idem t.2
    · rintro ⟨t, i⟩ ⟨u, j⟩ hij
      by_cases htu : t = u
      · subst u
        exact (hp t).orth i j (fun e => hij (by cases e; rfl))
      · have hz : c t * p u j = 0 := by
          rw [mul_comm]
          exact eigen_one_mul_zero (hco.idem u) (hone u j) (hco.orth u t (Ne.symm htu))
        exact eigen_one_mul_zero (hco.idem t) (hone t i) hz
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  have sum_e (f : I → J) : (∑ i, f (e i)) = ∑ t : s, ∑ i : Fin (k t), f ⟨t, i⟩ := by
    rw [Equiv.sum_comp e, Fintype.sum_sigma]
  let G : JordanFrame J (Fintype.card I) :=
    ⟨fun i => r (e i),
      ⟨fun i => hr.idem (e i), fun i j hij => hr.orth (e i) (e j) (fun h => hij (e.injective h))⟩,
      fun i => hprim (e i).1 (e i).2,
      by rw [sum_e r]; simp only [r, htotal, hcSum]⟩
  refine ⟨Fintype.card I, G, ⟨fun i => (e i).1.val, ?_⟩, ⟨fun i => mu (e i).1 (e i).2, ?_⟩⟩
  · change a = ∑ i, (e i).1.val • r (e i)
    rw [sum_e (fun x => x.1.val • r x), hca]
    simp only [r, ← Finset.smul_sum, htotal]
  · change b = ∑ i, mu (e i).1 (e i).2 • r (e i)
    rw [sum_e (fun x => mu x.1 x.2 • r x)]
    simp only [r, ← hb]
    rw [← Finset.sum_mul, hcSum, EuclideanJordanAlgebra.one_mul]

end SequentialRules.Split.Steps.Core
