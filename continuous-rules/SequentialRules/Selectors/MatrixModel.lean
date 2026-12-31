module

public import SequentialRules.Selectors.Hermitian

@[expose] public section


noncomputable section
open EuclideanJordan
namespace SequentialRules.Selectors.Scalars

variable {K : Type} [AddCommGroup K] [Module ℝ K] (D : Scalars K) {n : ℕ}

abbrev core (n : ℕ) : InnerProductSpace.Core ℝ ↥(D.herm n) where
  inner x y := D.tr (D.sym x.val y.val)
  conj_inner_symm x y := D.comm y.val x.val ▸ rfl
  re_inner_nonneg x := (D.tr_pos x).1
  definite x := (D.tr_pos x).2
  add_left x y z := by
    change D.tr (D.sym (x.val + y.val) z.val) = _
    rw [D.add, map_add]
  smul_left x y r := by
    change D.tr (D.sym (r • x.val) y.val) = _
    rw [D.smul, map_smul]
    rfl

def p (i : Fin n) : Mat K n := Matrix.single i i D.e

theorem single_raw (i j : Fin n) (x : Mat K n) (k l : Fin n) :
    D.raw (Matrix.single i j D.e) x k l = if i = k then x j l else 0 := by
  by_cases h : i = k
  · simp [raw, rawMatMul, Matrix.single_apply, h, D.ite_left]
  simp [raw, rawMatMul, h]

theorem raw_single (i j : Fin n) (x : Mat K n) (k l : Fin n) :
    D.raw x (Matrix.single i j D.e) k l = if j = l then x k i else 0 := by
  by_cases h : j = l
  · simp [raw, rawMatMul, Matrix.single_apply, h, D.ite_right]
  simp [raw, rawMatMul, h]

theorem p_mem (i : Fin n) : D.p i ∈ D.herm n := by
  intro k l
  simp [p, Matrix.single_apply, apply_ite D.bar, D.bar_e, and_comm]

theorem compress (i : Fin n) (x : Mat K n) (hx : x ∈ D.herm n) :
    (2 : ℝ) • D.sym (D.p i) (D.sym (D.p i) x) - D.sym (D.p i) x =
      D.re (x i i) • D.p i := by
  ext k l
  simp only [p, sym, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, D.single_raw,
    D.raw_single, Matrix.single_apply]
  by_cases hk : i = k <;> by_cases hl : i = l
  · subst k; subst l
    simp only [if_true, and_self, eq_self]
    rw [← D.fixed _ (hx i i)]
    module
  · subst k; simp [hl]
  · subst l; simp [hk]
  · simp [hk, hl]

def pair (i j : Fin n) := Matrix.single i j D.e + Matrix.single j i D.e

theorem pair_mem (i j : Fin n) : D.pair i j ∈ D.herm n := by
  intro k l
  simp [pair, Matrix.single_apply, apply_ite D.bar, D.bar_e, and_comm, add_comm]

theorem pair_mul (i j : Fin n) (h : i ≠ j) :
    (2 : ℝ) • D.sym (D.p i) (D.pair i j) = D.pair i j := by
  rw [sym, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
  ext k l
  simp only [p, pair, Matrix.add_apply, D.single_raw, D.raw_single, Matrix.single_apply]
  simp [h.symm, ite_and, add_comm, and_comm]

theorem pair_square (i j : Fin n) (h : i ≠ j) :
    D.sym (D.pair i j) (D.pair i j) = D.p i + D.p j := by
  rw [D.square, pair, D.raw_add]
  ext k l
  simp only [p, Matrix.add_apply, D.single_raw, Matrix.single_apply]
  simp [h, Ne.symm h, ite_and, add_comm]

theorem sum_p : ∑ i : Fin n, D.p i = D.diag n := by
  ext k l
  simp [p, Matrix.sum_apply, Matrix.single_apply, diag, Matrix.diagonal, ite_and]

theorem simple {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    [EuclideanJordanAlgebra J] (hn : 0 < n)
    (M : MatrixModel J K (fun a b => D.mul a b) D.bar D.e n) : Simple J := by
  have hp (i : Fin n) : ∃ a, M.map a = D.p i := (M.range _).mpr (D.p_mem i)
  choose a ha using hp
  have hprod (x y : J) : M.map (x * y) = D.sym (M.map x) (M.map y) := M.product x y
  have he : D.e ≠ 0 := by
    intro h
    have := D.re_e
    rw [h, map_zero] at this
    exact zero_ne_one this
  refine ⟨⟨1, 0, fun h => he ?_⟩, fun S hS => ?_⟩
  · let i : Fin n := ⟨0, hn⟩
    simpa [M.unit] using congrArg (fun x => M.map x i i) h
  by_cases h : S = ⊥
  · exact Or.inl h
  right
  obtain ⟨x, hx, hne⟩ := (Submodule.ne_bot_iff _).mp h
  have hh : M.map x ∈ D.herm n := (M.range _).mp ⟨_, rfl⟩
  have htr : D.tr (M.map (x * x)) ≠ 0 := by
    rw [hprod]
    intro hz
    exact hne (M.injective ((congrArg Subtype.val
      ((D.tr_pos ⟨_, hh⟩).2 hz)).trans M.map.map_zero.symm))
  have hdiag : ∃ i, D.re (M.map (x * x) i i) ≠ 0 := by
    by_contra! hzero
    exact htr (Finset.sum_eq_zero (s := Finset.univ) fun i _ => hzero i)
  obtain ⟨i, hi⟩ := hdiag
  have hai : a i ∈ S := by
    let r := D.re (M.map (x * x) i i)
    have h₁ : a i * (x * x) ∈ S := hS _ _ (hS _ _ hx)
    have h₂ : r • a i ∈ S := by
      have heq : r • a i = (2 : ℝ) • (a i * (a i * (x * x))) - a i * (x * x) := by
        apply M.injective
        rw [map_smul, map_sub, map_smul, hprod, hprod, ha]
        exact (D.compress i _ ((M.range _).mp ⟨_, rfl⟩)).symm
      rw [heq]
      exact S.sub_mem (S.smul_mem _ (hS _ _ h₁)) h₁
    simpa only [inv_smul_smul₀ (show r ≠ 0 from hi)] using S.smul_mem r⁻¹ h₂
  have hall (j : Fin n) : a j ∈ S := by
    by_cases hij : i = j
    · rwa [← hij]
    obtain ⟨b, hb⟩ := (M.range _).mpr (D.pair_mem i j)
    have hbS : b ∈ S := by
      have h : (2 : ℝ) • (b * a i) = b := by
        apply M.injective
        rw [map_smul, hprod, ha, hb, D.comm, D.pair_mul i j hij]
      exact h ▸ S.smul_mem (2 : ℝ) (hS b _ hai)
    have h : b * b - a i = a j := by
      apply M.injective
      rw [map_sub, hprod, hb, ha, ha, D.pair_square i j hij, add_sub_cancel_left]
    exact h ▸ S.sub_mem (hS b b hbS) hai
  have hsum : (∑ i, a i) = 1 := by
    apply M.injective
    simp only [map_sum, ha, D.sum_p]
    exact Matrix.ext fun i j => by simp [diag, Matrix.diagonal, M.unit]
  have h1 : (1 : J) ∈ S := hsum ▸ S.sum_mem fun i _ => hall i
  exact eq_top_iff.mpr fun y _ => by
    simpa only [mul_comm y, EuclideanJordanAlgebra.one_mul] using hS y 1 h1

theorem model [FiniteDimensional ℝ K] (hn : 0 < n) (hj : D.Jordan n) :
    ∃ A : Object, Simple A.V ∧
      Nonempty (MatrixModel A.V K (fun a b => D.mul a b) D.bar D.e n) := by
  let c := D.core n
  let : NormedAddCommGroup ↥(D.herm n) := InnerProductSpace.Core.toNormedAddCommGroup (cd := c)
  let : InnerProductSpace ℝ ↥(D.herm n) := InnerProductSpace.ofCore c.toCore
  let : EuclideanJordanAlgebra ↥(D.herm n) :=
    { mul := fun x y => ⟨D.sym x.val y.val, D.sym_mem x.property y.property⟩
      one := ⟨_, D.diag_mem⟩
      mul_comm := fun x y => Subtype.ext (D.comm _ _)
      add_mul := fun x y z => Subtype.ext (D.add _ _ _)
      smul_mul := fun r x y => Subtype.ext (D.smul r _ _)
      one_mul := fun x => Subtype.ext (D.unit _)
      jordan := fun x y => Subtype.ext (hj x y)
      inner_assoc := fun x y z => D.tr_assoc x.val y.val z.val }
  let M : MatrixModel ↥(D.herm n) K (fun a b => D.mul a b) D.bar D.e n :=
    { map := (D.herm n).subtype
      injective := Subtype.val_injective
      range := fun x => ⟨by rintro ⟨y, rfl⟩; exact y.property, fun h => ⟨⟨x, h⟩, rfl⟩⟩
      unit := fun i j => by change D.diag n i j = _; simp [diag, Matrix.diagonal]
      product := fun _ _ => rfl }
  exact ⟨{ V := ↥(D.herm n) }, D.simple hn M, ⟨M⟩⟩

end SequentialRules.Selectors.Scalars
