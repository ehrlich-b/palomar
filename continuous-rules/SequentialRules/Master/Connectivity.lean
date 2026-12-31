module

public import SequentialRules.Master.Phase


@[expose] public section

noncomputable section
open scoped BigOperators
open EuclideanJordan
namespace SequentialRules.Master

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

/-- A two-column move preserves every other labelled rank-one projector and the
sum of the two projectors it changes. -/
def TwoColumnMove {n : ℕ} (U V : Matrix.unitaryGroup (Fin n) ℂ) : Prop :=
  let A := (U : Matrix (Fin n) (Fin n) ℂ)
  let B := (V : Matrix (Fin n) (Fin n) ℂ)
  ∃ i j : Fin n, i ≠ j ∧
    adjointAction A (coordDiag i + coordDiag j) = adjointAction B (coordDiag i + coordDiag j) ∧
    ∀ k, k ≠ i → k ≠ j → adjointAction A (coordDiag k) = adjointAction B (coordDiag k)

/-- A prescribed set of labelled columns already represents the target atoms. -/
def MatchedColumns {n : ℕ} (S : Finset (Fin n)) (U V : Matrix.unitaryGroup (Fin n) ℂ) : Prop :=
  ∀ k ∈ S, adjointAction (U : Matrix (Fin n) (Fin n) ℂ) (coordDiag k) =
    adjointAction (V : Matrix (Fin n) (Fin n) ℂ) (coordDiag k)

/-- The target column's support in the current orthonormal basis. -/
def ColumnSupport {n : ℕ} (U V : Matrix.unitaryGroup (Fin n) ℂ) (k : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i =>
    ((U : Matrix (Fin n) (Fin n) ℂ).conjTranspose * (V : Matrix (Fin n) (Fin n) ℂ)) i k ≠ 0

/-- A two-row unitary clears the second entry of a prescribed pair in column k. -/
theorem clear_entry {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (i j k : Fin n)
    (hij : i ≠ j) (hi : C i k ≠ 0) :
    ∃ R : Matrix (Fin n) (Fin n) ℂ, R * R.conjTranspose = 1 ∧ (R * C) j k = 0 ∧
      ∀ l, l ≠ i → l ≠ j → ∀ t, R l t = if t = l then 1 else 0 := by
  let d := Real.sqrt (Complex.normSq (C i k) + Complex.normSq (C j k))
  have hpos := add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr hi)
    (Complex.normSq_nonneg (C j k))
  have hd : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hpos).ne'
  let a := C i k / (d : ℂ)
  let b := C j k / (d : ℂ)
  have hn : star a * a + star b * b = 1 := by
    have hsq : (d : ℂ) * d = (Complex.normSq (C i k) : ℂ) + Complex.normSq (C j k) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_add, Real.mul_self_sqrt hpos.le]
    simp only [a, b, Complex.star_def, map_div₀, Complex.conj_ofReal,
      div_mul_div_comm, ← add_div, ← Complex.normSq_eq_conj_mul_self, ← hsq]
    exact div_self (mul_ne_zero hd hd)
  let R : Matrix (Fin n) (Fin n) ℂ := fun l t =>
    if l = i then (if t = i then star a else 0) + (if t = j then star b else 0)
    else if l = j then (if t = i then -b else 0) + (if t = j then a else 0)
    else if t = l then 1 else 0
  have row (X : Matrix (Fin n) (Fin n) ℂ) (l t : Fin n) :
      (R * X) l t = if l = i then star a * X i t + star b * X j t
        else if l = j then -b * X i t + a * X j t else X l t := by
    rw [Matrix.mul_apply]
    by_cases hli : l = i
    · simp [R, hli, add_mul, ite_mul, Finset.sum_add_distrib]
    by_cases hlj : l = j
    · simp [R, hlj, hij.symm, add_mul, ite_mul, Finset.sum_add_distrib]
    simp [R, hli, hlj, ite_mul]
  refine ⟨R, ?_, ?_, fun l hli hlj t => by simp [R, hli, hlj]⟩
  · ext l t
    rw [row, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply]
    by_cases hli : l = i
    · subst l
      by_cases hti : t = i
      · subst t
        simpa [R, hij, hij.symm] using hn
      by_cases htj : t = j
      · subst t
        simp [R, hij, hij.symm]
        ring
      simp [R, hti, htj, Ne.symm hti, Ne.symm htj]
    by_cases hlj : l = j
    · subst l
      by_cases hti : t = i
      · subst t
        simp [R, hij, hij.symm]
        ring
      by_cases htj : t = j
      · subst t
        simpa [R, hij, hij.symm, mul_comm, add_comm] using hn
      simp [R, hij.symm, hti, htj, Ne.symm hti, Ne.symm htj]
    by_cases hti : t = i
    · subst t
      simp [R, hli, hlj]
    by_cases htj : t = j
    · subst t
      simp [R, hli, hlj, hij.symm]
    simp [R, hli, hlj, hti, htj]
  · rw [row, if_neg hij.symm, if_pos rfl]
    dsimp only [a, b]
    ring

theorem reduce_column_support {n : ℕ} (S : Finset (Fin n)) (k : Fin n) (hk : k ∉ S)
    (U V : Matrix.unitaryGroup (Fin n) ℂ) (h : MatchedColumns S U V)
    (hm : 1 < (ColumnSupport U V k).card) :
    ∃ W : Matrix.unitaryGroup (Fin n) ℂ,
      TwoColumnMove U W ∧ MatchedColumns S W V ∧
        (ColumnSupport W V k).card < (ColumnSupport U V k).card := by
  classical
  let A : Matrix (Fin n) (Fin n) ℂ := U
  let B : Matrix (Fin n) (Fin n) ℂ := V
  let C := A.conjTranspose * B
  have ha : A * A.conjTranspose = 1 := U.property.2
  have ha' : A.conjTranspose * A = 1 := U.property.1
  have hb : B.conjTranspose * B = 1 := V.property.1
  have mem (l : Fin n) : l ∈ ColumnSupport U V k ↔ C l k ≠ 0 := by
    simp [ColumnSupport, C, A, B]
  have free (l : Fin n) (hl : l ∈ ColumnSupport U V k) : l ∉ S := by
    intro hlS
    have comm : coordDiag l * C = C * coordDiag l := by
      have e := congrArg (fun X => A.conjTranspose * X * B) (h l hlS)
      change A.conjTranspose * (A * coordDiag l * A.conjTranspose) * B =
        A.conjTranspose * (B * coordDiag l * B.conjTranspose) * B at e
      simpa only [C, mul_assoc, hb, mul_one, ← mul_assoc A.conjTranspose A,
        ha', one_mul] using e
    have hlk : k ≠ l := fun e => hk (e.symm ▸ hlS)
    apply (mem l).mp hl
    simpa [Matrix.mul_apply, coordDiag, ite_and, mul_ite, ite_mul, hlk] using
      congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => X l k) comm
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hm
  obtain ⟨R, hR, hclear, hrow⟩ := clear_entry C i j k hij ((mem i).mp hi)
  have hR' : R.conjTranspose * R = 1 := mul_eq_one_comm.mp hR
  let W : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨A * R.conjTranspose, Matrix.mem_unitaryGroup_iff.mpr (by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, mul_assoc, ← mul_assoc R.conjTranspose R,
          hR', one_mul, ha])⟩
  let D : Matrix (Fin n) (Fin n) ℂ := W
  have fixed (l : Fin n) (hli : l ≠ i) (hlj : l ≠ j) :
      adjointAction D (coordDiag l) = adjointAction A (coordDiag l) := by
    have col (x : Fin n) : D x l = A x l := by
      change (A * R.conjTranspose) x l = _
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hrow l hli hlj, mul_ite]
    ext x y
    simp [adjointAction, Matrix.mul_apply, coordDiag, ite_and, mul_ite, ite_mul,
      Matrix.conjTranspose_apply, col]
  have total (X : Matrix.unitaryGroup (Fin n) ℂ) :
      ∑ l, adjointAction (X : Matrix (Fin n) (Fin n) ℂ) (coordDiag l) = 1 := by
    have hsum : (∑ l : Fin n, (coordDiag l : Matrix (Fin n) (Fin n) ℂ)) = 1 := by
      ext l t
      simp [Matrix.sum_apply, coordDiag, ite_and, Matrix.one_apply, eq_comm]
    simp only [adjointAction, ← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_one]
    exact X.property.2
  refine ⟨W, ⟨i, j, hij, ?_, fun l hli hlj => (fixed l hli hlj).symm⟩,
    fun l hl => (fixed l (fun e => free i hi (e ▸ hl))
      (fun e => free j hj (e ▸ hl))).trans (h l hl), ?_⟩
  · let S' : Finset (Fin n) := {i,j}
    have hsum := (total U).trans (total W).symm
    rw [← Finset.sum_sdiff (Finset.subset_univ S'),
      ← Finset.sum_sdiff (Finset.subset_univ S') (f := fun l =>
        adjointAction D (coordDiag l))] at hsum
    have he : (∑ l ∈ Finset.univ \ S', adjointAction A (coordDiag l)) =
        ∑ l ∈ Finset.univ \ S', adjointAction D (coordDiag l) := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have hne : l ≠ i ∧ l ≠ j := by simpa [S'] using hl
      exact (fixed l hne.1 hne.2).symm
    rw [he] at hsum
    simpa [S', hij, adjointAction, mul_add, add_mul] using add_left_cancel hsum
  · have he : D.conjTranspose * B = R * C := by
      change (A * R.conjTranspose).conjTranspose * B = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]
    have mem' (l : Fin n) : l ∈ ColumnSupport W V k ↔ (R * C) l k ≠ 0 := by
      rw [← he]
      simp [ColumnSupport, D, B]
    apply Finset.card_lt_card
    have hsub : ColumnSupport W V k ⊆ ColumnSupport U V k := by
      intro l hl
      by_cases hli : l = i
      · exact hli.symm ▸ hi
      by_cases hlj : l = j
      · exact hlj.symm ▸ hj
      apply (mem l).mpr
      simpa [Matrix.mul_apply, hrow l hli hlj, ite_mul] using (mem' l).mp hl
    exact (Finset.ssubset_iff_of_subset hsub).mpr ⟨j, hj, fun hj' => (mem' j).mp hj' hclear⟩

theorem place_single_column {n : ℕ} (S : Finset (Fin n)) (k : Fin n) (hk : k ∉ S)
    (U V : Matrix.unitaryGroup (Fin n) ℂ) (h : MatchedColumns S U V)
    (hm : (ColumnSupport U V k).card ≤ 1) :
    ∃ W : Matrix.unitaryGroup (Fin n) ℂ,
      (W = U ∨ TwoColumnMove U W) ∧ MatchedColumns (insert k S) W V := by
  classical
  let A := (U : Matrix (Fin n) (Fin n) ℂ)
  let B := (V : Matrix (Fin n) (Fin n) ℂ)
  let C := A.conjTranspose * B
  have hA : A * A.conjTranspose = 1 := U.property.2
  have hB : B.conjTranspose * B = 1 := V.property.1
  have hAC : A * C = B := by
    change A * (A.conjTranspose * B) = B
    rw [← mul_assoc, hA, one_mul]
  have hC : C.conjTranspose * C = 1 := by
    change (A.conjTranspose * B).conjTranspose * C = 1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc, hAC, hB]
  have hnorm : ∑ j : Fin n, star (C j k) * C j k = 1 := by
    have hkk := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => X k k) hC
    simpa [Matrix.mul_apply] using hkk
  have hex : ∃ i, C i k ≠ 0 := by
    by_contra! hz
    simp [hz] at hnorm
  obtain ⟨i, hi⟩ := hex
  have hmem (j : Fin n) : j ∈ ColumnSupport U V k ↔ C j k ≠ 0 := by simp [ColumnSupport, C, A, B]
  have hz (j : Fin n) (hj : j ≠ i) : C j k = 0 := by
    by_contra hj'
    exact hj (Finset.card_le_one.mp hm j ((hmem j).mpr hj') i ((hmem i).mpr hi))
  have hunit : star (C i k) * C i k = 1 := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      (fun j _ hj => by simp [hz j hj])] at hnorm
    exact hnorm
  have entry (X : Matrix (Fin n) (Fin n) ℂ) (l a b : Fin n) :
      adjointAction X (coordDiag l) a b = X a l * star (X b l) := by
    simp [adjointAction, Matrix.mul_apply, coordDiag, ite_and, mul_ite, ite_mul,
      Matrix.conjTranspose_apply]
  have hcoord : adjointAction C (coordDiag k) = coordDiag i := by
    apply Matrix.ext
    intro a b
    rw [entry]
    by_cases ha : a = i <;> by_cases hb : b = i
    · simpa only [ha, hb, coordDiag, eq_self_iff_true, and_self, if_true] using
        (mul_comm (C i k) (star (C i k))).trans hunit
    all_goals simp [coordDiag, ha, hb, hz]
  have action_mul (X Y Z : Matrix (Fin n) (Fin n) ℂ) :
      adjointAction (X * Y) Z = adjointAction X (adjointAction Y Z) := by
    simp only [adjointAction, Matrix.conjTranspose_mul, mul_assoc]
  have hproj : adjointAction A (coordDiag i) = adjointAction B (coordDiag k) := by
    rw [← hcoord, ← action_mul, hAC]
  by_cases hik : i = k
  · subst i
    refine ⟨U, Or.inl rfl, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hproj
    · exact h j hj
  · have hinj : Function.Injective (adjointAction B) := by
      apply Function.LeftInverse.injective (g := adjointAction B.conjTranspose)
      intro X
      rw [← action_mul, hB]
      simp [adjointAction]
    have hiS : i ∉ S := by
      intro hiS
      have heq := hinj ((h i hiS).symm.trans hproj)
      have hval := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => X i i) heq
      simp [coordDiag, hik] at hval
    let σ := Equiv.swap i k
    let W : Matrix.unitaryGroup (Fin n) ℂ :=
      ⟨A.submatrix id σ, Matrix.mem_unitaryGroup_iff.mpr (by
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
          Matrix.submatrix_mul_equiv A A.conjTranspose id σ id, Matrix.submatrix_id_id, hA])⟩
    have hW (j : Fin n) :
        adjointAction (W : Matrix (Fin n) (Fin n) ℂ) (coordDiag j) =
          adjointAction A (coordDiag (σ j)) := by
      apply Matrix.ext
      intro a b
      simp only [entry]
      rfl
    have hfixed (j : Fin n) (hji : j ≠ i) (hjk : j ≠ k) :
        adjointAction (W : Matrix (Fin n) (Fin n) ℂ) (coordDiag j) =
          adjointAction A (coordDiag j) := by
      rw [hW, show σ j = j from Equiv.swap_apply_of_ne_of_ne hji hjk]
    have action_add (X Y Z : Matrix (Fin n) (Fin n) ℂ) :
        adjointAction X (Y + Z) = adjointAction X Y + adjointAction X Z := by
      simp only [adjointAction, mul_add, add_mul]
    refine ⟨W, Or.inr ⟨i, k, hik, ?_, ?_⟩, ?_⟩
    · simpa only [action_add, hW, σ, Equiv.swap_apply_left, Equiv.swap_apply_right] using
        (add_comm (adjointAction A (coordDiag i)) (adjointAction A (coordDiag k)))
    · intro j hji hjk
      exact (hfixed j hji hjk).symm
    · intro j hj
      rcases Finset.mem_insert.mp hj with he | hj
      · rw [he, hW, show σ k = i from Equiv.swap_apply_right i k]
        exact hproj
      · exact (hfixed j (fun e => hiS (e ▸ hj)) (fun e => hk (e ▸ hj))).trans (h j hj)

theorem unitary_represents_frame {n : ℕ} (M : ComplexModel J n)
    (U : Matrix.unitaryGroup (Fin n) ℂ) : ∃ F : JordanFrame J n, BasisRep M F U := by
  classical
  let Mat := Matrix (Fin n) (Fin n) ℂ
  let C := (Unitary.conjStarAlgAut ℝ Mat U).toAlgEquiv
  let E (i : Fin n) : Mat := Matrix.single i i 1
  have hE (i : Fin n) : E i = coordDiag i := by
    apply Matrix.ext
    intro k l
    simp [E, Matrix.single_apply, coordDiag, eq_comm]
  have hlift (i : Fin n) : ∃ p : J, M.map p = C (E i) := by
    change ∃ p : J, M.map p = adjointAction (U : Mat) (E i)
    apply (M.range _).mpr
    have h : (E i).IsHermitian := by simp [E, Matrix.IsHermitian]
    exact (Matrix.isHermitian_mul_mul_conjTranspose (U : Mat) h).apply
  choose p hp using hlift
  -- Use coordinates in which the chosen projectors are diagonal.
  let f := C.symm.toLinearMap.comp M.map
  have hf : Function.Injective f := C.symm.injective.comp M.injective
  have hfp (i : Fin n) : f (p i) = E i := by
    change C.symm (M.map (p i)) = E i
    rw [hp, C.symm_apply_apply]
  have hf1 : f 1 = 1 := by
    have hM1 : M.map (1 : J) = (1 : Mat) :=
      Matrix.ext fun i j => (M.unit i j).trans (Matrix.one_apply (i := i) (j := j)).symm
    change C.symm (M.map 1) = 1
    rw [hM1, map_one]
  have hmul (x y : J) : f (x * y) + f (x * y) = f x * f y + f y * f x := by
    symm
    rw [← two_smul ℝ, ← inv_smul_eq_iff₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
    change _ = C.symm (M.map (x * y))
    rw [M.product]
    change _ = C.symm ((1 / 2 : ℝ) • (M.map x * M.map y + M.map y * M.map x))
    simp only [map_smul, map_add, map_mul, one_div, f, LinearMap.comp_apply,
      AlgEquiv.toLinearMap_apply]
  have cancel_double {X Y : Mat} (h : X + X = Y + Y) : X = Y :=
    smul_right_injective Mat (two_ne_zero : (2 : ℝ) ≠ 0) (by simpa only [two_smul] using h)
  have hsquare (x : J) : f (x * x) = f x * f x := cancel_double (hmul x x)
  have hEE (i : Fin n) : E i * E i = E i := by
    simp only [E]
    rw [Matrix.single_mul_single_same, one_mul]
  have hidem (i : Fin n) : p i * p i = p i := hf (by rw [hsquare, hfp, hEE])
  refine ⟨⟨p, ⟨hidem, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro i j hij
    apply hf
    apply cancel_double
    rw [hmul, hfp, hfp, map_zero]
    simp only [E]
    rw [Matrix.single_mul_single_of_ne _ _ _ _ hij,
      Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, zero_add]
  · intro i
    have hne : p i ≠ 0 := by
      intro h
      have hz : E i = 0 := by rw [← hfp, h, map_zero]
      have hi : Matrix.single i i (1 : ℂ) i i = 0 := congrArg (fun X : Mat => X i i) hz
      rw [Matrix.single_apply_same] at hi
      exact one_ne_zero hi
    -- Refine the nonzero idempotent into primitive idempotents in its Peirce-one space.
    obtain ⟨m, q, hq, hprim, hqle, hsum⟩ := SequentialRules.idempotent_has_primitive_frame (hidem i) hne
    obtain ⟨j, hj⟩ : ∃ j, q j ≠ 0 := by
      by_contra! hall
      exact hne (by simpa only [hall, Finset.sum_const_zero] using hsum.symm)
    let B := f (q j)
    have hPeirce : B + B = E i * B + B * E i := by
      simpa only [hqle j, hfp, B] using hmul (p i) (q j)
    -- The Peirce-one equation forces B to be supported at the (i,i) entry.
    have hL : E i * B = E i * B * E i := by
      apply add_left_cancel (a := E i * B)
      simpa only [mul_add, ← mul_assoc, hEE] using
        congrArg (fun X : Mat => E i * X) hPeirce
    have hR : B * E i = E i * B * E i := by
      apply add_right_cancel (b := B * E i)
      simpa only [add_mul, mul_assoc, hEE] using
        congrArg (fun X : Mat => X * E i) hPeirce
    let z := B i i
    have hB : B = Matrix.single i i z := by
      rw [hL, hR] at hPeirce
      exact (cancel_double hPeirce).trans (by
        simp only [E]
        rw [Matrix.single_mul_mul_single, one_mul, mul_one])
    have hBs : B * B = B := by simpa only [hq.idem j, B] using (hsquare (q j)).symm
    rw [hB, Matrix.single_mul_single_same] at hBs
    have hz : IsIdempotentElem z := by
      change z * z = z
      simpa only [Matrix.single_apply_same] using congrArg (fun X : Mat => X i i) hBs
    have hz0 : z ≠ 0 := by
      intro h0
      apply hj
      apply hf
      rw [map_zero]
      change B = 0
      rw [hB, h0, Matrix.single_zero]
    have hz1 := (IsIdempotentElem.iff_eq_zero_or_one.mp hz).resolve_left hz0
    have hqi : q j = p i := hf (by
      rw [hfp]
      change B = E i
      rw [hB, hz1])
    exact hqi ▸ hprim j
  · apply hf
    rw [map_sum, hf1]
    simp_rw [hfp]
    exact Matrix.sum_single_one
  · intro i
    change M.map (p i) = C (coordDiag i)
    simpa only [hE] using hp i

theorem frame_connectivity {n : ℕ} (M : ComplexModel J n) (_hn : 2 ≤ n)
    (F G : JordanFrame J n) :
    Relation.ReflTransGen (fun A B : JordanFrame J n => Adjacent A B) F G := by
  classical
  obtain ⟨U, hU⟩ := complex_frame_basis M F
  obtain ⟨V, hV⟩ := complex_frame_basis M G
  let R := Relation.ReflTransGen (fun A B : JordanFrame J n => Adjacent A B)
  have lift_move {A B : JordanFrame J n} {X Y : Matrix.unitaryGroup (Fin n) ℂ}
      (hX : BasisRep M A X) (hY : BasisRep M B Y) (h : TwoColumnMove X Y) : Adjacent A B := by
    obtain ⟨i, j, hij, hsum, hfix⟩ := h
    refine ⟨i, j, hij, M.injective ?_, fun k hki hkj => M.injective ?_⟩
    · rw [map_add, map_add, hX i, hX j, hY i, hY j]
      simpa only [adjointAction, Matrix.add_mul, Matrix.mul_add] using hsum
    · exact (hX k).trans ((hfix k hki hkj).trans (hY k).symm)
  have extend {Y : Matrix.unitaryGroup (Fin n) ℂ}
      (walk : Relation.ReflTransGen (TwoColumnMove (n := n)) U Y) :
      ∃ B : JordanFrame J n, R F B ∧ BasisRep M B Y := by
    induction walk with
    | refl => exact ⟨F, .refl, hU⟩
    | tail _ edge ih =>
      obtain ⟨B, hFB, hB⟩ := ih
      obtain ⟨C, hC⟩ := unitary_represents_frame M _
      exact ⟨C, .tail hFB (lift_move hB hC edge), hC⟩
  let rec install (S : Finset (Fin n)) (k : Fin n) (hk : k ∉ S)
      (X : Matrix.unitaryGroup (Fin n) ℂ) (hX : MatchedColumns S X V) :
      ∃ W : Matrix.unitaryGroup (Fin n) ℂ,
        Relation.ReflTransGen (TwoColumnMove (n := n)) X W ∧ MatchedColumns (insert k S) W V := by
    by_cases hm : 1 < (ColumnSupport X V k).card
    · obtain ⟨Y, hXY, hY, hlt⟩ := reduce_column_support S k hk X V hX hm
      obtain ⟨W, hYW, hW⟩ := install S k hk Y hY
      exact ⟨W, .head hXY hYW, hW⟩
    · obtain ⟨W, rfl | hXW, hW⟩ := place_single_column S k hk X V hX (le_of_not_gt hm)
      · exact ⟨W, .refl, hW⟩
      · exact ⟨W, .single hXW, hW⟩
  termination_by (ColumnSupport X V k).card
  decreasing_by exact hlt
  have reach (S : Finset (Fin n)) :
      ∃ W : Matrix.unitaryGroup (Fin n) ℂ,
        Relation.ReflTransGen (TwoColumnMove (n := n)) U W ∧ MatchedColumns S W V := by
    induction S using Finset.induction_on with
    | empty => exact ⟨U, .refl, by simp [MatchedColumns]⟩
    | @insert k S hk ih =>
      obtain ⟨W, hWalk, hS⟩ := ih
      obtain ⟨W', hWalk', hS'⟩ := install S k hk W hS
      exact ⟨W', hWalk.trans hWalk', hS'⟩
  obtain ⟨W, hWalk, hAll⟩ := reach Finset.univ
  obtain ⟨B, hFB, hB⟩ := extend hWalk
  have hBG : B = G := by
    cases B
    cases G
    congr
    exact funext fun k => M.injective ((hB k).trans
      ((hAll k (Finset.mem_univ k)).trans (hV k).symm))
  exact hBG ▸ hFB

end SequentialRules.Master
