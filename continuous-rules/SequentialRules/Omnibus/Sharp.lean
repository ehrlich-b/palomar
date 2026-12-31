module

public import SequentialRules.Split.Classification.Jordan

@[expose] public section


noncomputable section
open EuclideanJordan
namespace SequentialRules.Omnibus

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J]

theorem compl_idem {p : J} (hp : Idempotent p) : Idempotent (1 - p) := by
  have h : p * 1 = p :=
    (EuclideanJordanAlgebra.mul_comm _ _).trans (EuclideanJordanAlgebra.one_mul _)
  change (1 - p) * (1 - p) = 1 - p
  rw [sub_mul, EuclideanJordanAlgebra.one_mul, mul_sub, h, hp, sub_self, sub_zero]

theorem idem_effect {p : J} (hp : Idempotent p) : IsEffect p :=
  ⟨⟨p, hp⟩, ⟨1 - p, compl_idem hp⟩⟩

variable [FiniteDimensional ℝ J]

theorem kills_compl (P : SequentialProduct J) {p : J} (hp : Idempotent p) :
    P.sp p (1 - p) = 0 := by
  have he := idem_effect hp
  have hc := idem_effect (compl_idem hp)
  have hh : P.sp p (1 - p) = P.sp (1 - p) p := P.S6_compl p p he he rfl
  apply orth_idem p (1 - p) _ hp (compl_idem hp)
  · rw [EuclideanJordanAlgebra.mul_comm, sub_mul, EuclideanJordanAlgebra.one_mul, hp, sub_self]
  · exact (P.closed _ _ he hc).1
  · exact (zero_unit P _ _ he hc).2.2.2.2
  · rw [hh]
    exact (zero_unit P _ _ hc he).2.2.2.2

theorem fixes_below (P : SequentialProduct J) {p x : J} (hp : Idempotent p)
    (hx : IsEffect x) (hle : Below x p) : P.sp p x = x := by
  have he := idem_effect hp
  have hc := idem_effect (compl_idem hp)
  have hz : P.sp (1 - p) x = 0 := by
    have h := monotone_right P _ _ _ hc hx he hle
    have hzero := P.S4 _ _ he hc (kills_compl P hp)
    have hn := (square_cone_selfdual _).mp h _ (P.closed _ _ hc hx).1
    unfold Below at h
    rw [hzero, zero_sub, inner_neg_left] at hn
    exact inner_self_eq_zero.mp (le_antisymm (neg_nonneg.mp hn) real_inner_self_nonneg)
  have hz' := P.S4 _ _ hc hx hz
  have h := P.S6_compl _ _ hx hc (hz'.trans hz.symm)
  unfold Compatible at h
  rw [sub_sub_cancel] at h
  have ha := (leftMap P x).map_sub 1 p
  have hl := (leftMap_spec P x hx).1
  rw [hl _ hc, hz', hl _ (idem_effect (EuclideanJordanAlgebra.one_mul (1 : J))),
    (zero_unit P _ _ hx he).2.2.1, hl _ he, h] at ha
  exact (sub_eq_zero.mp ha.symm).symm

/-- Positivity on the whole pencil of squares forces the linear coefficient
to vanish when the quadratic coefficient vanishes. -/
theorem kill_mixed (L : J →L[ℝ] J) (hL : ∀ x, Positive x → Positive (L x))
    (q : J) (hq : Idempotent q) (hz : L q = 0) (x : J) : L (q * x) = 0 := by
  have pair (z : J) (h : Positive z) : inner ℝ (L (q * x)) z = 0 := by
    have bound (t : ℝ) := (square_cone_selfdual _).mp
      (hL _ ⟨t • q + x, rfl⟩) z h
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, show q * q = q from hq,
      EuclideanJordanAlgebra.mul_comm x q, map_add, map_smul, hz, smul_zero, zero_add,
      inner_add_left, real_inner_smul_left] at bound
    by_contra hn
    have bad := bound ((-1 - inner ℝ (L (x * x)) z) / inner ℝ (L (q * x)) z / 2)
    have he := div_mul_cancel₀ (-1 - inner ℝ (L (x * x)) z) hn
    linarith
  have pos : Positive (L (q * x)) :=
    (square_cone_selfdual _).mpr fun z h => (pair z h).ge
  exact inner_self_eq_zero.mp (pair _ pos)

theorem compression (P : SequentialProduct J) (p b : J) (hp : Idempotent p)
    (hb : IsEffect b) : P.sp p b = Q p b := by
  have he := idem_effect hp
  obtain ⟨hl, hpos, _⟩ := leftMap_spec P p he
  have hz := (hl _ (idem_effect (compl_idem hp))).trans (kills_compl P hp)
  have absorb (x : J) : leftMap P p (p * x) = leftMap P p x := by
    have h := kill_mixed _ hpos _ (compl_idem hp) hz x
    rw [sub_mul, EuclideanJordanAlgebra.one_mul, map_sub] at h
    exact (sub_eq_zero.mp h).symm
  obtain ⟨R, hR⟩ := ProofSupply.luders_sufficiency (J := J)
  obtain ⟨hs, hs'⟩ := Split.sqrt_spec p he.1
  have root := Split.unique_positive_square _ _ hs he.1 (hs'.trans hp.symm)
  have eq : R.sp p b = Q p b := by rw [hR p b he hb, luders, root]
  have fix := fixes_below P hp (R.closed p b he hb) (zero_unit R p b he hb).2.2.2.2
  rw [← hl _ (R.closed p b he hb), eq] at fix
  rw [← hl _ hb, ← fix]
  rw [Q, hp, map_sub, map_smul, absorb, absorb, two_smul, add_sub_cancel_right]

end SequentialRules.Omnibus
