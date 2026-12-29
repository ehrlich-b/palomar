/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.RealImaginaryPart
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Effects, the five laws and the twisted rules

The effects of a C⋆-algebra, the five laws `Twist.Laws` with a sum that may be undefined, the
textbook rule `Twist.textbook`, and for each real `t` the twisted rule `Twist.twist t`, which sends
`a, b` to `a^(1/2 + i t) · b · a^(1/2 - i t)`. The rule with `t = 0` is the textbook rule
(`Twist.twist_zero`).
-/

@[expose] public section

universe u v w

noncomputable section
namespace Twist
open scoped MatrixOrder Matrix.Norms.L2Operator lp
open ComplexConjugate

/-- The `n × n` complex matrices. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
/-- Two copies `ℓ² ⊕ ℓ²` of the square-summable sequences. -/
abbrev Two := WithLp 2 (ℓ²(ℕ, ℂ) × ℓ²(ℕ, ℂ))
/-- The bounded complex-linear operators on `H`. -/
abbrev Op (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H

/-- The exponent `1/2 + i t`. -/
def z (t : ℝ) : ℂ := 1 / 2 + (t : ℂ) * Complex.I
/-- For `t ≠ 0`, `q t = e^(-π/|t|)` lies in `(0, 1)` and `(q t)^(i t) = -1`. At zero, `q 0 = 1`. -/
def q (t : ℝ) := Real.exp (-Real.pi / |t|)

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
/-- The effects: the elements `a` with `0 ≤ a ≤ 1`. -/
abbrev Eff (A : Type u) [CStarAlgebra A] [PartialOrder A] := Set.Icc (0 : A) 1
/-- The effect 0. -/
def zero : Eff A := ⟨0, le_rfl, zero_le_one⟩
/-- The effect 1. -/
def one : Eff A := ⟨1, zero_le_one, le_rfl⟩
/-- The effect `1 - x`. -/
def compl (x : Eff A) : Eff A :=
  ⟨1 - x.val, sub_nonneg.mpr x.property.2, sub_le_self 1 x.property.1⟩
open Classical in
/-- The sum of two effects, if it is an effect, and `none` if it isn't. -/
def sum (x y : Eff A) : Option (Eff A) :=
  if h : x.val + y.val ≤ 1 then some ⟨_, add_nonneg x.property.1 y.property.1, h⟩ else none

/-- The order of `x` and `y` doesn't matter. -/
def Compatible (seq : Eff A → Eff A → Eff A) (x y : Eff A) := seq x y = seq y x

/-- The five laws, stated with the partly defined sum. `Solution.lean` proves that they are those of
`SequentialProduct.FiveLaws`. -/
structure Laws (seq : Eff A → Eff A → Eff A) : Prop where
  S1 : ∀ x y z w, sum y z = some w → sum (seq x y) (seq x z) = some (seq x w)
  S2 : ∀ x, seq one x = x
  S3 : ∀ x y, seq x y = zero → seq y x = zero
  S4 : ∀ x y, Compatible seq x y → Compatible seq x (compl y) ∧
    ∀ z, seq x (seq y z) = seq (seq x y) z
  S5 : ∀ z x y, Compatible seq z x → Compatible seq z y →
    Compatible seq z (seq x y) ∧ ∀ w, sum x y = some w → Compatible seq z w

/-- The power `a^(1/2 + i t)` of a positive `a`, with `0^(1/2 + i t) = 0`. -/
def power (t : ℝ) (a : A) := cfc (fun x : ℂ => x ^ z t) a
/-- `a^(1/2 + i t) · b · a^(1/2 - i t)`. -/
def act (t : ℝ) (a b : A) := power t a * b * star (power t a)
/-- `√a · b · √a`. -/
def plain (a b : A) := CFC.sqrt a * b * CFC.sqrt a
/-- `a^(1/2 + i t) · b^(1/2 - i t)`. It is normal if and only if the order of `a` and `b` doesn't
matter under the twisted rule (`compat_iff`). -/
def mixed (t : ℝ) (a b : A) := power t a * star (power t b)

/-- The diagonal matrix with entries `1, q, q, …`. -/
def first {n : ℕ} (t : ℝ) : Mat n :=
  Matrix.diagonal (fun i => if i.val = 0 then 1 else (q t : ℂ))
/-- The matrix whose upper left `2 × 2` block has all entries `1/2`. All other entries are 0. -/
def second (n : ℕ) : Mat n :=
  fun i j => if i.val < 2 ∧ j.val < 2 then 1 / 2 else 0

/-- There are two effects on `ℓ² ⊕ ℓ²` that don't commute, although their order doesn't matter under
the twisted rule. -/
def HasPair (t : ℝ) := ∃ a b : Op Two, IsStrictlyPositive a ∧ a ≤ 1 ∧
  IsStrictlyPositive b ∧ b ≤ 1 ∧ IsStarNormal (mixed t a b) ∧ ¬ Commute a b

open scoped ComplexOrder
variable {a b : A}

lemma z_pos (t : ℝ) : 0 < (z t).re := by simp [z]
lemma z_ne (t : ℝ) : z t ≠ 0 := fun h => (z_pos t).ne' (by rw [h]; rfl)

lemma cp_cont (t : ℝ) (ha : 0 ≤ a) :
    ContinuousOn (fun x : ℂ => x ^ z t) (spectrum ℂ a) := by
  intro x hx
  exact (Complex.continuousAt_cpow_const_of_re_pos
    (.inl (Complex.nonneg_iff.mp (spectrum_nonneg_of_nonneg ha hx)).1) (z_pos t)).continuousWithinAt

lemma scalar_abs (t : ℝ) {x : ℂ} (hx : 0 ≤ x) :
    x ^ z t * star (x ^ z t) = x := by
  by_cases h : x = 0
  · simp [h, Complex.zero_cpow (z_ne t)]
  have arg : x.arg ≠ Real.pi := by
    rw [Complex.eq_re_of_ofReal_le (z := x) (r := 0) (by simpa using hx),
      Complex.arg_ofReal_of_nonneg (Complex.nonneg_iff.mp hx).1]
    exact Real.pi_pos.ne
  have eq : z t + star (z t) = 1 := by apply Complex.ext <;> simp [z]; ring
  have e := Complex.cpow_conj x (z t) arg
  rw [← Complex.star_def, hx.isSelfAdjoint.star_eq] at e
  rw [← e, ← Complex.cpow_add _ _ h, eq, Complex.cpow_one]

omit [PartialOrder A] [StarOrderedRing A] in
lemma power_normal (t : ℝ) (a : A) : IsStarNormal (power t a) := cfc_predicate _ _
lemma power_abs (t : ℝ) (ha : 0 ≤ a) : power t a * star (power t a) = a := by
  have c := cp_cont t ha
  rw [power, ← cfc_star, ← cfc_mul _ (fun x : ℂ => star (x ^ z t)) _ c (continuous_star.comp_continuousOn c)]
  exact (cfc_congr (g := fun x : ℂ => x)
    (fun x hx => scalar_abs t (spectrum_nonneg_of_nonneg ha hx))).trans
    (cfc_id' ℂ a ha.isSelfAdjoint.isStarNormal)

lemma abs_power (t : ℝ) (ha : 0 ≤ a) : star (power t a) * power t a = a :=
  (power_normal t a).star_comm_self.eq.trans (power_abs t ha)

lemma closed (t : ℝ) (a b : Eff A) : act t a.val b.val ∈ Set.Icc (0 : A) 1 := by
  refine ⟨star_right_conjugate_nonneg b.property.1 _, ?_⟩
  have h := star_right_conjugate_le_conjugate b.property.2 (power t a.val)
  rw [mul_one, power_abs t a.property.1] at h
  exact h.trans a.property.2

lemma plain_closed (a b : Eff A) : plain a.val b.val ∈ Set.Icc (0 : A) 1 := by
  have p := CFC.sqrt_nonneg a.val
  have h := IsSelfAdjoint.conjugate_le_conjugate b.property.2 p.isSelfAdjoint
  rw [mul_one, CFC.sqrt_mul_sqrt_self _ a.property.1] at h
  exact ⟨conjugate_nonneg_of_nonneg b.property.1 p, h.trans a.property.2⟩

/-- The twisted rule `a^(1/2 + i t) · b · a^(1/2 - i t)`. -/
def twist (t : ℝ) (a b : Eff A) : Eff A := ⟨_, closed t a b⟩
/-- The textbook rule `√a · b · √a`. -/
def textbook (a b : Eff A) : Eff A := ⟨_, plain_closed a b⟩

lemma sum_eq {x y w : Eff A} : sum x y = some w ↔ x.val + y.val = w.val := by
  unfold sum
  split
  · rw [Option.some.injEq, Subtype.ext_iff]
  · exact iff_of_false (by simp) (fun h => by rename_i k; exact k (h ▸ w.property.2))

lemma mixed_abs (t : ℝ) (hb : 0 ≤ b) :
    mixed t a b * star (mixed t a b) = act t a b := by
  rw [mixed, star_mul, star_star, ← mul_assoc, mul_assoc (power t a), abs_power t hb, act]
omit [PartialOrder A] [StarOrderedRing A] in
lemma mixed_star (t : ℝ) (a b : A) : star (mixed t a b) = mixed t b a := by
  rw [mixed, star_mul, star_star, mixed]
lemma compat_iff (t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    act t a b = act t b a ↔ IsStarNormal (mixed t a b) := by
  rw [← mixed_abs t hb, ← mixed_abs t ha (a := b), ← mixed_star t a b, star_star]
  exact ⟨fun h => ⟨h.symm⟩, fun h => h.star_comm_self.eq.symm⟩

end Twist
end

/- For commuting positive inputs use a + i b as a single normal generator. -/
noncomputable section
namespace Twist
open ComplexStarModule ComplexConjugate
open scoped ComplexOrder
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {a b : A}

lemma comm_power (t : ℝ) (ha : 0 ≤ a) (h : Commute a b) : Commute (power t a) b :=
  h.cfc (by rw [ha.isSelfAdjoint.star_eq]; exact h) _

lemma comm_star_power (t : ℝ) (ha : 0 ≤ a) (h : Commute a b) : Commute (star (power t a)) b := by
  rw [power, ← cfc_star]
  exact h.cfc (by rw [ha.isSelfAdjoint.star_eq]; exact h) _

lemma act_comm (t : ℝ) (ha : 0 ≤ a) (h : Commute a b) : act t a b = a * b := by
  rw [act, mul_assoc, ← (comm_star_power t ha h).eq, ← mul_assoc, power_abs t ha]

lemma pow_comp (t : ℝ) {x : A} (hx : IsStarNormal x) (f : ℂ → ℂ)
    (hf : ContinuousOn f (spectrum ℂ x)) (e : cfc f x = a) (ha : 0 ≤ a) :
    power t a = cfc (fun y => f y ^ z t) x := by
  have c := cp_cont t ha
  rw [← e, cfc_map_spectrum f x hx hf] at c
  rw [power, ← e, cfc_comp' (fun y : ℂ => y ^ z t) f x c hf hx]

lemma power_mul (t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : Commute a b) :
    power t (a*b) = power t a * power t b := by
  let x := a + Complex.I • b
  have na := ha.isSelfAdjoint.isStarNormal
  have nb := hb.isSelfAdjoint.isStarNormal
  have nx : IsStarNormal x := Commute.isStarNormal_add (by
    rw [star_smul, hb.isSelfAdjoint.star_eq]; exact h.smul_right _)
  let f := fun y : ℂ => (y.re : ℂ)
  let g := fun y : ℂ => (y.im : ℂ)
  have cf : ContinuousOn f (spectrum ℂ x) := by unfold f; fun_prop
  have cg : ContinuousOn g (spectrum ℂ x) := by unfold g; fun_prop
  have ea : cfc f x = a := by
    rw [cfc_re_id x nx]
    simp [x, realPart_I_smul, hb.isSelfAdjoint.imaginaryPart, ha.isSelfAdjoint.coe_realPart]
  have eb : cfc g x = b := by
    rw [cfc_im_id x nx]
    simp [x, imaginaryPart_I_smul, ha.isSelfAdjoint.imaginaryPart, hb.isSelfAdjoint.coe_realPart]
  have e : cfc (fun y => f y * g y) x = a*b := by rw [cfc_mul _ _ _ cf cg, ea, eb]
  have fa : Set.MapsTo f (spectrum ℂ x) (spectrum ℂ a) := by
    rw [← ea, cfc_map_spectrum _ _ nx cf]; exact Set.mapsTo_image _ _
  have gb : Set.MapsTo g (spectrum ℂ x) (spectrum ℂ b) := by
    rw [← eb, cfc_map_spectrum _ _ nx cg]; exact Set.mapsTo_image _ _
  rw [pow_comp t nx _ (cf.mul cg) e (h.mul_nonneg ha hb), pow_comp t nx _ cf ea ha,
      pow_comp t nx _ cg eb hb, ← cfc_mul (fun y => f y ^ z t) (fun y => g y ^ z t) x ((cp_cont t ha).comp cf fa)
        ((cp_cont t hb).comp cg gb)]
  exact cfc_congr fun y hy => Complex.ofReal_mul_cpow
    (Complex.nonneg_iff.mp (spectrum_nonneg_of_nonneg ha (fa hy))).1 _ _

end Twist
end

/- Identify the adjoint with the conjugate exponent and the zero twist with the square root. -/
noncomputable section
namespace Twist
open scoped ComplexOrder
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {a : A}

lemma conjugate_power (t : ℝ) (ha : 0 ≤ a) :
    star (power t a) = cfc (fun x : ℂ => x ^ star (z t)) a := by
  rw [power, ← cfc_star]
  apply cfc_congr
  intro x hx
  have h : 0 ≤ x := spectrum_nonneg_of_nonneg ha hx
  have arg : x.arg ≠ Real.pi := by
    rw [Complex.eq_re_of_ofReal_le (z := x) (r := 0) (by simpa using h),
      Complex.arg_ofReal_of_nonneg (Complex.nonneg_iff.mp h).1]
    exact Real.pi_pos.ne
  have e := Complex.cpow_conj x (z t) arg
  rw [← Complex.star_def, h.isSelfAdjoint.star_eq] at e
  exact e.symm

lemma power_zero_sa (ha : 0 ≤ a) : IsSelfAdjoint (power 0 a) := by
  rw [IsSelfAdjoint, conjugate_power 0 ha, power, show star (z 0) = z 0 by simp [z]]

lemma power_zero (ha : 0 ≤ a) : power 0 a = CFC.sqrt a := by
  have s := CFC.sqrt_nonneg a
  have e := power_mul 0 s s (Commute.refl _)
  rw [CFC.sqrt_mul_sqrt_self _ ha] at e
  apply Eq.symm
  apply CFC.sqrt_unique
  · simpa only [(power_zero_sa ha).star_eq] using abs_power 0 ha
  · rw [e]
    simpa only [(power_zero_sa s).star_eq] using star_mul_self_nonneg (power 0 (CFC.sqrt a))

theorem twist_zero : twist (A := A) 0 = textbook := by
  funext a b
  apply Subtype.ext
  change act 0 a.val b.val = plain a.val b.val
  rw [act, (power_zero_sa a.property.1).star_eq, power_zero a.property.1, plain]
end Twist
end

/- Two spectral values. The phase is minus one for either sign of t. -/
noncomputable section
namespace Twist
open ComplexConjugate
/-- The square root of `q t`. -/
def r (t : ℝ) := Real.exp ((-Real.pi / |t|) / 2)

lemma rpos (t : ℝ) : 0 < r t := Real.exp_pos _
lemma rlt {t : ℝ} (ht : t ≠ 0) : r t < 1 := Real.exp_lt_one_iff.mpr
  (div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos)
    (abs_pos.mpr ht)) (by norm_num))
lemma rsq (t : ℝ) : r t * r t = q t := by rw [r, ← Real.exp_add, add_halves, q]

lemma phase {t : ℝ} (ht : t ≠ 0) : (q t : ℂ) ^ z t = -(r t : ℂ) := by
  let s := -Real.pi / |t|
  have hp : 0 < q t := Real.exp_pos _
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'), ← Complex.ofReal_log hp.le,
      q, Real.log_exp, z, mul_add, Complex.exp_add]
  have e : Complex.exp ((s : ℂ) * (t * Complex.I)) = -1 := by
    have m : s * t = Real.pi ∨ s * t = -Real.pi := by
      rcases lt_or_gt_of_ne ht with h|h
      · left; unfold s; rw [abs_of_neg h]; field_simp
      · right; unfold s; rw [abs_of_pos h]; field_simp
    rw [← mul_assoc, ← Complex.ofReal_mul]
    rcases m with h|h
    · rw [h, Complex.exp_pi_mul_I]
    · rw [h, Complex.ofReal_neg, neg_mul, Complex.exp_neg_pi_mul_I]
  unfold s at e
  rw [e, mul_neg_one, r, Complex.ofReal_exp, mul_one_div, Complex.ofReal_div _ 2, Complex.ofReal_ofNat]

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {p : A}

/-- `p + s (1 - p)`: 1 on the range of the projection `p`, and `s` on the rest. -/
def block (p : A) (s : ℝ) := p + s • (1 - p)
lemma block_pos (hp : IsStarProjection p) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ block p s :=
  add_nonneg hp.nonneg (smul_nonneg hs hp.one_sub.nonneg)
lemma block_le (hp : IsStarProjection p) {s : ℝ} (hs : s ≤ 1) : block p s ≤ 1 := by
  have h := smul_le_smul_of_nonneg_right hs hp.one_sub.nonneg
  rw [one_smul] at h
  exact (add_le_add_right h p).trans_eq (add_sub_cancel _ _)

omit [PartialOrder A] [StarOrderedRing A] in
lemma block_mul (hp : IsStarProjection p) (s u : ℝ) :
    block p s * block p u = block p (s * u) := by
  have e := hp.isIdempotentElem.eq
  simp only [block, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul,
    mul_one, one_mul, e, sub_self, smul_zero, add_zero, add_sub_cancel_left, smul_smul, mul_comm u s]

lemma block_strict (hp : IsStarProjection p) {s : ℝ} (hs : 0 < s) :
    IsStrictlyPositive (block p s) := by
  refine ⟨block_pos hp hs.le, ⟨⟨block p s, block p s⁻¹, ?_, ?_⟩, rfl⟩⟩
  · rw [block_mul hp, mul_inv_cancel₀ hs.ne', block, one_smul, add_sub_cancel]
  · rw [block_mul hp, inv_mul_cancel₀ hs.ne', block, one_smul, add_sub_cancel]

omit [PartialOrder A] [StarOrderedRing A] in
lemma block_cfc (hp : IsStarProjection p) (s : ℝ) :
    cfc (fun x : ℂ => x + (s : ℂ) * (1-x)) p = block p s := by
  have n := hp.isSelfAdjoint.isStarNormal
  rw [cfc_add .., cfc_const_mul .., cfc_sub .., cfc_id' ℂ p n, cfc_const 1 p n, map_one, block,
    Complex.coe_smul]

lemma block_power {t : ℝ} (ht : t ≠ 0) (hp : IsStarProjection p) :
    power t (block p (q t)) = block p (-r t) := by
  rw [pow_comp t hp.isSelfAdjoint.isStarNormal _ (by fun_prop) (block_cfc hp (q t))
    (block_pos hp (Real.exp_pos _).le), ← block_cfc hp (-r t)]
  apply cfc_congr
  intro x hx
  rcases hp.isIdempotentElem.spectrum_subset ℂ hx with h|h
  · rw [h]; simp [phase ht]
  · have : x = 1 := h
    simp [this]

end Twist
end
