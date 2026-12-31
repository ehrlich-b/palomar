module

public import SequentialRules.Selectors.Hermitian

@[expose] public section


/-! The positive-definite Cayley-Dickson octonion convention. -/
noncomputable section
namespace SequentialRules.Selectors

def octBar : Oct →ₗ[ℝ] Oct where
  toFun := octConj
  map_add' := by intros; simp [octConj, add_comm]
  map_smul' := by intros; simp [octConj, Quaternion.star_smul]

def octRe : Oct →ₗ[ℝ] ℝ where
  toFun a := a.1.re
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def octBilin : Oct →ₗ[ℝ] Oct →ₗ[ℝ] Oct :=
  LinearMap.mk₂ ℝ octMul
    (by intros; apply Prod.ext <;> simp [octMul, add_mul, mul_add] <;> abel)
    (by intros; simp [octMul, smul_sub, smul_add])
    (by intros; apply Prod.ext <;> simp [octMul, add_mul, mul_add] <;> abel)
    (by intros; simp [octMul, Quaternion.star_smul, smul_sub, smul_add])

def size (x : Oct) := Quaternion.normSq x.1 + Quaternion.normSq x.2

theorem norm_bar (x : Oct) : octMul x (octConj x) = size x • octOne := by
  apply Prod.ext <;> simp [octConj, octMul, size, octOne, Quaternion.self_mul_star,
    Quaternion.star_mul_self, ← Quaternion.coe_mul_eq_smul]

theorem norm_re (x : Oct) : (octMul x (octConj x)).1.re = size x := by
  rw [norm_bar]
  change size x * 1 = size x
  rw [mul_one]

theorem re_assoc (a b c : Oct) :
    (octMul (octMul a b) c).1.re = (octMul a (octMul b c)).1.re := by
  simp [octMul, Quaternion.re_mul]
  ring

def octScalars : Scalars Oct where
  mul := octBilin
  bar := octBar
  e := octOne
  re := octRe
  left := by intro a; change octMul octOne a = a; simp [octMul, octOne]
  right := by intro a; change octMul a octOne = a; simp [octMul, octOne]
  bar_e := by change octConj octOne = _; simp [octConj, octOne]
  re_e := rfl
  anti := by
    intro a b
    change octConj (octMul a b) = octMul (octConj b) (octConj a)
    simp [octConj, octMul, add_comm]
  fixed := by
    intro a h
    have h₁ : star a.1 = a.1 := congrArg Prod.fst h
    have h₂ : -a.2 = a.2 := congrArg Prod.snd h
    change a = a.1.re • octOne
    apply Prod.ext
    · simpa [octOne, ← Quaternion.coe_mul_eq_smul] using Quaternion.star_eq_self.mp h₁
    · have hz : (2 : ℝ) • a.2 = 0 := by rw [two_smul, ← neg_eq_iff_add_eq_zero, h₂]
      simpa [octOne] using (smul_eq_zero.mp hz).resolve_left two_ne_zero
  symm := by
    intro a b
    change (octMul a b).1.re = (octMul b a).1.re
    simp [octMul, Quaternion.re_mul]
    ring
  assoc := re_assoc
  pos := by
    intro a
    change 0 ≤ (octMul a (octConj a)).1.re
    rw [norm_re]
    exact add_nonneg Quaternion.normSq_nonneg Quaternion.normSq_nonneg
  definite := by
    intro a h
    change (octMul a (octConj a)).1.re = 0 at h
    rw [norm_re, size, add_eq_zero_iff_of_nonneg Quaternion.normSq_nonneg
      Quaternion.normSq_nonneg, Quaternion.normSq_eq_zero, Quaternion.normSq_eq_zero] at h
    exact Prod.ext h.1 h.2

theorem oct_norm (a : Oct) :
    octScalars.mul a (octScalars.bar a) =
      octScalars.re (octScalars.mul a (octScalars.bar a)) • octScalars.e := by
  change octMul a (octConj a) = (octMul a (octConj a)).1.re • octOne
  rw [norm_re, norm_bar]

theorem oct_cancel (a b : Oct) :
    octScalars.mul a (octScalars.mul (octScalars.bar a) b) =
      octScalars.re (octScalars.mul a (octScalars.bar a)) • b := by
  change octMul a (octMul (octConj a) b) = (octMul a (octConj a)).1.re • b
  rw [norm_re]
  apply Prod.ext
  · simp only [octMul, octConj, star_add, star_mul, star_star, star_neg, mul_add, add_mul,
      mul_neg, neg_mul, sub_neg_eq_add, Prod.fst_add, size, add_smul]
    rw [← mul_assoc a.1 (star a.1), mul_assoc b.1 (star a.2), Quaternion.self_mul_star,
      Quaternion.star_mul_self, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul]
    simp only [mul_assoc]
    abel
  · simp only [octMul, octConj, star_add, star_mul, star_star, star_neg, mul_add, add_mul,
      mul_neg, neg_mul, sub_neg_eq_add, Prod.snd_add, size, add_smul]
    rw [mul_assoc b.2 (star a.1), ← mul_assoc a.2 (star a.2), Quaternion.star_mul_self,
      Quaternion.self_mul_star, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul]
    simp only [mul_assoc]
    abel

end SequentialRules.Selectors
