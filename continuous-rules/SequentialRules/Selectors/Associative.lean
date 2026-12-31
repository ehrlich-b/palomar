module

public import SequentialRules.Selectors.MatrixModel

@[expose] public section


noncomputable section
namespace SequentialRules.Selectors

theorem Scalars.jordan_of_assoc {K : Type} [AddCommGroup K] [Module ℝ K] (D : Scalars K)
    (h : ∀ a b c, D.mul (D.mul a b) c = D.mul a (D.mul b c)) (n : ℕ) : D.Jordan n := by
  have a (x y z : Mat K n) : D.raw (D.raw x y) z = D.raw x (D.raw y z) := by
    ext i j
    simp only [Scalars.raw, rawMatMul, map_sum, LinearMap.sum_apply, h]
    rw [Finset.sum_comm]
  intro x y
  rw [D.square]
  simp only [Scalars.sym, D.raw_smul, D.raw_smul', D.raw_add, D.raw_add', a]
  module

section
variable {K : Type} [Ring K] [Algebra ℝ K] [StarRing K]

def assocScalars (r : K →ₗ[ℝ] ℝ) (hr : r 1 = 1)
    (hs : ∀ (s : ℝ) (a : K), star (s • a) = s • star a)
    (hf : ∀ a, star a = a → a = r a • (1 : K))
    (hc : ∀ a b, r (a * b) = r (b * a))
    (hp : ∀ a, 0 ≤ r (a * star a)) (hd : ∀ a, r (a * star a) = 0 → a = 0) :
    Scalars K where
  mul := LinearMap.mul ℝ K
  bar := { toFun := star, map_add' := star_add, map_smul' := hs }
  e := 1
  re := r
  left := one_mul
  right := mul_one
  bar_e := star_one _
  re_e := hr
  anti := star_mul
  fixed := hf
  symm := hc
  assoc := fun a b c => congrArg r (mul_assoc a b c)
  pos := hp
  definite := hd

end

def realScalars : Scalars ℝ :=
  assocScalars LinearMap.id rfl (by intros; rfl) (by simp) mul_comm
    (fun x => mul_self_nonneg x) (by simp)

def complexScalars : Scalars ℂ :=
  assocScalars Complex.reLm rfl (by intros; simp)
    (by
      intro a h
      have hi := congrArg Complex.im h
      simp at hi
      apply Complex.ext <;> simp [Complex.real_smul]
      linarith)
    (fun x y => by rw [mul_comm])
    (by intro a; simpa [Complex.normSq_apply] using Complex.normSq_nonneg a)
    (by intro a; simpa [Complex.normSq_apply] using (Complex.normSq_eq_zero (z := a)).mp)

def quatScalars : Scalars (Quaternion ℝ) :=
  assocScalars
    { toFun := fun a : Quaternion ℝ => a.re
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    rfl (fun r a => Quaternion.star_smul r a)
    (by
      intro a h
      rw [Quaternion.star_eq_self] at h
      change a = a.re • (1 : Quaternion ℝ)
      rw [← Quaternion.coe_mul_eq_smul, mul_one]
      exact h)
    (by intro a b; change (a * b).re = (b * a).re; simp only [Quaternion.re_mul]; ring)
    (fun _ => Quaternion.normSq_nonneg)
    (fun _ => Quaternion.normSq_eq_zero.mp)

theorem real_model {n : ℕ} (hn : 0 < n) :
    ∃ A : Object, Simple A.V ∧ Nonempty (RealModel A.V n) :=
  realScalars.model hn (realScalars.jordan_of_assoc (fun a b c => mul_assoc a b c) n)

theorem complex_model {n : ℕ} (hn : 0 < n) :
    ∃ A : Object, Simple A.V ∧ Nonempty (ComplexModel A.V n) :=
  complexScalars.model hn (complexScalars.jordan_of_assoc (fun a b c => mul_assoc a b c) n)

theorem quaternion_model {n : ℕ} (hn : 0 < n) :
    ∃ A : Object, Simple A.V ∧ Nonempty (QuaternionModel A.V n) :=
  quatScalars.model hn (quatScalars.jordan_of_assoc (fun a b c => mul_assoc a b c) n)

end SequentialRules.Selectors
