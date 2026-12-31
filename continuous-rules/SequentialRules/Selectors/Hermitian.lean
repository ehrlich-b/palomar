module

public import SequentialRules.Lib.Early.SimpleDecomposition

@[expose] public section


/-! Uniform construction for self-adjoint matrices over real composition algebras.
Only the Jordan identity will require distinguishing the associative and exceptional cases. -/

noncomputable section
open EuclideanJordan
namespace SequentialRules.Selectors

structure Scalars (K : Type) [AddCommGroup K] [Module ℝ K] where
  mul : K →ₗ[ℝ] K →ₗ[ℝ] K
  bar : K →ₗ[ℝ] K
  e : K
  re : K →ₗ[ℝ] ℝ
  left : ∀ a, mul e a = a
  right : ∀ a, mul a e = a
  bar_e : bar e = e
  re_e : re e = 1
  anti : ∀ a b, bar (mul a b) = mul (bar b) (bar a)
  fixed : ∀ a, bar a = a → a = re a • e
  symm : ∀ a b, re (mul a b) = re (mul b a)
  assoc : ∀ a b c, re (mul (mul a b) c) = re (mul a (mul b c))
  pos : ∀ a, 0 ≤ re (mul a (bar a))
  definite : ∀ a, re (mul a (bar a)) = 0 → a = 0

abbrev Mat (K : Type) (n : ℕ) := Matrix (Fin n) (Fin n) K

namespace Scalars
variable {K : Type} [AddCommGroup K] [Module ℝ K] (D : Scalars K) {n : ℕ}

def raw (x y : Mat K n) := rawMatMul (fun a b => D.mul a b) x y

def sym (x y : Mat K n) := (1/2 : ℝ) • (D.raw x y + D.raw y x)

def diag (n : ℕ) : Mat K n := Matrix.diagonal fun _ => D.e

def herm (n : ℕ) : Submodule ℝ (Mat K n) where
  carrier := {x | ∀ i j, D.bar (x j i) = x i j}
  zero_mem' := by intro i j; simp
  add_mem' := by
    intro x y hx hy i j
    simp only [Matrix.add_apply, map_add, hx i j, hy i j]
  smul_mem' := by
    intro r x hx i j
    simp only [Matrix.smul_apply, map_smul, hx i j]

theorem diag_mem : D.diag n ∈ D.herm n := by
  intro i j
  by_cases h : i = j
  · subst j; simp [diag, D.bar_e]
  simp [diag, Matrix.diagonal, h, Ne.symm h]

theorem adjoint {x y : Mat K n} (hx : x ∈ D.herm n) (hy : y ∈ D.herm n) (i j : Fin n) :
    D.bar (D.raw x y j i) = D.raw y x i j := by
  simp only [raw, rawMatMul, map_sum, D.anti]
  exact Finset.sum_congr rfl fun k _ => by rw [hy i k, hx k j]

theorem sym_mem {x y : Mat K n} (hx : x ∈ D.herm n) (hy : y ∈ D.herm n) :
    D.sym x y ∈ D.herm n := by
  intro i j
  simp only [sym, Matrix.smul_apply, Matrix.add_apply, map_smul, map_add,
    D.adjoint hx hy, D.adjoint hy hx, add_comm]

theorem raw_add (x y z : Mat K n) : D.raw (x + y) z = D.raw x z + D.raw y z := by
  ext i j
  simp [raw, rawMatMul, Finset.sum_add_distrib]

theorem raw_add' (x y z : Mat K n) : D.raw x (y + z) = D.raw x y + D.raw x z := by
  ext i j
  simp [raw, rawMatMul, Finset.sum_add_distrib]

theorem raw_smul (r : ℝ) (x y : Mat K n) : D.raw (r • x) y = r • D.raw x y := by
  ext i j
  simp [raw, rawMatMul, Finset.smul_sum]

theorem raw_smul' (r : ℝ) (x y : Mat K n) : D.raw x (r • y) = r • D.raw x y := by
  ext i j
  simp [raw, rawMatMul, Finset.smul_sum]

theorem comm (x y : Mat K n) : D.sym x y = D.sym y x := by rw [sym, sym, add_comm]

theorem add (x y z : Mat K n) : D.sym (x + y) z = D.sym x z + D.sym y z := by
  simp only [sym, D.raw_add, D.raw_add', smul_add]
  abel

theorem add' (x y z : Mat K n) : D.sym x (y + z) = D.sym x y + D.sym x z := by
  rw [D.comm, D.add, D.comm y, D.comm z]

theorem smul (r : ℝ) (x y : Mat K n) : D.sym (r • x) y = r • D.sym x y := by
  rw [sym, sym, D.raw_smul, D.raw_smul', ← smul_add, smul_comm]

theorem smul' (r : ℝ) (x y : Mat K n) : D.sym x (r • y) = r • D.sym x y := by
  rw [D.comm, D.smul, D.comm]

theorem square (x : Mat K n) : D.sym x x = D.raw x x := by
  rw [sym, ← two_smul ℝ, smul_smul]
  norm_num

theorem ite_left (p : Prop) [Decidable p] (x : K) :
    D.mul (if p then D.e else 0) x = if p then x else 0 := by
  split <;> simp [D.left]

theorem ite_right (p : Prop) [Decidable p] (x : K) :
    D.mul x (if p then D.e else 0) = if p then x else 0 := by
  split <;> simp [D.right]

theorem unit (x : Mat K n) : D.sym (D.diag n) x = x := by
  have h : D.raw (D.diag n) x = x := by
    ext i j
    simp [raw, rawMatMul, diag, Matrix.diagonal, D.ite_left]
  have k : D.raw x (D.diag n) = x := by
    ext i j
    simp [raw, rawMatMul, diag, Matrix.diagonal, D.ite_right]
  rw [sym, h, k, ← two_smul ℝ, smul_smul]
  norm_num

def tr : Mat K n →ₗ[ℝ] ℝ where
  toFun x := ∑ i, D.re (x i i)
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.mul_sum]

theorem tr_comm (x y : Mat K n) : D.tr (D.raw x y) = D.tr (D.raw y x) := by
  simp only [tr, LinearMap.coe_mk, AddHom.coe_mk, raw, rawMatMul, map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => D.symm _ _

theorem tr_sym (x y : Mat K n) : D.tr (D.sym x y) = D.tr (D.raw x y) := by
  rw [sym, map_smul, map_add, D.tr_comm y, smul_eq_mul]
  ring

theorem tr_raw_assoc (x y z : Mat K n) :
    D.tr (D.raw (D.raw x y) z) = D.tr (D.raw x (D.raw y z)) := by
  simp only [tr, LinearMap.coe_mk, AddHom.coe_mk, raw, rawMatMul, map_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => D.assoc _ _ _

theorem tr_assoc (x y z : Mat K n) :
    D.tr (D.sym (D.sym x y) z) = D.tr (D.sym y (D.sym x z)) := by
  rw [D.tr_sym, D.tr_sym, sym, sym, D.raw_smul, D.raw_smul', D.raw_add, D.raw_add',
    map_smul, map_smul, map_add, map_add, D.tr_raw_assoc y,
    D.tr_comm (D.raw x y), ← D.tr_raw_assoc z, D.tr_comm (D.raw z x), add_comm]

theorem tr_pos (x : D.herm n) : 0 ≤ D.tr (D.sym x.val x.val) ∧
    (D.tr (D.sym x.val x.val) = 0 → x = 0) := by
  rw [D.tr_sym]
  have h (i j : Fin n) : 0 ≤ D.re (D.mul (x.val i j) (x.val j i)) := by
    rw [← x.property j i]
    exact D.pos _
  simp only [tr, LinearMap.coe_mk, AddHom.coe_mk, raw, rawMatMul, map_sum]
  have hi (i) (_ : i ∈ Finset.univ) := Finset.sum_nonneg
    (s := Finset.univ) (fun j _ => h i j)
  refine ⟨Finset.sum_nonneg hi, fun he => Subtype.ext (Matrix.ext fun i j => ?_)⟩
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hi).mp he i (Finset.mem_univ i)
  have hz' := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => h i k)).mp hz j (Finset.mem_univ j)
  rw [← x.property j i] at hz'
  exact D.definite _ hz'

def Jordan (n : ℕ) : Prop := ∀ x y : D.herm n,
  D.sym x.val (D.sym (D.sym x.val x.val) y.val) =
    D.sym (D.sym x.val x.val) (D.sym x.val y.val)

end Scalars
end SequentialRules.Selectors
