module

public import SequentialRules.Selectors.Hermitian

@[expose] public section


/-! Polarization of the cubic characteristic equation in rank three. -/
noncomputable section
namespace SequentialRules.Selectors.Scalars
variable {K : Type} [AddCommGroup K] [Module ℝ K] (D : Scalars K)

local notation "M" => Mat K 3
local infixl:70 " ⋄ " => D.sym
local notation "T" => D.tr
local notation "I₃" => D.diag 3

def q (x : M) : ℝ := (T (x ⋄ x) - T x ^ 2) / 2

def Cubic : Prop := ∀ x : M, x ∈ D.herm 3 → ∃ r : ℝ,
  (x ⋄ x) ⋄ x = T x • (x ⋄ x) + D.q x • x + r • I₃

theorem trace_pair (x y z : M) : T (x ⋄ (y ⋄ z)) = T ((x ⋄ y) ⋄ z) := by
  rw [D.comm x (y ⋄ z), D.tr_assoc y, D.comm y x, D.comm z]

private theorem expand (x y : M) (r : ℝ) :
    let f := fun z : M => (z ⋄ z) ⋄ z - (T z • (z ⋄ z) + D.q z • z)
    f (x + r • y) = f x +
      r • ((x ⋄ x) ⋄ y + (2 : ℝ) • (x ⋄ (x ⋄ y)) -
        (T y • (x ⋄ x) + (2 * T x) • (x ⋄ y) + D.q x • y +
          (T (x ⋄ y) - T x * T y) • x)) +
      (r^2) • ((y ⋄ y) ⋄ x + (2 : ℝ) • (y ⋄ (x ⋄ y)) -
        (T x • (y ⋄ y) + (2 * T y) • (x ⋄ y) + D.q y • x +
          (T (x ⋄ y) - T x * T y) • y)) + (r^3) • f y := by
  dsimp only
  simp only [q, D.add, D.add', D.smul, D.smul', D.comm y x, D.comm (x ⋄ y) x,
    D.comm (x ⋄ y) y, map_add, map_smul, smul_eq_mul]
  module

private theorem polar (h : D.Cubic) (x y : M) (hx : x ∈ D.herm 3) (hy : y ∈ D.herm 3) :
    (x ⋄ x) ⋄ y = (-2 : ℝ) • (x ⋄ (x ⋄ y)) + T y • (x ⋄ x) +
      (2 * T x) • (x ⋄ y) + D.q x • y + (T (x ⋄ y) - T x * T y) • x +
      (T ((x ⋄ x) ⋄ y) - T x * T (x ⋄ y) - D.q x * T y) • I₃ := by
  let f := fun z : M => (z ⋄ z) ⋄ z - (T z • (z ⋄ z) + D.q z • z)
  have hf (z : M) (hz : z ∈ D.herm 3) : ∃ r : ℝ, f z = r • I₃ := by
    obtain ⟨r, hr⟩ := h z hz
    exact ⟨r, by dsimp only [f]; rw [hr, add_sub_cancel_left]⟩
  obtain ⟨a, ha⟩ := hf (x + (1 : ℝ) • y)
    ((D.herm 3).add_mem hx ((D.herm 3).smul_mem _ hy))
  obtain ⟨b, hb⟩ := hf (x + (-1 : ℝ) • y)
    ((D.herm 3).add_mem hx ((D.herm 3).smul_mem _ hy))
  obtain ⟨c, hc⟩ := hf y hy
  let r := (a - b) / 2 - c
  have he : (x ⋄ x) ⋄ y = (-2 : ℝ) • (x ⋄ (x ⋄ y)) + T y • (x ⋄ x) +
      (2 * T x) • (x ⋄ y) + D.q x • y + (T (x ⋄ y) - T x * T y) • x + r • I₃ := by
    have heq : (x ⋄ x) ⋄ y = (-2 : ℝ) • (x ⋄ (x ⋄ y)) + T y • (x ⋄ x) +
        (2 * T x) • (x ⋄ y) + D.q x • y + (T (x ⋄ y) - T x * T y) • x +
        ((1/2 : ℝ) • (f (x + (1 : ℝ) • y) - f (x + (-1 : ℝ) • y)) - f y) := by
      unfold f
      simp only [D.expand x y 1, D.expand x y (-1)]
      module
    rw [ha, hb, hc] at heq
    simpa only [r, ← sub_smul, smul_smul, div_eq_inv_mul, mul_one] using heq
  have ht : T I₃ = 3 := by simp [tr, diag, D.re_e, Fin.sum_univ_three]; norm_num
  have hr : r = T ((x ⋄ x) ⋄ y) - T x * T (x ⋄ y) - D.q x * T y := by
    have ht' := congrArg T he
    simp only [map_add, map_smul, smul_eq_mul, ht, D.trace_pair x x, q] at ht' ⊢
    linarith
  exact hr ▸ he

theorem jordan_of_cubic (h : D.Cubic) : D.Jordan 3 := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨r, hr⟩ := h x hx
  change x ⋄ ((x ⋄ x) ⋄ y) = (x ⋄ x) ⋄ (x ⋄ y)
  rw [D.polar h x y hx hy, D.polar h x (x ⋄ y) hx (D.sym_mem hx hy)]
  have ht : T ((x ⋄ x) ⋄ (x ⋄ y)) = T x * T ((x ⋄ x) ⋄ y) +
      D.q x * T (x ⋄ y) + r * T y := by
    rw [D.trace_pair (x ⋄ x) x y, hr]
    simp only [D.add, D.smul, D.unit, map_add, map_smul, smul_eq_mul]
  rw [ht, D.trace_pair x x y]
  simp only [D.add', D.smul', D.comm x (x ⋄ x), hr, D.comm x I₃, D.unit]
  module

end SequentialRules.Selectors.Scalars
