module

public import SequentialRules.AssemblyTypes
public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public section


noncomputable section
open EuclideanJordan
namespace SequentialRules.Selectors

variable {d : ℕ}

private theorem spin_simple {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    [EuclideanJordanAlgebra J] (hd : 2 ≤ d) (M : SpinModel J d) : Simple J := by
  have hu : (1 : J) ≠ 0 := by
    intro h
    have hh := M.unit
    rw [h, map_zero] at hh
    exact zero_ne_one (congrArg Prod.fst hh : (0 : ℝ) = 1)
  refine ⟨⟨1, 0, hu⟩, fun S hS => ?_⟩
  by_cases h : S = ⊥
  · exact Or.inl h
  right
  obtain ⟨x, hx, hne⟩ := (Submodule.ne_bot_iff _).mp h
  have pure : ∃ y ∈ S, (M.equiv y).1 = 0 ∧ (M.equiv y).2 ≠ 0 := by
    by_cases hz : (M.equiv x).1 = 0
    · exact ⟨x, hx, hz, fun h₂ => hne (M.equiv.injective (by rw [map_zero]; exact Prod.ext hz h₂))⟩
    let f := (innerSL ℝ (M.equiv x).2).toLinearMap
    have hk : LinearMap.ker f ≠ ⊥ := by
      intro he
      have hl := LinearMap.finrank_le_finrank_of_injective
        (LinearMap.ker_eq_bot.mp he)
      simp [Vec] at hl
      omega
    obtain ⟨v, hv, hv'⟩ := (Submodule.ne_bot_iff _).mp hk
    change inner ℝ (M.equiv x).2 v = 0 at hv
    obtain ⟨z, hz'⟩ := M.equiv.surjective (0, v)
    refine ⟨z * x, hS z _ hx, ?_, ?_⟩ <;>
      simp [M.mul, hz', spinMul, real_inner_comm (M.equiv x).2 v, hv, hz, hv']
  obtain ⟨y, hy, hy₀, hy₂⟩ := pure
  let r := inner ℝ (M.equiv y).2 (M.equiv y).2
  have hr : r ≠ 0 := inner_self_ne_zero.mpr hy₂
  have he : y * y = r • (1 : J) := by
    apply M.equiv.injective
    simp [M.mul, M.unit, spinMul, spinUnit, hy₀, r]
  have hmem := hS y y hy
  rw [he] at hmem
  have h1 : (1 : J) ∈ S := by simpa only [inv_smul_smul₀ hr] using S.smul_mem r⁻¹ hmem
  exact eq_top_iff.mpr fun z _ => by
    simpa only [mul_comm z, EuclideanJordanAlgebra.one_mul] using hS z 1 h1

private theorem spin_jordan (x y : Spin d) :
    spinMul x (spinMul (spinMul x x) y) = spinMul (spinMul x x) (spinMul x y) := by
  apply Prod.ext <;> simp only [spinMul, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  · ring
  · module

theorem spin_model (hd : 2 ≤ d) : ∃ A : Object, Simple A.V ∧ Nonempty (SpinModel A.V d) := by
  let e := WithLp.linearEquiv 2 ℝ (Spin d)
  let : EuclideanJordanAlgebra (WithLp 2 (Spin d)) :=
    { mul := fun x y => e.symm (spinMul (e x) (e y))
      one := e.symm (spinUnit d)
      mul_comm := by
        intro x y
        change e.symm (spinMul (e x) (e y)) = e.symm (spinMul (e y) (e x))
        simp only [spinMul, real_inner_comm (e x).2 (e y).2, mul_comm (e y).1, add_comm]
      add_mul := by
        intro x y z
        change e.symm (spinMul (e (x + y)) (e z)) =
          e.symm (spinMul (e x) (e z)) + e.symm (spinMul (e y) (e z))
        rw [← map_add]
        congr 1
        simp [spinMul, add_mul, inner_add_left, add_smul, smul_add]
        constructor <;> abel
      smul_mul := by
        intro r x y
        change e.symm (spinMul (e (r • x)) (e y)) = r • e.symm (spinMul (e x) (e y))
        rw [← map_smul]
        congr 1
        simp [spinMul, real_inner_smul_left, smul_add, smul_smul, mul_add, mul_comm, mul_left_comm]
      one_mul := by
        intro x
        change e.symm (spinMul (spinUnit d) (e x)) = x
        simp [spinUnit, spinMul]
      jordan := by
        intro x y
        exact congrArg e.symm (spin_jordan (e x) (e y))
      inner_assoc := by
        intro x y z
        change inner ℝ (spinMul (e x) (e y)).1 (e z).1 +
          inner ℝ (spinMul (e x) (e y)).2 (e z).2 =
          inner ℝ (e y).1 (spinMul (e x) (e z)).1 + inner ℝ (e y).2 (spinMul (e x) (e z)).2
        simp only [spinMul, inner_add_left, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_comm (e y).2 (e x).2, Real.inner_apply]
        ring }
  let M : SpinModel (WithLp 2 (Spin d)) d := ⟨e, rfl, fun _ _ => rfl⟩
  exact ⟨{ V := WithLp 2 (Spin d) }, spin_simple hd M, ⟨M⟩⟩

end SequentialRules.Selectors
