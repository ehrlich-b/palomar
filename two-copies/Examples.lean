module

/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/

public import Solution
public import EuclideanJordan.Class
public import TwoCopies.Definitions
public import TwoCopies.Split.Classification.Jordan
public import TwoCopies.Split.Foundation.SquareRoots
public import TwoCopies.Lib.Established
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Worked examples for `LocalTomography.complex_of_self_composite`

1. **Classical bit (`Fin 2 → ℝ`):** satisfies every hypothesis of
   `LocalTomography.complex_of_self_composite` with pointwise multiplication and
   `T = (Fin 2 × Fin 2 → ℝ)`.
2. **Complex qubit (`Qubit` = 2×2 complex Hermitian matrices):** satisfies every
   hypothesis with the standard Lüders product `√a · b · √a` and the Kronecker-product
   self-composite into 4×4 complex Hermitian matrices.
3. **Real symmetric 2×2 matrices (`RealSym2`):** carries a valid `SystemSpace` and
   `SequentialProduct` (Lüders), yet admits **no** self-composite for *any* sequential
   product `P` on `RealSym2` (the tensor square has dimension `3² = 9`, whereas four
   joint outcomes require `4 + 6·1 = 10`, and `complex_of_self_composite` would force a
   3-ray simplicial cone contradicting the 4 extreme rays of `H₂(ℝ)₊`).
-/

@[expose] public section

noncomputable section
open scoped TensorProduct Matrix
open EuclideanJordan LocalTomography

namespace LocalTomography.Examples

/-! ### 1. Classical bit (`Fin 2 → ℝ`) -/

section ClassicalBit

local instance classicalSystemSpace (I : Type) [Fintype I] : SystemSpace (I → ℝ) where
  unit := 1
  add_le_add_left _ _ h c i := add_le_add_right (h i) (c i)
  smul_nonneg_mono r hr _ _ h i := mul_le_mul_of_nonneg_left (h i) hr
  unit_nonneg _ := zero_le_one
  bounded x := by
    refine ⟨‖x‖, norm_nonneg _, fun i => ?_⟩
    have hx := (le_abs_self (x i)).trans (show |x i| ≤ ‖x‖ by
      rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x i)
    change x i ≤ ‖x‖ * 1
    rwa [mul_one]
  arch x h := by
    intro i
    change 0 ≤ x i
    by_contra! hi
    have a := h (-(x i) / 2) (by linarith) i
    change -(-(x i) / 2 * 1) ≤ x i at a
    linarith
  balls x r hr := by
    change ‖x‖ ≤ r ↔ (∀ i, -(r * 1) ≤ x i) ∧ (∀ i, x i ≤ r * 1)
    simp only [pi_norm_le_iff_of_nonneg hr, Real.norm_eq_abs, abs_le, mul_one, forall_and]

def classicalProduct (I : Type) [Fintype I] : SequentialProduct (I → ℝ) where
  sp := (· * ·)
  closed := by
    intro a b ha hb
    refine ⟨fun i => mul_nonneg (ha.1 i) (hb.1 i), fun i => ?_⟩
    exact mul_le_one₀ (ha.2 i) (hb.1 i) (hb.2 i)
  S1 := by intros; exact mul_add _ _ _
  S2 := by intro b _; exact (continuous_id.mul continuous_const).continuousOn
  S3 := by intros; exact one_mul _
  S4 := by intro a b _ _ h; exact (mul_comm b a).trans h
  S5 := by intros; exact (mul_assoc _ _ _).symm
  S6_compl := by intros; exact mul_comm _ _
  S6_sum := by intros; exact mul_comm _ _
  S7 := by intros; exact mul_comm _ _

def uncurryLin (I : Type) : (I → I → ℝ) ≃ₗ[ℝ] (I × I → ℝ) where
  toFun x p := x p.2 p.1
  invFun x j i := x (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def classicalChart (I : Type) [Fintype I] [DecidableEq I] :
    ((I → ℝ) ⊗[ℝ] (I → ℝ)) ≃ₗ[ℝ] (I × I → ℝ) :=
  (TensorProduct.piScalarRight ℝ ℝ (I → ℝ) I).trans (uncurryLin I)

lemma classicalChart_tmul {I : Type} [Fintype I] [DecidableEq I]
    (x y : I → ℝ) (p : I × I) :
    classicalChart I (x ⊗ₜ[ℝ] y) p = y p.2 * x p.1 := by
  simp only [classicalChart, LinearEquiv.trans_apply, TensorProduct.piScalarRight_apply,
    TensorProduct.piScalarRightHom_tmul]
  rfl

/-- A classical bit (`Fin 2 → ℝ`) satisfies all hypotheses of
`LocalTomography.complex_of_self_composite`. -/
theorem classical_bit_admits_self_composite :
    ∃ (T : Type) (_ : SystemSpace T) (P : SequentialProduct (Fin 2 → ℝ))
      (Q : SequentialProduct T) (e : ((Fin 2 → ℝ) ⊗[ℝ] (Fin 2 → ℝ)) ≃ₗ[ℝ] T),
      (∀ a b, Effect a → Effect b → Effect (e (a ⊗ₜ[ℝ] b))) ∧
      (∀ a b c d, Effect a → Effect b → Effect c → Effect d →
        Q.sp (e (a ⊗ₜ[ℝ] b)) (e (c ⊗ₜ[ℝ] d)) = e (P.sp a c ⊗ₜ[ℝ] P.sp b d)) := by
  refine ⟨Fin 2 × Fin 2 → ℝ, inferInstance, classicalProduct (Fin 2),
    classicalProduct (Fin 2 × Fin 2), classicalChart (Fin 2), ?_, ?_⟩
  · intro a b ha hb
    refine ⟨fun p => ?_, fun p => ?_⟩
    · rw [classicalChart_tmul]; exact mul_nonneg (hb.1 p.2) (ha.1 p.1)
    · rw [classicalChart_tmul]; exact mul_le_one₀ (hb.2 p.2) (ha.1 p.1) (ha.2 p.1)
  · intro a b c d _ _ _ _
    funext p
    change classicalChart (Fin 2) (a ⊗ₜ[ℝ] b) p * classicalChart (Fin 2) (c ⊗ₜ[ℝ] d) p =
      classicalChart (Fin 2) ((a * c) ⊗ₜ[ℝ] (b * d)) p
    rw [classicalChart_tmul, classicalChart_tmul, classicalChart_tmul, Pi.mul_apply, Pi.mul_apply]
    ring

end ClassicalBit

/-! ### 2. Order-unit space wrapper for any finite-dimensional Euclidean Jordan algebra -/

section EJAWrapper

/-- Wrapper equipping a finite-dimensional Euclidean Jordan algebra with its order-unit
norm (`TwoCopies.ouNorm`) and Jordan-square order (`TwoCopies.Below`). -/
structure OU (J : Type) where
  val : J

@[ext] lemma OU.ext {J : Type} {x y : OU J} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance {J : Type} [AddCommGroup J] : AddCommGroup (OU J) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc a b c := OU.ext (add_assoc a.val b.val c.val)
  zero_add a := OU.ext (zero_add a.val)
  add_zero a := OU.ext (add_zero a.val)
  neg_add_cancel a := OU.ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := OU.ext (sub_eq_add_neg a.val b.val)
  add_comm a b := OU.ext (add_comm a.val b.val)
  nsmul_zero x := OU.ext (zero_nsmul x.val)
  nsmul_succ n x := OU.ext (succ_nsmul x.val n)
  zsmul_zero' x := OU.ext (zero_zsmul x.val)
  zsmul_succ' n x := OU.ext (by
    change ((n.succ : ℕ) : ℤ) • x.val = (n : ℤ) • x.val + x.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := OU.ext (by
    change Int.negSucc n • x.val = -(((n.succ : ℕ) : ℤ) • x.val)
    rw [negSucc_zsmul, natCast_zsmul])

instance {J : Type} [AddCommGroup J] [Module ℝ J] : Module ℝ (OU J) where
  smul r x := ⟨r • x.val⟩
  one_smul x := OU.ext (one_smul ℝ x.val)
  mul_smul r s x := OU.ext (mul_smul r s x.val)
  smul_zero r := OU.ext (smul_zero r)
  smul_add r x y := OU.ext (smul_add r x.val y.val)
  add_smul r s x := OU.ext (add_smul r s x.val)
  zero_smul x := OU.ext (zero_smul ℝ x.val)

def OU.equiv (J : Type) [AddCommGroup J] [Module ℝ J] : OU J ≃ₗ[ℝ] J where
  toFun := OU.val
  invFun := OU.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma OU.zero_val {J : Type} [AddCommGroup J] : (0 : OU J).val = 0 := rfl
@[simp] lemma OU.add_val {J : Type} [AddCommGroup J] (x y : OU J) : (x + y).val = x.val + y.val := rfl
@[simp] lemma OU.sub_val {J : Type} [AddCommGroup J] (x y : OU J) : (x - y).val = x.val - y.val := rfl
@[simp] lemma OU.smul_val {J : Type} [AddCommGroup J] [Module ℝ J] (r : ℝ) (x : OU J) :
    (r • x).val = r • x.val := rfl

section EJAInstances
variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

lemma positive_zero' : TwoCopies.Positive (0 : J) :=
  ⟨0, by have h := EuclideanJordanAlgebra.smul_mul (0 : ℝ) (0 : J) 0; rwa [zero_smul, zero_smul] at h⟩

lemma positive_add' {a b : J} (ha : TwoCopies.Positive a) (hb : TwoCopies.Positive b) :
    TwoCopies.Positive (a + b) := by
  rw [TwoCopies.square_cone_selfdual] at ha hb ⊢
  intro c hc
  rw [inner_add_left]
  exact add_nonneg (ha c hc) (hb c hc)

lemma positive_smul' {r : ℝ} (hr : 0 ≤ r) {a : J} (ha : TwoCopies.Positive a) :
    TwoCopies.Positive (r • a) := by
  obtain ⟨x, rfl⟩ := ha
  refine ⟨Real.sqrt r • x, ?_⟩
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, Real.mul_self_sqrt hr]

lemma positive_antisymm' {a : J} (ha : TwoCopies.Positive a) (hna : TwoCopies.Positive (-a)) :
    a = 0 := by
  have h1 : 0 ≤ inner ℝ a a := (TwoCopies.square_cone_selfdual a).mp ha a ha
  have h2 : 0 ≤ inner ℝ (-a) a := (TwoCopies.square_cone_selfdual (-a)).mp hna a ha
  rw [inner_neg_left] at h2
  exact inner_self_eq_zero.mp (le_antisymm (by linarith) h1)

lemma positive_arch' {a : J}
    (h : ∀ ε : ℝ, 0 < ε → TwoCopies.Positive (a + ε • (1 : J))) :
    TwoCopies.Positive a := by
  rw [TwoCopies.square_cone_selfdual]
  intro b hb
  by_contra hneg
  push Not at hneg
  have h1b : 0 ≤ inner ℝ (1 : J) b := by
    have h1pos : TwoCopies.Positive (1 : J) := ⟨1, EuclideanJordanAlgebra.one_mul 1⟩
    exact (TwoCopies.square_cone_selfdual 1).mp h1pos b hb
  have hε : ∀ ε : ℝ, 0 < ε → 0 ≤ inner ℝ a b + ε * inner ℝ (1 : J) b := by
    intro ε hε
    have := (TwoCopies.square_cone_selfdual _).mp (h ε hε) b hb
    rwa [inner_add_left, real_inner_smul_left] at this
  by_cases h0 : inner ℝ (1 : J) b = 0
  · have := hε 1 zero_lt_one; linarith
  · have hpos : 0 < inner ℝ (1 : J) b := lt_of_le_of_ne h1b (Ne.symm h0)
    have hεpos : 0 < -(inner ℝ a b) / (2 * inner ℝ (1 : J) b) :=
      div_pos (neg_pos.mpr hneg) (mul_pos two_pos hpos)
    have := hε (-(inner ℝ a b) / (2 * inner ℝ (1 : J) b)) hεpos
    have hmul : -(inner ℝ a b) / (2 * inner ℝ (1 : J) b) * inner ℝ (1 : J) b =
        -(inner ℝ a b) / 2 := by field_simp
    linarith

lemma below_bound_exists' (x : J) :
    ∃ r : ℝ, 0 ≤ r ∧ TwoCopies.Below (-r • (1 : J)) x ∧ TwoCopies.Below x (r • (1 : J)) := by
  letI := orderUnitSpaceOfBilinear (jmulₗ J) jmulₗ_comm jmulₗ_jordan
    jmulₗ_formallyReal (1 : J) jmulₗ_one_mul
  obtain ⟨r, hr, hrx⟩ := OrderUnitSpace.archimedean x
  obtain ⟨s, hs, hsx⟩ := OrderUnitSpace.archimedean (-x)
  let t := max r s
  have ht : 0 ≤ t := le_trans hr (le_max_left _ _)
  have hup : x ≤ t • (1 : J) := le_trans hrx
    (OrderUnitSpace.smul_le_smul_of_le_of_nonneg (le_max_left _ _) OrderUnitSpace.ousUnit_nonneg)
  have hlo : -x ≤ t • (1 : J) := le_trans hsx
    (OrderUnitSpace.smul_le_smul_of_le_of_nonneg (le_max_right _ _) OrderUnitSpace.ousUnit_nonneg)
  have h1 : TwoCopies.Positive (t • (1 : J) - x) :=
    (TwoCopies.positive_iff_isSoS _).mpr hup
  have h2 : TwoCopies.Positive (x - (-t • (1 : J))) := by
    have h2' : IsSoS (jmulₗ J) (t • (1 : J) - -x) := hlo
    have heq : x - (-t • (1 : J)) = t • (1 : J) - -x := by
      simp only [neg_smul, sub_neg_eq_add]; abel
    rw [heq]
    exact (TwoCopies.positive_iff_isSoS _).mpr h2'
  exact ⟨t, ht, h2, h1⟩

lemma ouNorm_le_iff' (x : J) (r : ℝ) (hr : 0 ≤ r) :
    TwoCopies.ouNorm x ≤ r ↔ TwoCopies.Below (-r • (1 : J)) x ∧ TwoCopies.Below x (r • (1 : J)) := by
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ TwoCopies.Below (-t • (1 : J)) x ∧ TwoCopies.Below x (t • (1 : J))}
  have hbdd : BddBelow S := ⟨0, fun _ ht => ht.1⟩
  have hne : S.Nonempty := by
    obtain ⟨t, ht, h1, h2⟩ := below_bound_exists' x
    exact ⟨t, ht, h1, h2⟩
  constructor
  · intro hle
    have hhi : TwoCopies.Positive (r • (1 : J) - x) := by
      apply positive_arch'
      intro ε hε
      obtain ⟨t, ht, htlt⟩ := exists_lt_of_csInf_lt hne (lt_of_le_of_lt hle (lt_add_of_pos_right r hε))
      have hdiff : (r • (1 : J) - x) + ε • (1 : J) = (t • (1 : J) - x) + (r + ε - t) • (1 : J) := by
        rw [sub_smul, add_smul]; abel
      rw [hdiff]
      exact positive_add' ht.2.2 (positive_smul' (by linarith) ⟨1, EuclideanJordanAlgebra.one_mul 1⟩)
    have hlo : TwoCopies.Positive (x - (-r • (1 : J))) := by
      apply positive_arch'
      intro ε hε
      obtain ⟨t, ht, htlt⟩ := exists_lt_of_csInf_lt hne (lt_of_le_of_lt hle (lt_add_of_pos_right r hε))
      have hdiff : (x - (-r • (1 : J))) + ε • (1 : J) =
          (x - (-t • (1 : J))) + (r + ε - t) • (1 : J) := by
        simp only [neg_smul, sub_neg_eq_add, sub_smul, add_smul]; abel
      rw [hdiff]
      exact positive_add' ht.2.1 (positive_smul' (by linarith) ⟨1, EuclideanJordanAlgebra.one_mul 1⟩)
    exact ⟨hlo, hhi⟩
  · intro h
    exact csInf_le hbdd ⟨hr, h.1, h.2⟩

omit [FiniteDimensional ℝ J] in
lemma ouNorm_nonneg' (x : J) : 0 ≤ TwoCopies.ouNorm x :=
  Real.sInf_nonneg fun _ ht => ht.1

lemma ouNorm_bounds' (x : J) :
    TwoCopies.Below (-TwoCopies.ouNorm x • (1 : J)) x ∧
      TwoCopies.Below x (TwoCopies.ouNorm x • (1 : J)) :=
  (ouNorm_le_iff' x (TwoCopies.ouNorm x) (ouNorm_nonneg' x)).mp le_rfl

lemma ouNorm_neg' (x : J) : TwoCopies.ouNorm (-x) = TwoCopies.ouNorm x := by
  have h (y : J) : TwoCopies.ouNorm (-y) ≤ TwoCopies.ouNorm y := by
    rw [ouNorm_le_iff' _ _ (ouNorm_nonneg' y)]
    obtain ⟨h1, h2⟩ := ouNorm_bounds' y
    refine ⟨?_, ?_⟩
    · show TwoCopies.Positive (-y - (-TwoCopies.ouNorm y • (1 : J)))
      have : -y - (-TwoCopies.ouNorm y • (1 : J)) = TwoCopies.ouNorm y • (1 : J) - y := by
        simp only [neg_smul, sub_neg_eq_add]; abel
      rwa [this]
    · show TwoCopies.Positive (TwoCopies.ouNorm y • (1 : J) - -y)
      have : TwoCopies.ouNorm y • (1 : J) - -y = y - (-TwoCopies.ouNorm y • (1 : J)) := by
        simp only [neg_smul, sub_neg_eq_add]; abel
      rwa [this]
  exact le_antisymm (h x) (by simpa using h (-x))

lemma ouNorm_zero' : TwoCopies.ouNorm (0 : J) = 0 :=
  le_antisymm ((ouNorm_le_iff' 0 0 le_rfl).mpr
    ⟨by show TwoCopies.Positive ((0 : J) - (-0 • (1 : J))); simpa using positive_zero',
     by show TwoCopies.Positive ((0 : ℝ) • (1 : J) - 0); simpa using positive_zero'⟩)
    (ouNorm_nonneg' 0)

lemma ouNorm_smul_nonneg' {c : ℝ} (hc : 0 ≤ c) (x : J) :
    TwoCopies.ouNorm (c • x) = c * TwoCopies.ouNorm x := by
  by_cases hc0 : c = 0
  · subst hc0; simp [ouNorm_zero']
  · apply le_antisymm
    · rw [ouNorm_le_iff' _ _ (mul_nonneg hc (ouNorm_nonneg' x))]
      obtain ⟨h1, h2⟩ := ouNorm_bounds' x
      refine ⟨?_, ?_⟩
      · have : c • x - (-(c * TwoCopies.ouNorm x) • (1 : J)) =
            c • (x - (-TwoCopies.ouNorm x • (1 : J))) := by
          simp only [neg_smul, sub_neg_eq_add, smul_add, smul_smul]
        show TwoCopies.Positive _
        rw [this]; exact positive_smul' hc h1
      · have : (c * TwoCopies.ouNorm x) • (1 : J) - c • x =
            c • (TwoCopies.ouNorm x • (1 : J) - x) := by
          simp only [smul_sub, smul_smul]
        show TwoCopies.Positive _
        rw [this]; exact positive_smul' hc h2
    · have hle : TwoCopies.ouNorm x ≤ c⁻¹ * TwoCopies.ouNorm (c • x) := by
        rw [ouNorm_le_iff' _ _ (mul_nonneg (inv_nonneg.mpr hc) (ouNorm_nonneg' _))]
        obtain ⟨h1, h2⟩ := ouNorm_bounds' (c • x)
        refine ⟨?_, ?_⟩
        · have : x - (-(c⁻¹ * TwoCopies.ouNorm (c • x)) • (1 : J)) =
              c⁻¹ • (c • x - (-TwoCopies.ouNorm (c • x) • (1 : J))) := by
            simp only [neg_smul, sub_neg_eq_add, smul_add, smul_smul, inv_mul_cancel₀ hc0, one_smul]
          show TwoCopies.Positive _
          rw [this]; exact positive_smul' (inv_nonneg.mpr hc) h1
        · have : (c⁻¹ * TwoCopies.ouNorm (c • x)) • (1 : J) - x =
              c⁻¹ • (TwoCopies.ouNorm (c • x) • (1 : J) - c • x) := by
            simp only [smul_sub, smul_smul, inv_mul_cancel₀ hc0, one_smul]
          show TwoCopies.Positive _
          rw [this]; exact positive_smul' (inv_nonneg.mpr hc) h2
      have := mul_le_mul_of_nonneg_left hle hc
      rwa [← mul_assoc, mul_inv_cancel₀ hc0, one_mul] at this

instance ouNormInst : Norm (OU J) := ⟨fun x => TwoCopies.ouNorm x.val⟩

theorem ouNormCore : NormedSpace.Core ℝ (OU J) where
  norm_nonneg x := ouNorm_nonneg' x.val
  norm_eq_zero_iff x := by
    change TwoCopies.ouNorm x.val = 0 ↔ x = 0
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := ouNorm_bounds' x.val
      rw [h] at h1 h2
      have hp : TwoCopies.Positive x.val := by simpa [TwoCopies.Below] using h1
      have hnp : TwoCopies.Positive (-x.val) := by simpa [TwoCopies.Below] using h2
      exact OU.ext (positive_antisymm' hp hnp)
    · rintro rfl; exact ouNorm_zero'
  norm_smul c x := by
    change TwoCopies.ouNorm (c • x.val) = ‖c‖ * TwoCopies.ouNorm x.val
    rw [Real.norm_eq_abs]
    by_cases hc : 0 ≤ c
    · rw [abs_of_nonneg hc, ouNorm_smul_nonneg' hc]
    · push Not at hc
      rw [abs_of_neg hc, ← ouNorm_neg', ← neg_smul, ouNorm_smul_nonneg' (by linarith)]
  norm_triangle x y := by
    change TwoCopies.ouNorm (x.val + y.val) ≤ TwoCopies.ouNorm x.val + TwoCopies.ouNorm y.val
    rw [ouNorm_le_iff' _ _ (add_nonneg (ouNorm_nonneg' x.val) (ouNorm_nonneg' y.val))]
    obtain ⟨hx1, hx2⟩ := ouNorm_bounds' x.val
    obtain ⟨hy1, hy2⟩ := ouNorm_bounds' y.val
    refine ⟨?_, ?_⟩
    · have : (x.val + y.val) - (-(TwoCopies.ouNorm x.val + TwoCopies.ouNorm y.val) • (1 : J)) =
          (x.val - (-TwoCopies.ouNorm x.val • (1 : J))) +
            (y.val - (-TwoCopies.ouNorm y.val • (1 : J))) := by
        simp only [neg_smul, sub_neg_eq_add, add_smul]; abel
      show TwoCopies.Positive _
      rw [this]; exact positive_add' hx1 hy1
    · have : (TwoCopies.ouNorm x.val + TwoCopies.ouNorm y.val) • (1 : J) - (x.val + y.val) =
          (TwoCopies.ouNorm x.val • (1 : J) - x.val) +
            (TwoCopies.ouNorm y.val • (1 : J) - y.val) := by
        simp only [add_smul]; abel
      show TwoCopies.Positive _
      rw [this]; exact positive_add' hx2 hy2

instance ouNormedAddCommGroup : NormedAddCommGroup (OU J) :=
  NormedAddCommGroup.ofCore ouNormCore

instance ouNormedSpace : NormedSpace ℝ (OU J) :=
  NormedSpace.ofCore ouNormCore

instance ouPartialOrder : PartialOrder (OU J) where
  le x y := TwoCopies.Below x.val y.val
  le_refl x := by show TwoCopies.Positive (x.val - x.val); rw [sub_self]; exact positive_zero'
  le_trans x y z hxy hyz := by
    show TwoCopies.Positive (z.val - x.val)
    have : z.val - x.val = (z.val - y.val) + (y.val - x.val) := by abel
    rw [this]; exact positive_add' hyz hxy
  le_antisymm x y hxy hyx := by
    have h : y.val - x.val = 0 := by
      apply positive_antisymm' hxy
      rw [neg_sub]; exact hyx
    exact OU.ext (sub_eq_zero.mp h).symm

instance ouSystemSpace : SystemSpace (OU J) where
  unit := ⟨1⟩
  add_le_add_left a b hab c := by
    change TwoCopies.Positive ((c.val + b.val) - (c.val + a.val))
    have heq : (c.val + b.val) - (c.val + a.val) = b.val - a.val := by abel
    rw [heq]
    exact hab
  smul_nonneg_mono r hr a b hab := by
    change TwoCopies.Positive (r • b.val - r • a.val)
    rw [← smul_sub]
    exact positive_smul' hr hab
  unit_nonneg := by
    change TwoCopies.Positive ((1 : J) - 0)
    rw [sub_zero]; exact ⟨1, EuclideanJordanAlgebra.one_mul 1⟩
  bounded x := by
    obtain ⟨r, hr, _, h2⟩ := below_bound_exists' x.val
    exact ⟨r, hr, h2⟩
  arch x h := by
    change TwoCopies.Positive (x.val - 0)
    rw [sub_zero]
    apply positive_arch'
    intro ε hε
    have := h ε hε
    change TwoCopies.Positive (x.val - -(ε • (1 : J))) at this
    simpa [sub_neg_eq_add] using this
  balls x r hr := by
    change TwoCopies.ouNorm x.val ≤ r ↔
      TwoCopies.Below (-(r • (1 : J))) x.val ∧ TwoCopies.Below x.val (r • (1 : J))
    simpa [neg_smul] using ouNorm_le_iff' x.val r hr

instance ouFiniteDimensional : FiniteDimensional ℝ (OU J) :=
  FiniteDimensional.of_injective (OU.equiv J).toLinearMap (OU.equiv J).injective

lemma ou_effect_iff (x : OU J) : Effect x ↔ TwoCopies.IsEffect x.val := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have h1' : TwoCopies.Positive (x.val - 0) := h1
    rwa [sub_zero] at h1'
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    change TwoCopies.Positive (x.val - 0)
    rwa [sub_zero]

/-- The Lüders sequential product on `OU J`, inherited from `TwoCopies.ProofSupply.luders_sufficiency`. -/
def ouLuders (J : Type) [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J] :
    { P : SequentialProduct (OU J) //
      ∀ a b : OU J, Effect a → Effect b → P.sp a b = ⟨TwoCopies.luders a.val b.val⟩ } := by
  classical
  let P0 := (TwoCopies.ProofSupply.luders_sufficiency (J := J)).choose
  have hP0 : TwoCopies.Agrees P0.sp TwoCopies.luders :=
    (TwoCopies.ProofSupply.luders_sufficiency (J := J)).choose_spec
  refine ⟨⟨fun a b => ⟨P0.sp a.val b.val⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a b ha hb
    rw [ou_effect_iff] at ha hb ⊢
    exact P0.closed a.val b.val ha hb
  · intro a b c ha hb hc hbc
    rw [ou_effect_iff] at ha hb hc hbc
    exact OU.ext (P0.S1 a.val b.val c.val ha hb hc hbc)
  · intro b hb
    rw [ou_effect_iff] at hb
    rw [Metric.continuousOn_iff]
    intro a ha ε hε
    change Effect a at ha
    rw [ou_effect_iff] at ha
    obtain ⟨δ, hδ, hcont⟩ := P0.S2 b.val hb a.val ha ε hε
    refine ⟨δ, hδ, fun a' ha' hdist => ?_⟩
    change Effect a' at ha'
    rw [ou_effect_iff] at ha'
    rw [dist_eq_norm] at hdist ⊢
    exact hcont a'.val ha' hdist
  · intro a ha
    rw [ou_effect_iff] at ha
    exact OU.ext (P0.S3 a.val ha)
  · intro a b ha hb hab
    rw [ou_effect_iff] at ha hb
    exact OU.ext (P0.S4 a.val b.val ha hb (congrArg OU.val hab))
  · intro a b c ha hb hc hab
    rw [ou_effect_iff] at ha hb hc
    exact OU.ext (P0.S5 a.val b.val c.val ha hb hc (congrArg OU.val hab))
  · intro a b ha hb hab
    rw [ou_effect_iff] at ha hb
    exact OU.ext (P0.S6_compl a.val b.val ha hb (congrArg OU.val hab))
  · intro a b c ha hb hc hbc hab hac
    rw [ou_effect_iff] at ha hb hc hbc
    exact OU.ext (P0.S6_sum a.val b.val c.val ha hb hc hbc (congrArg OU.val hab) (congrArg OU.val hac))
  · intro a b c ha hb hc hab hac
    rw [ou_effect_iff] at ha hb hc
    exact OU.ext (P0.S7 a.val b.val c.val ha hb hc (congrArg OU.val hab) (congrArg OU.val hac))
  · intro a b ha hb
    rw [ou_effect_iff] at ha hb
    exact OU.ext (hP0 a.val b.val ha hb)

end EJAInstances
end EJAWrapper

/-! ### 3. Complex qubit (`H₂(ℂ)`) admits a self-composite into two qubits (`H₄(ℂ)`) -/

section ComplexQubit

/-- Hermitian `I × I` complex matrices as a real Euclidean Jordan algebra under the
symmetrized matrix product `(A B + B A) / 2` and Frobenius inner product `Re Tr(A B)`. -/
structure HMat (I : Type) where
  val : Matrix I I ℂ
  herm : val.IsHermitian

@[ext] lemma HMat.ext {I : Type} {x y : HMat I} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

section HMatAlgebra
variable {I : Type} [Fintype I] [DecidableEq I]

instance : AddCommGroup (HMat I) where
  add x y := ⟨x.val + y.val, x.herm.add y.herm⟩
  zero := ⟨0, Matrix.isHermitian_zero⟩
  neg x := ⟨-x.val, x.herm.neg⟩
  sub x y := ⟨x.val - y.val, x.herm.sub y.herm⟩
  nsmul n x := ⟨n • x.val, by
    change (n • x.val)ᴴ = n • x.val
    ext i j
    have h := congrFun (congrFun x.herm i) j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply] at h ⊢
    rw [star_nsmul, h]⟩
  zsmul n x := ⟨n • x.val, by
    change (n • x.val)ᴴ = n • x.val
    ext i j
    have h := congrFun (congrFun x.herm i) j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply] at h ⊢
    rw [star_zsmul, h]⟩
  add_assoc a b c := HMat.ext (add_assoc a.val b.val c.val)
  zero_add a := HMat.ext (zero_add a.val)
  add_zero a := HMat.ext (add_zero a.val)
  neg_add_cancel a := HMat.ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := HMat.ext (sub_eq_add_neg a.val b.val)
  add_comm a b := HMat.ext (add_comm a.val b.val)
  nsmul_zero x := HMat.ext (zero_nsmul x.val)
  nsmul_succ n x := HMat.ext (succ_nsmul x.val n)
  zsmul_zero' x := HMat.ext (zero_zsmul x.val)
  zsmul_succ' n x := HMat.ext (by
    change ((n.succ : ℕ) : ℤ) • x.val = (n : ℤ) • x.val + x.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := HMat.ext (by
    change Int.negSucc n • x.val = -(((n.succ : ℕ) : ℤ) • x.val)
    rw [negSucc_zsmul, natCast_zsmul])

instance : Module ℝ (HMat I) where
  smul r x := ⟨(r : ℂ) • x.val, by
    change ((r : ℂ) • x.val)ᴴ = (r : ℂ) • x.val
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, x.herm]⟩
  one_smul x := HMat.ext (by change (1 : ℂ) • x.val = x.val; simp)
  mul_smul r s x := HMat.ext (by
    change ((r * s : ℝ) : ℂ) • x.val = (r : ℂ) • ((s : ℂ) • x.val)
    rw [Complex.ofReal_mul, mul_smul])
  smul_zero r := HMat.ext (by change (r : ℂ) • (0 : Matrix I I ℂ) = 0; simp)
  smul_add r x y := HMat.ext (by
    change (r : ℂ) • (x.val + y.val) = (r : ℂ) • x.val + (r : ℂ) • y.val
    exact smul_add _ _ _)
  add_smul r s x := HMat.ext (by
    change ((r + s : ℝ) : ℂ) • x.val = (r : ℂ) • x.val + (s : ℂ) • x.val
    rw [Complex.ofReal_add, add_smul])
  zero_smul x := HMat.ext (by change ((0 : ℝ) : ℂ) • x.val = 0; simp)

def hmatToMat (I : Type) [Fintype I] [DecidableEq I] : HMat I →ₗ[ℝ] Matrix I I ℂ where
  toFun := HMat.val
  map_add' _ _ := rfl
  map_smul' r x := by
    change (r : ℂ) • x.val = r • x.val
    ext i j; simp [Complex.real_smul]

instance : FiniteDimensional ℝ (HMat I) :=
  FiniteDimensional.of_injective (hmatToMat I) (fun _ _ h => HMat.ext h)

def hmatInner (x y : HMat I) : ℝ :=
  ∑ i : I, ∑ j : I, (x.val i j * y.val j i).re

omit [DecidableEq I] in
lemma hmatInner_eq_frob (x y : HMat I) :
    hmatInner x y = ∑ i : I, ∑ j : I, ((x.val i j).re * (y.val i j).re + (x.val i j).im * (y.val i j).im) := by
  unfold hmatInner
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hy : y.val j i = star (y.val i j) := by
    have := congrFun (congrFun y.herm j) i
    simpa [Matrix.conjTranspose_apply] using this.symm
  rw [hy, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

omit [DecidableEq I] in
lemma hmatInner_self_nonneg (x : HMat I) : 0 ≤ hmatInner x x := by
  rw [hmatInner_eq_frob]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

omit [DecidableEq I] in
lemma hmatInner_self_eq_zero (x : HMat I) : hmatInner x x = 0 ↔ x = 0 := by
  rw [hmatInner_eq_frob]
  constructor
  · intro h
    apply HMat.ext
    ext i j
    have hi : ∑ j' : I, ((x.val i j').re * (x.val i j').re + (x.val i j').im * (x.val i j').im) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)).mp
        h i (Finset.mem_univ i)
    have hij : (x.val i j).re * (x.val i j).re + (x.val i j).im * (x.val i j).im = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
        add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)).mp hi j (Finset.mem_univ j)
    apply Complex.ext
    · change (x.val i j).re = 0; nlinarith
    · change (x.val i j).im = 0; nlinarith
  · rintro rfl
    change ∑ i : I, ∑ j : I,
      (((0 : Matrix I I ℂ) i j).re * ((0 : Matrix I I ℂ) i j).re +
        ((0 : Matrix I I ℂ) i j).im * ((0 : Matrix I I ℂ) i j).im) = 0
    simp

@[instance_reducible]
def hmatInnerCore (I : Type) [Fintype I] [DecidableEq I] : InnerProductSpace.Core ℝ (HMat I) where
  inner := hmatInner
  conj_inner_symm x y := by
    change hmatInner y x = hmatInner x y
    rw [hmatInner_eq_frob, hmatInner_eq_frob]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  re_inner_nonneg := hmatInner_self_nonneg
  definite x hx := (hmatInner_self_eq_zero x).mp hx
  add_left x y z := by
    change ∑ i, ∑ j, ((x.val + y.val) i j * z.val j i).re =
      (∑ i, ∑ j, (x.val i j * z.val j i).re) + (∑ i, ∑ j, (y.val i j * z.val j i).re)
    simp only [Matrix.add_apply, add_mul, Complex.add_re, Finset.sum_add_distrib]
  smul_left x y r := by
    change ∑ i, ∑ j, (((r : ℂ) • x.val) i j * y.val j i).re =
      r * ∑ i, ∑ j, (x.val i j * y.val j i).re
    have h1 : ∀ i j : I, (((r : ℂ) • x.val) i j * y.val j i).re = r * (x.val i j * y.val j i).re := by
      intro i j
      simp [Matrix.smul_apply, mul_assoc]
    simp_rw [h1, ← Finset.mul_sum]

instance : NormedAddCommGroup (HMat I) := (hmatInnerCore I).toNormedAddCommGroup
instance : InnerProductSpace ℝ (HMat I) := InnerProductSpace.ofCore (hmatInnerCore I).toCore

omit [DecidableEq I] in
lemma hmat_jordan_herm (x y : HMat I) :
    (((1 / 2 : ℝ) : ℂ) • (x.val * y.val + y.val * x.val)).IsHermitian := by
  change (((1 / 2 : ℝ) : ℂ) • (x.val * y.val + y.val * x.val))ᴴ = _
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    x.herm, y.herm, add_comm]

instance : Mul (HMat I) :=
  ⟨fun x y => ⟨((1 / 2 : ℝ) : ℂ) • (x.val * y.val + y.val * x.val), hmat_jordan_herm x y⟩⟩

instance : One (HMat I) := ⟨⟨1, Matrix.isHermitian_one⟩⟩

omit [DecidableEq I] in
lemma hmat_sq_val (x : HMat I) : (x * x).val = x.val * x.val := by
  change ((1 / 2 : ℝ) : ℂ) • (x.val * x.val + x.val * x.val) = x.val * x.val
  rw [← two_smul ℂ (x.val * x.val), smul_smul]; norm_num

instance : EuclideanJordanAlgebra (HMat I) where
  mul_comm x y := HMat.ext (by
    change ((1 / 2 : ℝ) : ℂ) • (x.val * y.val + y.val * x.val) =
      ((1 / 2 : ℝ) : ℂ) • (y.val * x.val + x.val * y.val)
    rw [add_comm])
  add_mul x y z := HMat.ext (by
    change ((1 / 2 : ℝ) : ℂ) • ((x.val + y.val) * z.val + z.val * (x.val + y.val)) =
      ((1 / 2 : ℝ) : ℂ) • (x.val * z.val + z.val * x.val) +
      ((1 / 2 : ℝ) : ℂ) • (y.val * z.val + z.val * y.val)
    simp only [add_mul, mul_add, smul_add]; abel)
  smul_mul r x y := HMat.ext (by
    change ((1 / 2 : ℝ) : ℂ) • (((r : ℂ) • x.val) * y.val + y.val * ((r : ℂ) • x.val)) =
      (r : ℂ) • (((1 / 2 : ℝ) : ℂ) • (x.val * y.val + y.val * x.val))
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, mul_comm])
  one_mul x := HMat.ext (by
    change ((1 / 2 : ℝ) : ℂ) • (1 * x.val + x.val * 1) = x.val
    rw [Matrix.one_mul, Matrix.mul_one, ← two_smul ℂ x.val, smul_smul]
    norm_num)
  jordan x y := HMat.ext (by
    change ((1 / 2 : ℝ) : ℂ) •
        (x.val * (((1 / 2 : ℝ) : ℂ) • ((x * x).val * y.val + y.val * (x * x).val)) +
        (((1 / 2 : ℝ) : ℂ) • ((x * x).val * y.val + y.val * (x * x).val)) * x.val) =
      ((1 / 2 : ℝ) : ℂ) •
        ((x * x).val * (((1 / 2 : ℝ) : ℂ) • (x.val * y.val + y.val * x.val)) +
        (((1 / 2 : ℝ) : ℂ) • (x.val * y.val + y.val * x.val)) * (x * x).val)
    rw [hmat_sq_val]
    simp only [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, smul_add, smul_smul, mul_assoc]
    abel)
  inner_assoc x y z := by
    change hmatInner (x * y) z = hmatInner y (x * z)
    have htr (A B : Matrix I I ℂ) : (∑ i, ∑ j, (A i j * B j i).re) = (Matrix.trace (A * B)).re := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
    change (∑ i, ∑ j, ((((1 / 2 : ℝ) : ℂ) • (x.val * y.val + y.val * x.val)) i j * z.val j i).re) =
      (∑ i, ∑ j, (y.val i j * (((1 / 2 : ℝ) : ℂ) • (x.val * z.val + z.val * x.val)) j i).re)
    rw [htr, htr]
    have h1 : Matrix.trace ((((1 / 2 : ℝ) : ℂ) • (x.val * y.val + y.val * x.val)) * z.val) =
        Matrix.trace (y.val * (((1 / 2 : ℝ) : ℂ) • (x.val * z.val + z.val * x.val))) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, Matrix.trace_smul,
        Matrix.trace_add, mul_assoc]
      rw [add_comm (Matrix.trace (y.val * (x.val * z.val)))]
      have hcy : Matrix.trace (x.val * (y.val * z.val)) = Matrix.trace (y.val * (z.val * x.val)) := by
        calc Matrix.trace (x.val * (y.val * z.val))
            = Matrix.trace ((y.val * z.val) * x.val) := Matrix.trace_mul_comm x.val (y.val * z.val)
          _ = Matrix.trace (y.val * (z.val * x.val)) := by rw [mul_assoc]
      rw [hcy]
    rw [h1]

lemma hmat_Q_val (s x : HMat I) :
    (TwoCopies.Q s x).val = s.val * x.val * s.val := by
  change (((2 : ℝ) : ℂ) • (((1 / 2 : ℝ) : ℂ) • (s.val * (((1 / 2 : ℝ) : ℂ) • (s.val * x.val + x.val * s.val)) +
      (((1 / 2 : ℝ) : ℂ) • (s.val * x.val + x.val * s.val)) * s.val)) -
    ((1 / 2 : ℝ) : ℂ) • ((s * s).val * x.val + x.val * (s * s).val)) = s.val * x.val * s.val
  rw [hmat_sq_val]
  simp only [Matrix.smul_mul, Matrix.mul_smul, mul_add, add_mul, smul_add, smul_smul, mul_assoc]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

lemma finrank_hmat : Module.finrank ℝ (HMat I) = Fintype.card I * Fintype.card I := by
  let e : Matrix I I ℂ ≃ₗ[ℝ] HMat I × HMat I :=
    { toFun := fun A =>
        (⟨((1 / 2 : ℝ) : ℂ) • (A + Aᴴ), by
            change (((1 / 2 : ℝ) : ℂ) • (A + Aᴴ))ᴴ = _
            rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
              Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]⟩,
         ⟨(-(Complex.I / 2)) • (A - Aᴴ), by
            change ((-(Complex.I / 2)) • (A - Aᴴ))ᴴ = _
            rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
              Matrix.conjTranspose_conjTranspose, Complex.star_def]
            ext i j
            simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
              map_neg, map_div₀, Complex.conj_I, map_ofNat]
            ring⟩)
      invFun := fun p => p.1.val + Complex.I • p.2.val
      left_inv := fun A => by
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
        push_cast
        linear_combination (-(1 / 2 : ℂ) * (A i j - Aᴴ i j)) * Complex.I_mul_I
      right_inv := fun p => by
        apply Prod.ext
        · apply HMat.ext; ext i j
          have h1 := congrFun (congrFun p.1.herm i) j
          have h2 := congrFun (congrFun p.2.herm i) j
          simp only [Matrix.conjTranspose_apply, Complex.star_def] at h1 h2
          simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
            Complex.star_def, smul_eq_mul, map_add, map_mul, Complex.conj_I, h1, h2]
          push_cast
          ring
        · apply HMat.ext; ext i j
          have h1 := congrFun (congrFun p.1.herm i) j
          have h2 := congrFun (congrFun p.2.herm i) j
          simp only [Matrix.conjTranspose_apply, Complex.star_def] at h1 h2
          simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
            Matrix.conjTranspose_apply, Complex.star_def, smul_eq_mul, map_add, map_mul,
            Complex.conj_I, h1, h2]
          linear_combination -(p.2.val i j) * Complex.I_mul_I
      map_add' := fun A B => by
        apply Prod.ext
        · apply HMat.ext; ext i j
          change ((1 / 2 : ℝ) : ℂ) * ((A + B) i j + (A + B)ᴴ i j) =
            ((1 / 2 : ℝ) : ℂ) * (A i j + Aᴴ i j) + ((1 / 2 : ℝ) : ℂ) * (B i j + Bᴴ i j)
          rw [Matrix.conjTranspose_add]; simp only [Matrix.add_apply]; ring
        · apply HMat.ext; ext i j
          change (-(Complex.I / 2)) * ((A + B) i j - (A + B)ᴴ i j) =
            (-(Complex.I / 2)) * (A i j - Aᴴ i j) + (-(Complex.I / 2)) * (B i j - Bᴴ i j)
          rw [Matrix.conjTranspose_add]; simp only [Matrix.add_apply]; ring
      map_smul' := fun r A => by
        apply Prod.ext
        · apply HMat.ext; ext i j
          change ((1 / 2 : ℝ) : ℂ) * ((r : ℂ) * A i j + star ((r : ℂ) * A j i)) =
            (r : ℂ) * (((1 / 2 : ℝ) : ℂ) * (A i j + star (A j i)))
          simp; ring
        · apply HMat.ext; ext i j
          change (-(Complex.I / 2)) * ((r : ℂ) * A i j - star ((r : ℂ) * A j i)) =
            (r : ℂ) * (-(Complex.I / 2) * (A i j - star (A j i)))
          simp; ring }
  have hdim := e.finrank_eq
  rw [Module.finrank_prod] at hdim
  have hM : Module.finrank ℝ (Matrix I I ℂ) = 2 * (Fintype.card I * Fintype.card I) := by
    rw [Module.finrank_matrix, Complex.finrank_real_complex]
    ring
  omega

end HMatAlgebra

/-- The complex qubit: 2×2 complex Hermitian matrices with operator norm and PSD order. -/
abbrev Qubit := OU (HMat (Fin 2))

/-- Two complex qubits: 4×4 complex Hermitian matrices with operator norm and PSD order. -/
abbrev TwoQubit := OU (HMat (Fin 2 × Fin 2))

def kronBilin : Qubit →ₗ[ℝ] Qubit →ₗ[ℝ] TwoQubit where
  toFun A :=
    { toFun := fun B =>
        ⟨⟨Matrix.kroneckerMap (· * ·) A.val.val B.val.val, by
          change (Matrix.kroneckerMap (· * ·) A.val.val B.val.val)ᴴ = _
          ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
          have hA := congrFun (congrFun A.val.herm i₁) j₁
          have hB := congrFun (congrFun B.val.herm i₂) j₂
          simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul'] at hA hB ⊢
          rw [hA, hB, mul_comm]⟩⟩
      map_add' := fun B₁ B₂ => OU.ext (HMat.ext (by
        ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
        change A.val.val i₁ j₁ * (B₁.val.val i₂ j₂ + B₂.val.val i₂ j₂) =
          A.val.val i₁ j₁ * B₁.val.val i₂ j₂ + A.val.val i₁ j₁ * B₂.val.val i₂ j₂
        ring))
      map_smul' := fun r B => OU.ext (HMat.ext (by
        ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
        change A.val.val i₁ j₁ * ((r : ℂ) * B.val.val i₂ j₂) =
          (r : ℂ) * (A.val.val i₁ j₁ * B.val.val i₂ j₂)
        ring)) }
  map_add' := fun A₁ A₂ => LinearMap.ext fun B => OU.ext (HMat.ext (by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    change (A₁.val.val i₁ j₁ + A₂.val.val i₁ j₁) * B.val.val i₂ j₂ =
      A₁.val.val i₁ j₁ * B.val.val i₂ j₂ + A₂.val.val i₁ j₁ * B.val.val i₂ j₂
    ring))
  map_smul' := fun r A => LinearMap.ext fun B => OU.ext (HMat.ext (by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    change ((r : ℂ) * A.val.val i₁ j₁) * B.val.val i₂ j₂ =
      (r : ℂ) * (A.val.val i₁ j₁ * B.val.val i₂ j₂)
    ring))

def kronLin : (Qubit ⊗[ℝ] Qubit) →ₗ[ℝ] TwoQubit :=
  TensorProduct.lift kronBilin

lemma kronLin_tmul_val (A B : Qubit) :
    (kronLin (A ⊗ₜ[ℝ] B)).val.val = Matrix.kroneckerMap (· * ·) A.val.val B.val.val := rfl

lemma kronLin_injective : Function.Injective kronLin := by
  let s : Fin 4 → HMat (Fin 2) := ![
    ⟨!![1, 0; 0, 1], by ext i j; fin_cases i <;> fin_cases j <;> simp⟩,
    ⟨!![0, 1; 1, 0], by ext i j; fin_cases i <;> fin_cases j <;> simp⟩,
    ⟨!![0, -Complex.I; Complex.I, 0], by ext i j; fin_cases i <;> fin_cases j <;> simp⟩,
    ⟨!![1, 0; 0, -1], by ext i j; fin_cases i <;> fin_cases j <;> simp⟩]
  have hs_orth : ∀ μ ν : Fin 4, hmatInner (s μ) (s ν) = if μ = ν then 2 else 0 := by
    intro μ ν
    fin_cases μ <;> fin_cases ν <;>
      simp [s, hmatInner, Fin.sum_univ_two] <;> norm_num
  have hs_li : LinearIndependent ℝ (fun μ => OU.mk (s μ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc μ
    have hsum : (∑ ν, c ν • s ν) = (0 : HMat (Fin 2)) := by
      have := congrArg (OU.equiv (HMat (Fin 2))) hc
      simpa [map_sum, map_smul, OU.equiv] using this
    have h0 : hmatInner (∑ ν, c ν • s ν) (s μ) = 0 := by
      rw [hsum]
      change ∑ i : Fin 2, ∑ j : Fin 2, ((0 : Matrix (Fin 2) (Fin 2) ℂ) i j * (s μ).val j i).re = 0
      simp
    have hsum_inner : hmatInner (∑ ν, c ν • s ν) (s μ) = ∑ ν, c ν * hmatInner (s ν) (s μ) := by
      change inner ℝ (∑ ν, c ν • s ν) (s μ) = _
      rw [sum_inner]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [real_inner_smul_left]; rfl
    rw [hsum_inner] at h0
    simp_rw [hs_orth] at h0
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
    linarith
  have hcard : Fintype.card (Fin 4) = Module.finrank ℝ Qubit := by
    rw [(OU.equiv (HMat (Fin 2))).finrank_eq, finrank_hmat]
    norm_num
  let b : Module.Basis (Fin 4) ℝ Qubit := basisOfLinearIndependentOfCardEqFinrank hs_li hcard
  have hb (μ : Fin 4) : b μ = ⟨s μ⟩ := by simp [b]
  let bb := b.tensorProduct b
  have hkron_inner (A B C D : Qubit) :
      hmatInner (kronLin (A ⊗ₜ[ℝ] B)).val (kronLin (C ⊗ₜ[ℝ] D)).val =
        hmatInner A.val C.val * hmatInner B.val D.val := by
    have htr_real (X Y : HMat (Fin 2)) :
        (∑ i : Fin 2, ∑ j : Fin 2, X.val i j * Y.val j i).im = 0 := by
      have hconj : star (∑ i : Fin 2, ∑ j : Fin 2, X.val i j * Y.val j i) =
          ∑ i : Fin 2, ∑ j : Fin 2, X.val i j * Y.val j i := by
        rw [star_sum]
        conv_lhs => arg 2; ext i; rw [star_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        have hX := congrFun (congrFun X.herm j) i
        have hY := congrFun (congrFun Y.herm i) j
        simp only [Matrix.conjTranspose_apply] at hX hY
        rw [star_mul', hX, hY, mul_comm]
      have := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    have hprod :
        ∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2,
          (kronLin (A ⊗ₜ[ℝ] B)).val.val p q * (kronLin (C ⊗ₜ[ℝ] D)).val.val q p =
        (∑ i : Fin 2, ∑ j : Fin 2, A.val.val i j * C.val.val j i) *
        (∑ k : Fin 2, ∑ l : Fin 2, B.val.val k l * D.val.val l k) := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, kronLin_tmul_val, Matrix.kroneckerMap_apply]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      trans (∑ k : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2,
        (A.val.val i j * C.val.val j i) * (B.val.val k l * D.val.val l k))
      · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun l _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
    have hre := congrArg Complex.re hprod
    rw [Complex.mul_re, htr_real A.val C.val, htr_real B.val D.val, mul_zero, sub_zero] at hre
    simpa only [hmatInner, Complex.re_sum] using hre
  intro u v huv
  rw [← sub_eq_zero]
  set w := u - v
  have hw : kronLin w = 0 := by rw [map_sub, huv, sub_self]
  rw [← bb.sum_repr w]
  refine Finset.sum_eq_zero fun p _ => ?_
  rcases p with ⟨p₁, p₂⟩
  have hcoeff : bb.repr w (p₁, p₂) = 0 := by
    have h0 : hmatInner (kronLin w).val (kronLin (bb (p₁, p₂))).val = 0 := by
      rw [hw]
      change ∑ i : Fin 2 × Fin 2, ∑ j : Fin 2 × Fin 2,
        ((0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) i j * (kronLin (bb (p₁, p₂))).val.val j i).re = 0
      simp
    have hlin : (kronLin w).val = ∑ q, bb.repr w q • (kronLin (bb q)).val := by
      have h1 : kronLin w = ∑ q, bb.repr w q • kronLin (bb q) := by
        have hw_eq : w = ∑ q, bb.repr w q • bb q := (bb.sum_repr w).symm
        calc kronLin w = kronLin (∑ q, bb.repr w q • bb q) := congrArg kronLin hw_eq
          _ = ∑ q, bb.repr w q • kronLin (bb q) := by rw [map_sum]; simp only [map_smul]
      have h2 := congrArg (OU.equiv (HMat (Fin 2 × Fin 2))) h1
      simpa [map_sum, map_smul, OU.equiv] using h2
    have hsum : hmatInner (kronLin w).val (kronLin (bb (p₁, p₂))).val =
        ∑ q, bb.repr w q * hmatInner (kronLin (bb q)).val (kronLin (bb (p₁, p₂))).val := by
      rw [hlin]
      change inner ℝ (∑ q, bb.repr w q • (kronLin (bb q)).val) (kronLin (bb (p₁, p₂))).val = _
      rw [sum_inner]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [real_inner_smul_left]; rfl
    rw [hsum] at h0
    have horth : ∀ q : Fin 4 × Fin 4,
        hmatInner (kronLin (bb q)).val (kronLin (bb (p₁, p₂))).val = if q = (p₁, p₂) then 4 else 0 := by
      intro q
      rcases q with ⟨q₁, q₂⟩
      have hbbq : bb (q₁, q₂) = b q₁ ⊗ₜ[ℝ] b q₂ := Module.Basis.tensorProduct_apply b b q₁ q₂
      have hbbp : bb (p₁, p₂) = b p₁ ⊗ₜ[ℝ] b p₂ := Module.Basis.tensorProduct_apply b b p₁ p₂
      rw [hbbq, hbbp, hkron_inner, hb, hb, hb, hb, hs_orth, hs_orth]
      by_cases h1 : q₁ = p₁ <;> by_cases h2 : q₂ = p₂
      · simp [h1, h2]; norm_num
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    simp_rw [horth] at h0
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
    linarith
  rw [hcoeff, zero_smul]

def kronEquiv : (Qubit ⊗[ℝ] Qubit) ≃ₗ[ℝ] TwoQubit := by
  have hdim : Module.finrank ℝ (Qubit ⊗[ℝ] Qubit) = Module.finrank ℝ TwoQubit := by
    rw [Module.finrank_tensorProduct, (OU.equiv (HMat (Fin 2))).finrank_eq,
      (OU.equiv (HMat (Fin 2 × Fin 2))).finrank_eq, finrank_hmat, finrank_hmat]
    simp [Fintype.card_prod]
  exact LinearEquiv.ofBijective kronLin
    ⟨kronLin_injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp kronLin_injective⟩

lemma kronEquiv_pos {a b : HMat (Fin 2)}
    (ha : TwoCopies.Positive a) (hb : TwoCopies.Positive b) :
    TwoCopies.Positive (kronEquiv (⟨a⟩ ⊗ₜ[ℝ] ⟨b⟩)).val := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  refine ⟨(kronEquiv (⟨x⟩ ⊗ₜ[ℝ] ⟨y⟩)).val, HMat.ext ?_⟩
  rw [hmat_sq_val]
  change Matrix.kroneckerMap (· * ·) x.val y.val * Matrix.kroneckerMap (· * ·) x.val y.val =
    Matrix.kroneckerMap (· * ·) (x * x).val (y * y).val
  rw [hmat_sq_val, hmat_sq_val, Matrix.mul_kronecker_mul]

/-- A complex qubit (`Qubit` = 2×2 complex Hermitian matrices with Lüders product) satisfies
every hypothesis of `LocalTomography.complex_of_self_composite`. -/
theorem qubit_admits_self_composite :
    ∃ (T : Type) (_ : SystemSpace T) (P : SequentialProduct Qubit)
      (Q : SequentialProduct T) (e : (Qubit ⊗[ℝ] Qubit) ≃ₗ[ℝ] T),
      (∀ a b, Effect a → Effect b → Effect (e (a ⊗ₜ[ℝ] b))) ∧
      (∀ a b c d, Effect a → Effect b → Effect c → Effect d →
        Q.sp (e (a ⊗ₜ[ℝ] b)) (e (c ⊗ₜ[ℝ] d)) = e (P.sp a c ⊗ₜ[ℝ] P.sp b d)) := by
  obtain ⟨P, hP⟩ := ouLuders (HMat (Fin 2))
  obtain ⟨Q, hQ⟩ := ouLuders (HMat (Fin 2 × Fin 2))
  have h1 : (kronEquiv ((unit Qubit) ⊗ₜ[ℝ] (unit Qubit))).val = (1 : HMat (Fin 2 × Fin 2)) := by
    apply HMat.ext
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    change (1 : Matrix (Fin 2) (Fin 2) ℂ) i₁ j₁ * (1 : Matrix (Fin 2) (Fin 2) ℂ) i₂ j₂ =
      (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (i₁, i₂) (j₁, j₂)
    by_cases h11 : i₁ = j₁ <;> by_cases h22 : i₂ = j₂ <;>
      simp [Matrix.one_apply, Prod.ext_iff, h11, h22]
  have heff : ∀ a b : Qubit, Effect a → Effect b → Effect (kronEquiv (a ⊗ₜ[ℝ] b)) := by
    intro a b ha hb
    rw [ou_effect_iff] at ha hb ⊢
    refine ⟨kronEquiv_pos ha.1 hb.1, ?_⟩
    show TwoCopies.Positive (1 - (kronEquiv (a ⊗ₜ[ℝ] b)).val)
    have hsplit : (1 : HMat (Fin 2 × Fin 2)) - (kronEquiv (a ⊗ₜ[ℝ] b)).val =
        (kronEquiv (⟨(1 : HMat (Fin 2)) - a.val⟩ ⊗ₜ[ℝ] b)).val +
        (kronEquiv (⟨(1 : HMat (Fin 2))⟩ ⊗ₜ[ℝ] ⟨(1 : HMat (Fin 2)) - b.val⟩)).val := by
      rw [← h1]
      apply HMat.ext
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      change (1 : Matrix (Fin 2) (Fin 2) ℂ) i₁ j₁ * (1 : Matrix (Fin 2) (Fin 2) ℂ) i₂ j₂ -
          a.val.val i₁ j₁ * b.val.val i₂ j₂ =
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) i₁ j₁ - a.val.val i₁ j₁) * b.val.val i₂ j₂ +
        (1 : Matrix (Fin 2) (Fin 2) ℂ) i₁ j₁ * ((1 : Matrix (Fin 2) (Fin 2) ℂ) i₂ j₂ - b.val.val i₂ j₂)
      ring
    rw [hsplit]
    exact positive_add' (kronEquiv_pos ha.2 hb.1)
      (kronEquiv_pos ⟨1, EuclideanJordanAlgebra.one_mul 1⟩ hb.2)
  refine ⟨TwoQubit, inferInstance, P, Q, kronEquiv, heff, ?_⟩
  intro a b c d ha hb hc hd
  rw [hQ _ _ (heff a b ha hb) (heff c d hc hd), hP a c ha hc, hP b d hb hd]
  rw [ou_effect_iff] at ha hb
  have hsqa := TwoCopies.Split.sqrt_spec a.val ha.1
  have hsqb := TwoCopies.Split.sqrt_spec b.val hb.1
  have hsqab := TwoCopies.Split.sqrt_spec (kronEquiv (a ⊗ₜ[ℝ] b)).val (kronEquiv_pos ha.1 hb.1)
  have hsqrt_eq : TwoCopies.sqrt (kronEquiv (a ⊗ₜ[ℝ] b)).val =
      (kronEquiv (⟨TwoCopies.sqrt a.val⟩ ⊗ₜ[ℝ] ⟨TwoCopies.sqrt b.val⟩)).val := by
    apply TwoCopies.Split.unique_positive_square _ _ hsqab.1 (kronEquiv_pos hsqa.1 hsqb.1)
    rw [hsqab.2]
    apply HMat.ext
    rw [hmat_sq_val]
    change Matrix.kroneckerMap (· * ·) a.val.val b.val.val =
      Matrix.kroneckerMap (· * ·) (TwoCopies.sqrt a.val).val (TwoCopies.sqrt b.val).val *
        Matrix.kroneckerMap (· * ·) (TwoCopies.sqrt a.val).val (TwoCopies.sqrt b.val).val
    rw [← Matrix.mul_kronecker_mul, ← hmat_sq_val, ← hmat_sq_val, hsqa.2, hsqb.2]
  apply OU.ext
  apply HMat.ext
  show (TwoCopies.Q (TwoCopies.sqrt (kronEquiv (a ⊗ₜ[ℝ] b)).val) (kronEquiv (c ⊗ₜ[ℝ] d)).val).val =
    (kronEquiv (⟨TwoCopies.Q (TwoCopies.sqrt a.val) c.val⟩ ⊗ₜ[ℝ]
      ⟨TwoCopies.Q (TwoCopies.sqrt b.val) d.val⟩)).val.val
  rw [hsqrt_eq, hmat_Q_val]
  change Matrix.kroneckerMap (· * ·) (TwoCopies.sqrt a.val).val (TwoCopies.sqrt b.val).val *
      Matrix.kroneckerMap (· * ·) c.val.val d.val.val *
      Matrix.kroneckerMap (· * ·) (TwoCopies.sqrt a.val).val (TwoCopies.sqrt b.val).val =
    Matrix.kroneckerMap (· * ·) (TwoCopies.Q (TwoCopies.sqrt a.val) c.val).val
      (TwoCopies.Q (TwoCopies.sqrt b.val) d.val).val
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hmat_Q_val, hmat_Q_val]

end ComplexQubit

/-! ### 4. Real symmetric 2×2 matrices (`H₂(ℝ)`) fail the self-composite hypotheses -/

section RealSymmetricTwoByTwo

/-- Real symmetric 2×2 matrices `[[a, b], [b, c]]` as a real Euclidean Jordan algebra. -/
structure RMat2 where
  val : Matrix (Fin 2) (Fin 2) ℝ
  symm : valᵀ = val

@[ext] lemma RMat2.ext {x y : RMat2} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance : AddCommGroup RMat2 where
  add x y := ⟨x.val + y.val, by rw [Matrix.transpose_add, x.symm, y.symm]⟩
  zero := ⟨0, Matrix.transpose_zero⟩
  neg x := ⟨-x.val, by rw [Matrix.transpose_neg, x.symm]⟩
  sub x y := ⟨x.val - y.val, by rw [Matrix.transpose_sub, x.symm, y.symm]⟩
  nsmul n x := ⟨n • x.val, by
    ext i j
    have h := congrFun (congrFun x.symm i) j
    simp only [Matrix.transpose_apply, Matrix.smul_apply] at h ⊢
    rw [h]⟩
  zsmul n x := ⟨n • x.val, by
    ext i j
    have h := congrFun (congrFun x.symm i) j
    simp only [Matrix.transpose_apply, Matrix.smul_apply] at h ⊢
    rw [h]⟩
  add_assoc a b c := RMat2.ext (add_assoc a.val b.val c.val)
  zero_add a := RMat2.ext (zero_add a.val)
  add_zero a := RMat2.ext (add_zero a.val)
  neg_add_cancel a := RMat2.ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := RMat2.ext (sub_eq_add_neg a.val b.val)
  add_comm a b := RMat2.ext (add_comm a.val b.val)
  nsmul_zero x := RMat2.ext (zero_nsmul x.val)
  nsmul_succ n x := RMat2.ext (succ_nsmul x.val n)
  zsmul_zero' x := RMat2.ext (zero_zsmul x.val)
  zsmul_succ' n x := RMat2.ext (by
    change ((n.succ : ℕ) : ℤ) • x.val = (n : ℤ) • x.val + x.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := RMat2.ext (by
    change Int.negSucc n • x.val = -(((n.succ : ℕ) : ℤ) • x.val)
    rw [negSucc_zsmul, natCast_zsmul])

instance : Module ℝ RMat2 where
  smul r x := ⟨r • x.val, by rw [Matrix.transpose_smul, x.symm]⟩
  one_smul x := RMat2.ext (one_smul ℝ x.val)
  mul_smul r s x := RMat2.ext (mul_smul r s x.val)
  smul_zero r := RMat2.ext (smul_zero r)
  smul_add r x y := RMat2.ext (smul_add r x.val y.val)
  add_smul r s x := RMat2.ext (add_smul r s x.val)
  zero_smul x := RMat2.ext (zero_smul ℝ x.val)

@[simp] lemma RMat2.zero_val : (0 : RMat2).val = 0 := rfl
@[simp] lemma RMat2.add_val (x y : RMat2) : (x + y).val = x.val + y.val := rfl
@[simp] lemma RMat2.sub_val (x y : RMat2) : (x - y).val = x.val - y.val := rfl
@[simp] lemma RMat2.smul_val (r : ℝ) (x : RMat2) : (r • x).val = r • x.val := rfl

def rmat2Equiv : RMat2 ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x := ![x.val 0 0, x.val 0 1, x.val 1 1]
  invFun v := ⟨!![v 0, v 1; v 1, v 2], by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  left_inv x := by
    apply RMat2.ext; ext i j
    have h10 : x.val 1 0 = x.val 0 1 := by
      have := congrFun (congrFun x.symm 0) 1
      simpa using this
    fin_cases i <;> fin_cases j <;> simp [h10]
  right_inv v := by ext k; fin_cases k <;> simp
  map_add' x y := by ext k; fin_cases k <;> rfl
  map_smul' r x := by ext k; fin_cases k <;> rfl

instance : FiniteDimensional ℝ RMat2 :=
  FiniteDimensional.of_injective rmat2Equiv.toLinearMap rmat2Equiv.injective

def rmatInner (x y : RMat2) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, x.val i j * y.val j i

lemma rmatInner_eq_frob (x y : RMat2) :
    rmatInner x y = ∑ i : Fin 2, ∑ j : Fin 2, x.val i j * y.val i j := by
  unfold rmatInner
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hy : y.val j i = y.val i j := by
    have := congrFun (congrFun y.symm i) j
    simpa using this
  rw [hy]

@[instance_reducible]
def rmatInnerCore : InnerProductSpace.Core ℝ RMat2 where
  inner := rmatInner
  conj_inner_symm x y := by
    change rmatInner y x = rmatInner x y
    rw [rmatInner_eq_frob, rmatInner_eq_frob]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  re_inner_nonneg x := by
    change 0 ≤ rmatInner x x
    rw [rmatInner_eq_frob]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  definite x hx := by
    change rmatInner x x = 0 at hx
    rw [rmatInner_eq_frob] at hx
    apply RMat2.ext; ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => mul_self_nonneg _).mp hx i (Finset.mem_univ i)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => mul_self_nonneg _).mp
      hi j (Finset.mem_univ j)
    exact mul_self_eq_zero.mp hij
  add_left x y z := by
    change ∑ i, ∑ j, ((x.val + y.val) i j * z.val j i) =
      (∑ i, ∑ j, x.val i j * z.val j i) + (∑ i, ∑ j, y.val i j * z.val j i)
    simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  smul_left x y r := by
    change ∑ i, ∑ j, ((r • x.val) i j * y.val j i) =
      r * ∑ i, ∑ j, x.val i j * y.val j i
    simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

instance : NormedAddCommGroup RMat2 := rmatInnerCore.toNormedAddCommGroup
instance : InnerProductSpace ℝ RMat2 := InnerProductSpace.ofCore rmatInnerCore.toCore

lemma rmat_jordan_symm (x y : RMat2) :
    ((1 / 2 : ℝ) • (x.val * y.val + y.val * x.val))ᵀ =
      (1 / 2 : ℝ) • (x.val * y.val + y.val * x.val) := by
  rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    x.symm, y.symm, add_comm]

instance : Mul RMat2 :=
  ⟨fun x y => ⟨(1 / 2 : ℝ) • (x.val * y.val + y.val * x.val), rmat_jordan_symm x y⟩⟩

instance : One RMat2 := ⟨⟨1, Matrix.transpose_one⟩⟩

lemma rmat_sq_val (x : RMat2) : (x * x).val = x.val * x.val := by
  change (1 / 2 : ℝ) • (x.val * x.val + x.val * x.val) = x.val * x.val
  rw [← two_smul ℝ (x.val * x.val), smul_smul]; norm_num

instance : EuclideanJordanAlgebra RMat2 where
  mul_comm x y := RMat2.ext (by
    change (1 / 2 : ℝ) • (x.val * y.val + y.val * x.val) =
      (1 / 2 : ℝ) • (y.val * x.val + x.val * y.val)
    rw [add_comm])
  add_mul x y z := RMat2.ext (by
    change (1 / 2 : ℝ) • ((x.val + y.val) * z.val + z.val * (x.val + y.val)) =
      (1 / 2 : ℝ) • (x.val * z.val + z.val * x.val) +
      (1 / 2 : ℝ) • (y.val * z.val + z.val * y.val)
    simp only [add_mul, mul_add, smul_add]; abel)
  smul_mul r x y := RMat2.ext (by
    change (1 / 2 : ℝ) • ((r • x.val) * y.val + y.val * (r • x.val)) =
      r • ((1 / 2 : ℝ) • (x.val * y.val + y.val * x.val))
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, mul_comm])
  one_mul x := RMat2.ext (by
    change (1 / 2 : ℝ) • (1 * x.val + x.val * 1) = x.val
    rw [Matrix.one_mul, Matrix.mul_one, ← two_smul ℝ x.val, smul_smul]
    norm_num)
  jordan x y := RMat2.ext (by
    change (1 / 2 : ℝ) •
        (x.val * ((1 / 2 : ℝ) • ((x * x).val * y.val + y.val * (x * x).val)) +
        ((1 / 2 : ℝ) • ((x * x).val * y.val + y.val * (x * x).val)) * x.val) =
      (1 / 2 : ℝ) •
        ((x * x).val * ((1 / 2 : ℝ) • (x.val * y.val + y.val * x.val)) +
        ((1 / 2 : ℝ) • (x.val * y.val + y.val * x.val)) * (x * x).val)
    rw [rmat_sq_val]
    simp only [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, smul_add, smul_smul, mul_assoc]
    abel)
  inner_assoc x y z := by
    change rmatInner (x * y) z = rmatInner y (x * z)
    have htr (A B : Matrix (Fin 2) (Fin 2) ℝ) :
        (∑ i, ∑ j, A i j * B j i) = Matrix.trace (A * B) := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    change (∑ i, ∑ j, ((1 / 2 : ℝ) • (x.val * y.val + y.val * x.val)) i j * z.val j i) =
      (∑ i, ∑ j, y.val i j * ((1 / 2 : ℝ) • (x.val * z.val + z.val * x.val)) j i)
    rw [htr, htr]
    simp only [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, Matrix.trace_smul,
      Matrix.trace_add, mul_assoc]
    rw [add_comm (Matrix.trace (y.val * (x.val * z.val)))]
    have hcy : Matrix.trace (x.val * (y.val * z.val)) = Matrix.trace (y.val * (z.val * x.val)) := by
      calc Matrix.trace (x.val * (y.val * z.val))
          = Matrix.trace ((y.val * z.val) * x.val) := Matrix.trace_mul_comm x.val (y.val * z.val)
        _ = Matrix.trace (y.val * (z.val * x.val)) := by rw [mul_assoc]
    rw [hcy]

/-- Real symmetric 2×2 matrices with their operator norm and PSD order. -/
abbrev RealSym2 := OU RMat2

/-- `RealSym2` has dimension 3, so its tensor square has dimension `9`, whereas four
joint outcomes of two rank-2 real systems would need `4 + 6·1 = 10` dimensions. -/
theorem real_symmetric_two_by_two_dim_count :
    Module.finrank ℝ RealSym2 = 3 ∧
      Module.finrank ℝ (RealSym2 ⊗[ℝ] RealSym2) = 9 ∧
      (2 + 1) ^ 2 = 9 ∧ 4 + 6 * 1 = 10 := by
  have h3 : Module.finrank ℝ RealSym2 = 3 := by
    rw [(OU.equiv RMat2).finrank_eq, rmat2Equiv.finrank_eq, Module.finrank_fin_fun]
  refine ⟨h3, ?_, by norm_num, by norm_num⟩
  rw [Module.finrank_tensorProduct, h3]

/-- `RealSym2` does carry a valid sequential product (Lüders). -/
theorem real_symmetric_two_by_two_has_product :
    Nonempty (SequentialProduct RealSym2) :=
  ⟨(ouLuders RMat2).1⟩

lemma rmat2_pos_quad {x : RMat2} (hx : TwoCopies.Positive x) (u v : ℝ) :
    0 ≤ x.val 0 0 * u ^ 2 + 2 * x.val 0 1 * u * v + x.val 1 1 * v ^ 2 := by
  obtain ⟨y, rfl⟩ := hx
  have hy10 : y.val 1 0 = y.val 0 1 := by
    have := congrFun (congrFun y.symm 0) 1
    simpa using this
  rw [rmat_sq_val]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hy10]
  nlinarith [sq_nonneg (y.val 0 0 * u + y.val 0 1 * v), sq_nonneg (y.val 0 1 * u + y.val 1 1 * v)]

lemma rmat2_pos_det {x : RMat2} (hx : TwoCopies.Positive x) :
    0 ≤ x.val 0 0 ∧ 0 ≤ x.val 1 1 ∧ x.val 0 1 ^ 2 ≤ x.val 0 0 * x.val 1 1 := by
  have ha : 0 ≤ x.val 0 0 := by simpa using rmat2_pos_quad hx 1 0
  have hc : 0 ≤ x.val 1 1 := by simpa using rmat2_pos_quad hx 0 1
  refine ⟨ha, hc, ?_⟩
  by_cases ha0 : x.val 0 0 = 0
  · have hq := fun t : ℝ => rmat2_pos_quad hx t 1
    simp only [ha0, zero_mul, zero_add, one_pow, mul_one] at hq
    by_contra hb
    push Not at hb
    have hb0 : x.val 0 1 ≠ 0 := by intro h; rw [ha0, h] at hb; norm_num at hb
    have := hq (-(x.val 1 1 + 1) / (2 * x.val 0 1))
    have hmul : 2 * x.val 0 1 * (-(x.val 1 1 + 1) / (2 * x.val 0 1)) = -(x.val 1 1 + 1) := by
      field_simp
    linarith
  · have hq := rmat2_pos_quad hx (-x.val 0 1) (x.val 0 0)
    have hap : 0 < x.val 0 0 := lt_of_le_of_ne ha (Ne.symm ha0)
    nlinarith

lemma finrank_selfAdjoint_blocks (k : ℕ) (n : Fin k → ℕ) :
    Module.finrank ℝ (selfAdjoint (Blocks k n)) = ∑ i : Fin k, n i * n i := by
  let e : selfAdjoint (Blocks k n) ≃ₗ[ℝ] (∀ i : Fin k, HMat (Fin (n i))) :=
    { toFun := fun A i => ⟨A.val i, by
        have h := congrFun (selfAdjoint.mem_iff.mp A.property) i
        exact h⟩
      invFun := fun f => ⟨fun i => (f i).val, by
        rw [selfAdjoint.mem_iff]
        funext i
        exact (f i).herm⟩
      left_inv := fun A => by apply Subtype.ext; funext i; rfl
      right_inv := fun f => by funext i; exact HMat.ext rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r A => by
        funext i; apply HMat.ext; ext a b
        change (r : ℂ) * A.val i a b = (r : ℂ) * A.val i a b
        rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finrank_hmat, Fintype.card_fin]

def realSym2Rays : Fin 4 → RealSym2 := ![
  ⟨⟨!![1, 0; 0, 0], by ext i j; fin_cases i <;> fin_cases j <;> simp⟩⟩,
  ⟨⟨!![0, 0; 0, 1], by ext i j; fin_cases i <;> fin_cases j <;> simp⟩⟩,
  ⟨⟨!![1, 1; 1, 1], by ext i j; fin_cases i <;> fin_cases j <;> simp⟩⟩,
  ⟨⟨!![1, -1; -1, 1], by ext i j; fin_cases i <;> fin_cases j <;> simp⟩⟩]

lemma realSym2Rays_pos (m : Fin 4) : (0 : RealSym2) ≤ realSym2Rays m := by
  change TwoCopies.Positive ((realSym2Rays m).val - 0)
  rw [sub_zero]
  have hinv2 : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  fin_cases m
  · refine ⟨(realSym2Rays 0).val, RMat2.ext ?_⟩
    rw [rmat_sq_val]
    ext i j; fin_cases i <;> fin_cases j <;> simp [realSym2Rays, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨(realSym2Rays 1).val, RMat2.ext ?_⟩
    rw [rmat_sq_val]
    ext i j; fin_cases i <;> fin_cases j <;> simp [realSym2Rays, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨(1 / Real.sqrt 2) • (realSym2Rays 2).val, RMat2.ext ?_⟩
    rw [rmat_sq_val]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [realSym2Rays, Matrix.mul_apply, Fin.sum_univ_two] <;>
      (ring_nf; norm_num [hinv2])
  · refine ⟨(1 / Real.sqrt 2) • (realSym2Rays 3).val, RMat2.ext ?_⟩
    rw [rmat_sq_val]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [realSym2Rays, Matrix.mul_apply, Fin.sum_univ_two] <;>
      (ring_nf; norm_num [hinv2])

lemma realSym2Rays_ne_zero (m : Fin 4) : realSym2Rays m ≠ 0 := by
  fin_cases m <;> intro h
  · have := congrFun (congrFun (congrArg (fun z : RealSym2 => z.val.val) h) 0) 0
    simp [realSym2Rays] at this
  · have := congrFun (congrFun (congrArg (fun z : RealSym2 => z.val.val) h) 1) 1
    simp [realSym2Rays] at this
  · have := congrFun (congrFun (congrArg (fun z : RealSym2 => z.val.val) h) 0) 0
    simp [realSym2Rays] at this
  · have := congrFun (congrFun (congrArg (fun z : RealSym2 => z.val.val) h) 0) 0
    simp [realSym2Rays] at this

lemma realSym2Rays_extreme (m : Fin 4) (u : RealSym2) (hu0 : 0 ≤ u) (hum : u ≤ realSym2Rays m) :
    ∃ t : ℝ, u = t • realSym2Rays m := by
  have hpu : TwoCopies.Positive u.val := by
    have h1' : TwoCopies.Positive (u.val - 0) := hu0; rwa [sub_zero] at h1'
  have hpd : TwoCopies.Positive ((realSym2Rays m).val - u.val) := hum
  have ⟨hua, huc, hudet⟩ := rmat2_pos_det hpu
  have h10 : u.val.val 1 0 = u.val.val 0 1 := by
    have := congrFun (congrFun u.val.symm 0) 1; simpa using this
  fin_cases m
  · have hq := rmat2_pos_quad hpd 0 1
    simp [realSym2Rays] at hq
    have huc0 : u.val.val 1 1 = 0 := by linarith
    have hub0 : u.val.val 0 1 = 0 := by nlinarith
    refine ⟨u.val.val 0 0, OU.ext (RMat2.ext ?_)⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [realSym2Rays, huc0, hub0, h10]
  · have hq := rmat2_pos_quad hpd 1 0
    simp [realSym2Rays] at hq
    have hua0 : u.val.val 0 0 = 0 := by linarith
    have hub0 : u.val.val 0 1 = 0 := by nlinarith
    refine ⟨u.val.val 1 1, OU.ext (RMat2.ext ?_)⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [realSym2Rays, hua0, hub0, h10]
  · have hq1 := rmat2_pos_quad hpu 1 (-1)
    have hq2 := rmat2_pos_quad hpd 1 (-1)
    simp [realSym2Rays] at hq1 hq2
    have hsum0 : u.val.val 0 0 - 2 * u.val.val 0 1 + u.val.val 1 1 = 0 := by linarith
    have hdiff0 : (u.val.val 0 0 - u.val.val 1 1) ^ 2 ≤ 0 := by nlinarith
    have hac : u.val.val 0 0 = u.val.val 1 1 := by nlinarith
    have hab : u.val.val 0 1 = u.val.val 0 0 := by linarith
    refine ⟨u.val.val 0 0, OU.ext (RMat2.ext ?_)⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [realSym2Rays, hac, hab, h10]
  · have hq1 := rmat2_pos_quad hpu 1 1
    have hq2 := rmat2_pos_quad hpd 1 1
    simp [realSym2Rays] at hq1 hq2
    have hsum0 : u.val.val 0 0 + 2 * u.val.val 0 1 + u.val.val 1 1 = 0 := by linarith
    have hdiff0 : (u.val.val 0 0 - u.val.val 1 1) ^ 2 ≤ 0 := by nlinarith
    have hac : u.val.val 0 0 = u.val.val 1 1 := by nlinarith
    have hab : u.val.val 0 1 = -u.val.val 0 0 := by linarith
    refine ⟨u.val.val 0 0, OU.ext (RMat2.ext ?_)⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [realSym2Rays, hac, hab, h10]

/-- Real symmetric 2×2 matrices (`RealSym2`) admit **no** self-composite obeying the
hypotheses of `LocalTomography.complex_of_self_composite`, for *any* sequential product `P`. -/
theorem real_symmetric_two_by_two_no_self_composite :
    ¬ ∃ (P : SequentialProduct RealSym2) (T : Type) (_ : SystemSpace T)
      (Q : SequentialProduct T) (e : (RealSym2 ⊗[ℝ] RealSym2) ≃ₗ[ℝ] T),
      (∀ a b, Effect a → Effect b → Effect (e (a ⊗ₜ[ℝ] b))) ∧
      (∀ a b c d, Effect a → Effect b → Effect c → Effect d →
        Q.sp (e (a ⊗ₜ[ℝ] b)) (e (c ⊗ₜ[ℝ] d)) = e (P.sp a c ⊗ₜ[ℝ] P.sp b d)) := by
  rintro ⟨P, T, hT, Q, e, heff, hlaw⟩
  obtain ⟨k, n, f, hn, _, _, hpos⟩ :=
    LocalTomography.complex_of_self_composite RealSym2 T P Q e heff hlaw
  have hsum : ∑ i : Fin k, n i * n i = 3 := by
    have h1 := f.finrank_eq
    rw [real_symmetric_two_by_two_dim_count.1, finrank_selfAdjoint_blocks] at h1
    exact h1.symm
  have hn1 : ∀ i : Fin k, n i = 1 := by
    intro i
    have hi : n i * n i ≤ ∑ j : Fin k, n j * n j :=
      Finset.single_le_sum (f := fun j => n j * n j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hpos_i : 1 ≤ n i := hn i
    nlinarith
  have hk : k = 3 := by
    have hones : (∑ _i : Fin k, (1 : ℕ)) = 3 := by
      rw [← hsum]
      exact Finset.sum_congr rfl fun i _ => by rw [hn1 i]
    simpa using hones
  let g : RealSym2 →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun x i => ((f x : Blocks k n) i ⟨0, hn i⟩ ⟨0, hn i⟩).re
      map_add' := fun x y => by funext i; simp
      map_smul' := fun r x => by funext i; simp }
  have hherm_im (A : selfAdjoint (Blocks k n)) (i : Fin k) :
      ((A : Blocks k n) i ⟨0, hn i⟩ ⟨0, hn i⟩).im = 0 := by
    have hstar : star (A : Blocks k n) = (A : Blocks k n) := selfAdjoint.mem_iff.mp A.property
    have hi : ((A : Blocks k n) i)ᴴ = (A : Blocks k n) i := by
      have := congrFun hstar i
      simpa [Pi.star_apply, Matrix.star_eq_conjTranspose] using this
    have hij := congrFun (congrFun hi ⟨0, hn i⟩) ⟨0, hn i⟩
    have him := congrArg Complex.im hij
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at him
    linarith
  have hg_inj : Function.Injective g := by
    intro x y hxy
    apply f.injective
    apply Subtype.ext
    funext i
    ext a b
    have ha : a = ⟨0, hn i⟩ := Fin.ext (by have := a.isLt; have := hn1 i; omega)
    have hb : b = ⟨0, hn i⟩ := Fin.ext (by have := b.isLt; have := hn1 i; omega)
    subst ha hb
    apply Complex.ext
    · exact congrFun hxy i
    · rw [hherm_im (f x) i, hherm_im (f y) i]
  have hg_surj : Function.Surjective g := by
    have hdim : Module.finrank ℝ RealSym2 = Module.finrank ℝ (Fin k → ℝ) := by
      rw [real_symmetric_two_by_two_dim_count.1, Module.finrank_fin_fun, hk]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hg_inj
  let geq : RealSym2 ≃ₗ[ℝ] (Fin k → ℝ) := LinearEquiv.ofBijective g ⟨hg_inj, hg_surj⟩
  have hg_pos (x : RealSym2) : (0 : RealSym2) ≤ x ↔ ∀ i : Fin k, 0 ≤ geq x i := by
    rw [hpos x]
    constructor
    · rintro ⟨y, hy⟩ i
      have h00 := congrFun (congrFun (congrFun hy i) ⟨0, hn i⟩) ⟨0, hn i⟩
      have hsum_one : ∀ F : Fin (n i) → ℂ, ∑ t : Fin (n i), F t = F ⟨0, hn i⟩ := by
        intro F
        have huniq : Finset.univ = ({⟨0, hn i⟩} : Finset (Fin (n i))) := by
          ext t; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Fin.ext (by have := t.isLt; have := hn1 i; omega)
        rw [huniq, Finset.sum_singleton]
      change ((f x : Blocks k n) i ⟨0, hn i⟩ ⟨0, hn i⟩).re ≥ 0
      rw [h00]
      simp only [Pi.mul_apply, Matrix.mul_apply, hsum_one, Complex.mul_re,
        hherm_im (f y) i, mul_zero, sub_zero]
      exact mul_self_nonneg _
    · intro hge
      let y : RealSym2 := geq.symm (fun i => Real.sqrt (geq x i))
      refine ⟨y, ?_⟩
      funext i
      ext a b
      have ha : a = ⟨0, hn i⟩ := Fin.ext (by have := a.isLt; have := hn1 i; omega)
      have hb : b = ⟨0, hn i⟩ := Fin.ext (by have := b.isLt; have := hn1 i; omega)
      subst ha hb
      have hsum_one : ∀ F : Fin (n i) → ℂ, ∑ t : Fin (n i), F t = F ⟨0, hn i⟩ := by
        intro F
        have huniq : Finset.univ = ({⟨0, hn i⟩} : Finset (Fin (n i))) := by
          ext t; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Fin.ext (by have := t.isLt; have := hn1 i; omega)
        rw [huniq, Finset.sum_singleton]
      have hyi : ((f y : Blocks k n) i ⟨0, hn i⟩ ⟨0, hn i⟩).re = Real.sqrt (geq x i) :=
        congrFun (geq.apply_symm_apply (fun i => Real.sqrt (geq x i))) i
      apply Complex.ext
      · simp only [Pi.mul_apply, Matrix.mul_apply, hsum_one, Complex.mul_re,
          hherm_im (f y) i, mul_zero, sub_zero, hyi, Real.mul_self_sqrt (hge i)]
        rfl
      · simp only [Pi.mul_apply, Matrix.mul_apply, hsum_one, Complex.mul_im,
          hherm_im (f y) i, mul_zero, zero_mul, add_zero, hherm_im (f x) i]
  have hsingle (m : Fin 4) : ∃ i : Fin k, 0 < geq (realSym2Rays m) i ∧
      ∀ j : Fin k, j ≠ i → geq (realSym2Rays m) j = 0 := by
    have hge := (hg_pos (realSym2Rays m)).mp (realSym2Rays_pos m)
    have hne : geq (realSym2Rays m) ≠ 0 :=
      fun h => realSym2Rays_ne_zero m (geq.injective (by rwa [map_zero]))
    have hex : ∃ i : Fin k, 0 < geq (realSym2Rays m) i := by
      by_contra hall
      push Not at hall
      apply hne
      funext i
      exact le_antisymm (hall i) (hge i)
    obtain ⟨i, hi⟩ := hex
    let u : RealSym2 := geq.symm (fun j => if j = i then geq (realSym2Rays m) i else 0)
    have hu_eq : ∀ j, geq u j = if j = i then geq (realSym2Rays m) i else 0 := fun j =>
      congrFun (geq.apply_symm_apply _) j
    have hu0 : 0 ≤ u := (hg_pos u).mpr fun j => by
      rw [hu_eq]; split_ifs <;> [exact le_of_lt hi; exact le_rfl]
    have hum : u ≤ realSym2Rays m := by
      have hsub : 0 ≤ realSym2Rays m - u := (hg_pos (realSym2Rays m - u)).mpr fun j => by
        rw [map_sub, Pi.sub_apply, hu_eq]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji, hge j]
      have hsub' : TwoCopies.Positive ((realSym2Rays m).val - u.val - 0) := hsub
      rwa [sub_zero] at hsub'
    obtain ⟨t, ht⟩ := realSym2Rays_extreme m u hu0 hum
    have hti : geq u i = t * geq (realSym2Rays m) i := by
      rw [ht, map_smul]; rfl
    rw [hu_eq, ite_eq_left rfl] at hti
    have ht1 : t = 1 := by nlinarith
    refine ⟨i, hi, fun j hj => ?_⟩
    have htj : geq u j = t * geq (realSym2Rays m) j := by
      rw [ht, map_smul]; rfl
    rw [hu_eq, ite_eq_right hj, ht1, one_mul] at htj
    exact htj.symm
  choose idx hidx_pos hidx_zero using hsingle
  have hlt : Fintype.card (Fin k) < Fintype.card (Fin 4) := by simp [hk]
  obtain ⟨m₁, m₂, hmne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt idx hlt
  let c : ℝ := geq (realSym2Rays m₁) (idx m₁) / geq (realSym2Rays m₂) (idx m₂)
  have hsame : realSym2Rays m₁ = c • realSym2Rays m₂ := by
    apply geq.injective
    funext j
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j = idx m₁
    · subst hj
      have hpos2 : geq (realSym2Rays m₂) (idx m₂) ≠ 0 := ne_of_gt (hidx_pos m₂)
      dsimp only [c]
      rw [heq]
      field_simp [hpos2]
    · rw [hidx_zero m₁ j hj, hidx_zero m₂ j (heq ▸ hj), mul_zero]
  have h00 := congrFun (congrFun (congrArg (fun z : RealSym2 => z.val.val) hsame) 0) 0
  have h01 := congrFun (congrFun (congrArg (fun z : RealSym2 => z.val.val) hsame) 0) 1
  have h11 := congrFun (congrFun (congrArg (fun z : RealSym2 => z.val.val) hsame) 1) 1
  fin_cases m₁ <;> fin_cases m₂ <;> simp [realSym2Rays] at hmne h00 h01 h11 <;> linarith

end RealSymmetricTwoByTwo

end LocalTomography.Examples
