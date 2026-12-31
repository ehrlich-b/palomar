/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import SequentialJordan.Jordan.Conditions

/-!
# The Jordan product

For sharp `p`, multiplication by `p` is `½(1 + L p − L p′)`. Binary digits extend it to effects, and
linearity to the whole space. The identity on sharp effects makes it commutative.
-/

@[expose] public section

universe uOct

open Filter Topology Sequential Sequential.Reconstruction
noncomputable section
namespace RedC
attribute [local instance] ordered scaled
variable {V : Type uOct} [OrderUnitSpace V]
local notation "U" => orderUnit V
local notation "E" => orderEffect
open Base
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace JP
variable {S : Base V} {a b p q x y d : V} {t : ℝ}

/-! ## Basic bounds -/
lemma Lnorm (ha : E a) (x : V) : ‖S.L a x‖ ≤ ‖x‖ := by
  have h1 := S.mono ha (S.le_norm x)
  rw [map_smul,S.unit ha] at h1
  have h2 := S.mono ha (S.le_norm (-x))
  rw [map_neg,norm_neg,map_smul,S.unit ha] at h2
  have au : ‖x‖ • a ≤ ‖x‖ • U := smul_le_smul_of_nonneg_left ha.2 (norm_nonneg x)
  exact (S.order_norm _ _ (norm_nonneg x)).mpr ⟨neg_le.mp (h2.trans au),h1.trans au⟩

lemma Ts_apply (p x : V) : Ts S p x = (2:ℝ)⁻¹ • (x + S.L p x - S.L (U-p) x) := rfl

lemma Ts_bound (hp : E p) (x : V) : ‖Ts S p x‖ ≤ 2*‖x‖ := by
  rw [Ts_apply,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
  have h1 := Lnorm (S := S) hp x
  have h2 := Lnorm (S := S) (SupportC.compl hp) x
  have h3 := norm_sub_le (x + S.L p x) (S.L (U-p) x)
  have h4 := norm_add_le x (S.L p x)
  linarith [norm_nonneg x]

lemma Ts_unit (hp : E p) : Ts S p U = p := by
  rw [Ts_apply,S.unit hp,S.unit (SupportC.compl hp)]
  module

lemma Ts_symm (I : Identity S.Sharp S.L) (hp : S.Sharp p) (hq : S.Sharp q) :
    Ts S p q = Ts S q p := by
  have h := I p q hp hq
  have e1 : S.L (U-p) q = (U-p) - S.L (U-p) (U-q) := by
    rw [map_sub,S.unit (S.co hp).1]
    abel
  have e2 : S.L (U-q) p = (U-q) - S.L (U-q) (U-p) := by
    rw [map_sub,S.unit (S.co hq).1]
    abel
  have a1 : q + S.L p q - ((U-p) - S.L (U-p) (U-q)) =
      (q - (U-p)) + (S.L p q + S.L (U-p) (U-q)) := by abel
  have a2 : p + S.L q p - ((U-q) - S.L (U-q) (U-p)) =
      (p - (U-q)) + (S.L q p + S.L (U-q) (U-p)) := by abel
  rw [Ts_apply,Ts_apply,e1,e2,a1,a2,h]
  congr 2
  abel

/-! ## Binary digits -/
abbrev Digits (S : Base V) : Prop :=
  ∀ a, E a → ∃ d y, S.Sharp d ∧ E y ∧ a = (2:ℝ)⁻¹ • (d+y)

lemma digit (sc : SupportC.SeqComplete U) (cc : S.ClosedComm) (ha : E a) :
    ∃ d y, S.Sharp d ∧ E y ∧ a = (2:ℝ)⁻¹ • (d+y) := by
  have ht : (0:ℝ) < 2⁻¹ := by norm_num
  have hb : E ((2:ℝ)⁻¹ • U) := OrderUnitSpace.isEffect_smul_unit ht.le (by norm_num)
  have k := S.realCentral cc ht (by norm_num : (2:ℝ)⁻¹ ≤ 1) ha
  obtain ⟨x,y,hx,hy,xa,eq,k0,m⟩ := S.signSplit sc cc ha hb k
  obtain ⟨d,hd,xd,dy,l,n⟩ := S.supportSplit sc cc hx hy k0
  have l1 : S.L d ((2:ℝ)⁻¹ • U) ≤ S.L d a := by
    rw [← sub_nonneg,← map_sub,eq,map_sub,dy,sub_zero]
    exact S.pos hd.1 hx.1
  have l2 : S.L (U-d) a ≤ S.L (U-d) ((2:ℝ)⁻¹ • U) := by
    rw [← sub_nonpos,← map_sub,eq,map_sub,S.orth (S.co hd) hx (by rwa [sub_sub_cancel]),zero_sub]
    exact neg_nonpos.mpr (S.pos (S.co hd).1 hy.1)
  rw [map_smul,S.unit hd.1] at l1
  rw [map_smul,S.unit (S.co hd).1] at l2
  have c : S.Comm a d := n a ha (m a ha rfl k)
  have e : a = S.L d a + S.L (U-d) a := (S.split_iff hd ha).mpr c
  have id : (2:ℝ) • a - d = (2:ℝ) • (S.L d a - (2:ℝ)⁻¹ • d) + (2:ℝ) • S.L (U-d) a := by
    have i : (2:ℝ) • a - d = (2:ℝ) • (S.L d a + S.L (U-d) a) - d := by rw [← e]
    rw [i]
    module
  refine ⟨d,(2:ℝ) • a - d,hd,⟨?_,?_⟩,by module⟩
  · rw [id]
    exact add_nonneg (smul_nonneg (by norm_num) (sub_nonneg.mpr l1))
      (smul_nonneg (by norm_num) (S.pos (S.co hd).1 ha.1))
  · have u1 : S.L d a ≤ d := S.left hd.1 ha
    rw [id,← sub_nonneg]
    have id2 : U - ((2:ℝ) • (S.L d a - (2:ℝ)⁻¹ • d) + (2:ℝ) • S.L (U-d) a) =
        (2:ℝ) • (d - S.L d a) + (2:ℝ) • ((2:ℝ)⁻¹ • (U-d) - S.L (U-d) a) := by module
    rw [id2]
    exact add_nonneg (smul_nonneg (by norm_num) (sub_nonneg.mpr u1))
      (smul_nonneg (by norm_num) (sub_nonneg.mpr l2))

lemma zeroSharp : S.Sharp (0:V) := ⟨OrderUnitSpace.isEffect_zero,map_zero _⟩

open Classical in
def step (S : Base V) (a : V) : V × V :=
  if h : ∃ d y, S.Sharp d ∧ E y ∧ a = (2:ℝ)⁻¹ • (d+y) then (h.choose,h.choose_spec.choose)
  else (0,0)

lemma stepSharp (a : V) : S.Sharp (step S a).1 := by
  unfold step
  split_ifs with h
  · exact h.choose_spec.choose_spec.1
  · exact zeroSharp

lemma stepSpec (h : ∃ d y, S.Sharp d ∧ E y ∧ a = (2:ℝ)⁻¹ • (d+y)) :
    E (step S a).2 ∧ a = (2:ℝ)⁻¹ • ((step S a).1 + (step S a).2) := by
  unfold step
  rw [dite_eq_left h]
  exact h.choose_spec.choose_spec.2

def rem (S : Base V) (a : V) : ℕ → V
  | 0 => a
  | n+1 => (step S (rem S a n)).2
def dig (S : Base V) (a : V) (n : ℕ) : V := (step S (rem S a n)).1

lemma remE (D : Digits S) (ha : E a) : ∀ n, E (rem S a n)
  | 0 => ha
  | n+1 => (stepSpec (D _ (remE D ha n))).1
lemma remEq (D : Digits S) (ha : E a) (n : ℕ) :
    rem S a n = (2:ℝ)⁻¹ • (dig S a n + rem S a (n+1)) := (stepSpec (D _ (remE D ha n))).2
lemma digSharp (a : V) (n : ℕ) : S.Sharp (dig S a n) := stepSharp _

lemma partial_eq (D : Digits S) (ha : E a) (n : ℕ) :
    (∑ i ∈ Finset.range n, (2:ℝ)⁻¹^(i+1) • dig S a i) + (2:ℝ)⁻¹^n • rem S a n = a := by
  induction n with
  | zero => simp [rem]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    conv_rhs => rw [← ih,remEq D ha n]
    module

lemma partial_tendsto (D : Digits S) (ha : E a) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, (2:ℝ)⁻¹^(i+1) • dig S a i) atTop (𝓝 a) := by
  have h0 : Tendsto (fun n => (2:ℝ)⁻¹^n • rem S a n) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => (2:ℝ)⁻¹^n)
    · intro n
      rw [norm_smul,Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (S.nle (remE D ha n))
    · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h1 : Tendsto (fun n => a - (2:ℝ)⁻¹^n • rem S a n) atTop (𝓝 (a - 0)) :=
    tendsto_const_nhds.sub h0
  rw [sub_zero] at h1
  refine h1.congr fun n => ?_
  exact sub_eq_of_eq_add (partial_eq D ha n).symm

lemma digSummable (a : V) : Summable (fun k => (2:ℝ)⁻¹^(k+1) • dig S a k) := by
  have := S.complete
  refine Summable.of_norm_bounded (g := fun k => (2:ℝ)⁻¹^k)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) fun k => ?_
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  calc (2:ℝ)⁻¹^(k+1) * ‖dig S a k‖ ≤ (2:ℝ)⁻¹^(k+1) * 1 :=
        mul_le_mul_of_nonneg_left (S.nle (digSharp a k).1) (by positivity)
    _ ≤ (2:ℝ)⁻¹^k := by
        rw [mul_one,pow_succ]
        exact mul_le_of_le_one_right (by positivity) (by norm_num)

lemma digHasSum (D : Digits S) (ha : E a) :
    HasSum (fun k => (2:ℝ)⁻¹^(k+1) • dig S a k) a := by
  have s := digSummable (S := S) a
  have h := s.hasSum.tendsto_sum_nat
  have h2 := tendsto_nhds_unique h (partial_tendsto D ha)
  have hs := s.hasSum
  rwa [h2] at hs

/-! ## Multiplication by an effect, as a sum over its digits -/
lemma TeTermBound (a y : V) (k : ℕ) :
    ‖(2:ℝ)⁻¹^(k+1) • Ts S (dig S a k) y‖ ≤ (2:ℝ)⁻¹^k * ‖y‖ := by
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  calc (2:ℝ)⁻¹^(k+1) * ‖Ts S (dig S a k) y‖ ≤ (2:ℝ)⁻¹^(k+1) * (2*‖y‖) :=
        mul_le_mul_of_nonneg_left (Ts_bound (digSharp a k).1 y) (by positivity)
    _ = (2:ℝ)⁻¹^k * ‖y‖ := by
        rw [pow_succ]
        ring

lemma TeSummable (a y : V) : Summable (fun k => (2:ℝ)⁻¹^(k+1) • Ts S (dig S a k) y) := by
  have := S.complete
  exact Summable.of_norm_bounded (g := fun k => (2:ℝ)⁻¹^k * ‖y‖)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right ‖y‖) (TeTermBound a y)

def Te (S : Base V) (a : V) : V →ₗ[ℝ] V where
  toFun y := ∑' k, (2:ℝ)⁻¹^(k+1) • Ts S (dig S a k) y
  map_add' y z := by
    have e : ∀ k, (2:ℝ)⁻¹^(k+1) • Ts S (dig S a k) (y+z) =
        (2:ℝ)⁻¹^(k+1) • Ts S (dig S a k) y + (2:ℝ)⁻¹^(k+1) • Ts S (dig S a k) z :=
      fun k => by rw [map_add,smul_add]
    simp only [e]
    exact ((TeSummable a y).hasSum.add (TeSummable a z).hasSum).tsum_eq
  map_smul' t y := by
    have e : ∀ k, (2:ℝ)⁻¹^(k+1) • Ts S (dig S a k) (t • y) =
        t • ((2:ℝ)⁻¹^(k+1) • Ts S (dig S a k) y) :=
      fun k => by rw [map_smul,smul_comm]
    simp only [e,RingHom.id_apply]
    exact ((TeSummable a y).hasSum.const_smul t).tsum_eq

lemma Te_apply (a y : V) : Te S a y = ∑' k, (2:ℝ)⁻¹^(k+1) • Ts S (dig S a k) y := rfl

lemma Te_norm (a y : V) : ‖Te S a y‖ ≤ 2*‖y‖ := by
  have h := tsum_of_norm_bounded
    ((hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)).mul_right ‖y‖)
    (TeTermBound (S := S) a y)
  rw [Te_apply]
  calc _ ≤ (1 - (2:ℝ)⁻¹)⁻¹ * ‖y‖ := h
    _ = 2*‖y‖ := by norm_num

structure Hyp (S : Base V) : Prop where
  D : Digits S
  I : Identity S.Sharp S.L

lemma Te_sharp (H : Hyp S) (ha : E a) (hq : S.Sharp q) : Te S a q = Ts S q a := by
  let φ : V →L[ℝ] V := (Ts S q).mkContinuous 2 (Ts_bound hq.1)
  have h := φ.hasSum (digHasSum H.D ha)
  have e : ∀ k, φ ((2:ℝ)⁻¹^(k+1) • dig S a k) = (2:ℝ)⁻¹^(k+1) • Ts S (dig S a k) q := fun k => by
    rw [map_smul]
    show (2:ℝ)⁻¹^(k+1) • Ts S q (dig S a k) = _
    rw [Ts_symm H.I hq (digSharp a k)]
  simp only [e] at h
  exact h.tsum_eq

/-! ## A bounded operator is fixed by its values on sharps -/
lemma dense (D : Digits S) (F : V →ₗ[ℝ] V) (K : ℝ) (bd : ∀ a, E a → ‖F a‖ ≤ K)
    (hz : ∀ q, S.Sharp q → F q = 0) (v : V) : F v = 0 := by
  have key : ∀ n : ℕ, ∀ a, E a → ‖F a‖ ≤ (2:ℝ)⁻¹^n * K := by
    intro n
    induction n with
    | zero =>
      intro a ha
      simpa using bd a ha
    | succ n ih =>
      intro a ha
      obtain ⟨d,y,hd,hy,e⟩ := D a ha
      rw [e,map_smul,map_add,hz d hd,zero_add,norm_smul,
        Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹),pow_succ]
      calc (2:ℝ)⁻¹ * ‖F y‖ ≤ (2:ℝ)⁻¹ * ((2:ℝ)⁻¹^n * K) :=
            mul_le_mul_of_nonneg_left (ih y hy) (by norm_num)
        _ = (2:ℝ)⁻¹^n * (2:ℝ)⁻¹ * K := by ring
  have zero : ∀ a, E a → F a = 0 := by
    intro a ha
    have t : Tendsto (fun n : ℕ => (2:ℝ)⁻¹^n * K) atTop (𝓝 (0*K)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const K
    rw [zero_mul] at t
    exact norm_le_zero_iff.mp (ge_of_tendsto' t fun n => key n a ha)
  simpa using Base.extE (A := F) (B := 0) (fun x hx => by simpa using zero x hx) v

lemma uniq (D : Digits S) (F G : V →ₗ[ℝ] V) (K K' : ℝ) (bF : ∀ a, E a → ‖F a‖ ≤ K)
    (bG : ∀ a, E a → ‖G a‖ ≤ K') (h : ∀ q, S.Sharp q → F q = G q) : F = G := by
  ext v
  have k := dense D (F - G) (K+K') (fun a ha => by
    rw [LinearMap.sub_apply]
    exact (norm_sub_le _ _).trans (add_le_add (bF a ha) (bG a ha)))
    (fun q hq => by rw [LinearMap.sub_apply,h q hq,sub_self]) v
  rwa [LinearMap.sub_apply,sub_eq_zero] at k

/-! ## Multiplication by any element -/
def eff (x : V) : V := (2*(‖x‖+1))⁻¹ • (x + (‖x‖+1) • U)

lemma effE (S : Base V) (x : V) : E (eff x) := by
  unfold eff
  have h1 : x ≤ ‖x‖ • U := S.le_norm x
  have h2 : -x ≤ ‖x‖ • U := by simpa using S.le_norm (-x)
  refine ⟨smul_nonneg (by positivity) ?_,?_⟩
  · have i : x + (‖x‖+1) • U = (‖x‖ • U - -x) + U := by module
    rw [i]
    exact add_nonneg (sub_nonneg.mpr h2) OrderUnitSpace.ousUnit_nonneg
  · have k : x + (‖x‖+1) • U ≤ (2*(‖x‖+1)) • U := by
      rw [← sub_nonneg]
      have i : (2*(‖x‖+1)) • U - (x + (‖x‖+1) • U) = (‖x‖ • U - x) + U := by module
      rw [i]
      exact add_nonneg (sub_nonneg.mpr h1) OrderUnitSpace.ousUnit_nonneg
    have m := smul_le_smul_of_nonneg_left k (inv_pos.mpr (by positivity : (0:ℝ) < 2*(‖x‖+1))).le
    rwa [inv_smul_smul₀ (by positivity : (2*(‖x‖+1)) ≠ 0)] at m

def Tg (S : Base V) (x : V) : V →ₗ[ℝ] V :=
  (2*(‖x‖+1)) • Te S (eff x) - (‖x‖+1) • LinearMap.id

lemma Tg_apply (x y : V) : Tg S x y = (2*(‖x‖+1)) • Te S (eff x) y - (‖x‖+1) • y := rfl

lemma Tg_sharp_arg (H : Hyp S) (hq : S.Sharp q) (x : V) : Tg S x q = Ts S q x := by
  rw [Tg_apply,Te_sharp H (effE S x) hq]
  unfold eff
  rw [map_smul,map_add,map_smul,Ts_unit hq.1,
    smul_inv_smul₀ (by positivity : (2*(‖x‖+1)) ≠ 0),add_sub_cancel_right]

lemma Tg_bound (x y : V) : ‖Tg S x y‖ ≤ 5*(‖x‖+1)*‖y‖ := by
  have h1 := norm_sub_le ((2*(‖x‖+1)) • Te S (eff x) y) ((‖x‖+1) • y)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 2*(‖x‖+1)),
    Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ ‖x‖+1)] at h1
  have h3 : 2*(‖x‖+1)*‖Te S (eff x) y‖ ≤ 2*(‖x‖+1)*(2*‖y‖) :=
    mul_le_mul_of_nonneg_left (Te_norm (S := S) (eff x) y) (by positivity)
  rw [Tg_apply]
  calc _ ≤ 2*(‖x‖+1)*‖Te S (eff x) y‖ + (‖x‖+1)*‖y‖ := h1
    _ ≤ 2*(‖x‖+1)*(2*‖y‖) + (‖x‖+1)*‖y‖ := by linarith
    _ = 5*(‖x‖+1)*‖y‖ := by ring

lemma TgB (x : V) : ∀ a, E a → ‖Tg S x a‖ ≤ 5*(‖x‖+1) := fun a ha =>
  (Tg_bound x a).trans (mul_le_of_le_one_right (by positivity) (S.nle ha))

lemma TsB (hp : E p) : ∀ a, E a → ‖Ts S p a‖ ≤ 2 := fun a ha =>
  (Ts_bound hp a).trans (mul_le_of_le_one_right (by norm_num) (S.nle ha))

lemma Tg_add (H : Hyp S) (x x' : V) : Tg S (x+x') = Tg S x + Tg S x' :=
  uniq H.D _ _ _ (5*(‖x‖+1) + 5*(‖x'‖+1)) (TgB _)
    (fun a ha => by
      rw [LinearMap.add_apply]
      exact (norm_add_le _ _).trans (add_le_add (TgB x a ha) (TgB x' a ha)))
    fun q hq => by
      rw [LinearMap.add_apply,Tg_sharp_arg H hq,Tg_sharp_arg H hq,Tg_sharp_arg H hq,map_add]

lemma Tg_smul (H : Hyp S) (t : ℝ) (x : V) : Tg S (t • x) = t • Tg S x :=
  uniq H.D _ _ _ (‖t‖ * (5*(‖x‖+1))) (TgB _)
    (fun a ha => by
      rw [LinearMap.smul_apply,norm_smul]
      exact mul_le_mul_of_nonneg_left (TgB x a ha) (norm_nonneg t))
    fun q hq => by
      rw [LinearMap.smul_apply,Tg_sharp_arg H hq,Tg_sharp_arg H hq,map_smul]

lemma Tg_of_sharp (H : Hyp S) (hp : S.Sharp p) : Tg S p = Ts S p :=
  uniq H.D _ _ _ 2 (TgB _) (TsB hp.1) fun q hq => by
    rw [Tg_sharp_arg H hq,Ts_symm H.I hq hp]

lemma Tg_unit (H : Hyp S) : Tg S U = LinearMap.id :=
  uniq H.D _ _ _ 1 (TgB _) (fun a ha => S.nle ha) fun q hq => by
    rw [Tg_sharp_arg H hq,Ts_unit hq.1]
    rfl

def Tflip (H : Hyp S) (x : V) : V →ₗ[ℝ] V where
  toFun y := Tg S y x
  map_add' y z := by
    rw [Tg_add H]
    rfl
  map_smul' t y := by
    rw [Tg_smul H]
    rfl

lemma Tg_comm (H : Hyp S) (x y : V) : Tg S x y = Tg S y x := by
  have k := uniq H.D (Tg S x) (Tflip H x) _ (10*‖x‖) (TgB x)
    (fun a ha => by
      show ‖Tg S a x‖ ≤ 10*‖x‖
      have b := Tg_bound (S := S) a x
      nlinarith [norm_nonneg x,S.nle ha,norm_nonneg a])
    fun q hq => by
      show Tg S x q = Tg S q x
      rw [Tg_sharp_arg H hq,Tg_of_sharp H hq]
  exact LinearMap.congr_fun k y

lemma Tg_crude (H : Hyp S) (x y : V) : ‖Tg S x y‖ ≤ 10*‖x‖*‖y‖ := by
  by_cases hx : x = 0
  · have z : Tg S (0:V) = 0 := by simpa using Tg_smul H (0:ℝ) (0:V)
    rw [hx,z]
    simp
  · have n0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have key : Tg S x y = ‖x‖ • Tg S (‖x‖⁻¹ • x) y := by
      rw [← LinearMap.smul_apply,← Tg_smul H,smul_inv_smul₀ n0.ne']
    have nu : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ n0.ne']
    have b := Tg_bound (S := S) (‖x‖⁻¹ • x) y
    rw [nu] at b
    rw [key,norm_smul,norm_norm]
    calc ‖x‖ * ‖Tg S (‖x‖⁻¹ • x) y‖ ≤ ‖x‖ * (5*(1+1)*‖y‖) := mul_le_mul_of_nonneg_left b n0.le
      _ = 10*‖x‖*‖y‖ := by ring

/-- The product. -/
def mul (H : Hyp S) : V →ₗ[ℝ] V →ₗ[ℝ] V :=
  LinearMap.mk₂ ℝ (fun x y => Tg S x y)
    (fun x x' y => by
      rw [Tg_add H]
      rfl)
    (fun t x y => by
      rw [Tg_smul H]
      rfl)
    (fun x y y' => map_add _ _ _)
    (fun t x y => map_smul _ _ _)

lemma mul_apply (H : Hyp S) (x y : V) : mul H x y = Tg S x y := rfl

/-- A bilinear, commutative, unital, jointly bounded product that is `Ts S p`
on every sharp `p`. Inputs: binary digits of effects and the identity on sharps. -/
theorem productA (H : Hyp S) : ∃ m : V →ₗ[ℝ] V →ₗ[ℝ] V,
    (∀ a b, m a b = m b a) ∧ (∀ a, m U a = a) ∧ (∀ a b, ‖m a b‖ ≤ 10*‖a‖*‖b‖) ∧
    ∀ p, S.Sharp p → ∀ x, m p x = Ts S p x :=
  ⟨mul H,Tg_comm H,fun a => by rw [mul_apply,Tg_unit H]; rfl,Tg_crude H,
    fun p hp x => by rw [mul_apply,Tg_of_sharp H hp]⟩

theorem hyp_of_setting (S : Setting V) (I : Identity S.Sharp S.L) : Hyp S.toBase :=
  ⟨fun a ha => digit S.SC S.CC ha,I⟩

end JP
end RedC
end
