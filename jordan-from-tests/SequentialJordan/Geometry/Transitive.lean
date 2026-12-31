/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import SequentialJordan.Geometry.FibreOrder

/-!
# Automorphisms reach every interior element

For every interior `x` some order automorphism of the setting sends the unit to `x`.
-/

@[expose] public section

universe uOct
noncomputable section
open Filter Topology Sequential Sequential.Reconstruction
namespace InfiniteReduction
attribute [local instance] ordered scaled
variable {V : Type uOct} [OrderUnitSpace V] {S : Base V}
local notation "U" => orderUnit V
local notation "E" => orderEffect
open Base
variable {a b c d x y z p q e f w : V} {r s t : ℝ}
structure Auto (S : Base V) extends Iso V where
  central : ∀ z, S.Central z → ∀ x, S.L z (f x) = f (S.L z x)

namespace Auto
variable (G : Auto S)
def inv : Auto S where
  toIso := G.toIso.inv
  central z hz x := by
    change S.L z (G.g x) = G.g (S.L z x)
    rw [← G.fg x] -- avoid substituting into both sides below
    rw [G.gf,G.central z hz, G.gf]
def mul (D : Auto S) : Auto S where
  toIso := G.toIso.mul D.toIso
  central z hz x := by change S.L z (G.f (D.f x)) = _; rw [G.central z hz,D.central z hz]; rfl
def scale (S : Base V) (hs : 0 < s) : Auto S where
  toIso := Iso.scale s hs
  central z _ x := map_smul (S.L z) s x
end Auto

namespace Law
variable (H : Law S)
include H
lemma axis (hp : S.Sharp p) (hs : 1 ≤ s) :
    ∃ G : Auto S, G.f p = s • p ∧ G.f (U-p) = U-p ∧ G.f = S.T p s := by
  obtain ⟨F,a,b,c,_⟩ := H.axisIso hp hs
  refine ⟨⟨F,fun z hz x => ?_⟩,a,b,c⟩
  rw [c]
  change S.L z (s • S.L _ x) = s • S.L _ _
  rw [map_smul,hz.commute (Base.axisE hp.1 hs)]

lemma reciprocal (hx : E x) (ht : 0 < t) (tu : t • U ≤ x) :
    ∃ y, E y ∧ S.Comm x y ∧ S.L x y = t • U := by
  have t1 : t ≤ 1 := H.ucmp.mp (by rw [one_smul]; exact tu.trans hx.2)
  let b := U-x
  have hb : E b := Support.compl hx
  have et := OrderUnitSpace.isEffect_smul_unit (V := V) ht.le t1
  let g (y : V) := t • U + S.L b y
  have gm : Monotone g := fun _ _ i => add_le_add le_rfl (S.mono hb i)
  have ge (y : V) (hy : E y) : E (g y) := by
    refine ⟨add_nonneg et.1 (S.pos hb hy.1),(add_le_add tu (S.left hb hy)).trans_eq ?_⟩
    exact add_sub_cancel _ _
  let v (n : ℕ) := g^[n] 0
  have z : v 0 = 0 := rfl
  have step (n : ℕ) : v (n+1) = g (v n) := Function.iterate_succ_apply' _ _ _
  have ve (n : ℕ) : E (v n) := by
    induction n with
    | zero => exact OrderUnitSpace.isEffect_zero
    | succ n ih => rw [step]; exact ge _ ih
  have up (n : ℕ) : v n ≤ v (n+1) := by
    induction n with
    | zero => exact (ve 1).1
    | succ n ih =>
      rw [step (n+1)]
      conv_lhs => rw [step n]
      exact gm ih
  have bc (n : ℕ) : S.Comm b (v n) := by
    induction n with
    | zero =>
      rw [z]
      exact (map_zero _).trans (S.rules.S4 hb OrderUnitSpace.isEffect_zero (map_zero _)).symm
    | succ n ih =>
      rw [step]
      exact S.addComm hb et (S.EL hb (ve n)) (ge _ (ve n)) (S.realCentral H.cc ht t1 hb)
        (S.rules.commuteMul hb hb (ve n) rfl ih ih)
  obtain ⟨y,hy,lb,gl⟩ := H.sc v ve up
  have cy := S.commSup H.cc ve up ⟨hy,lb,gl⟩ hb bc
  have cx {a} (ha : E a) (i : S.Comm b a) : S.Comm x a := by
    have h := S.rules.S6c ha hb (Eq.symm i)
    unfold b at h
    rw [sub_sub_cancel] at h
    exact Eq.symm h
  have dif {a} (ha : E a) (i : S.Comm b a) : t • U - S.L x a = g a - a := by
    have k := S.rules.split ha hx
    rw [← show S.L x a = _ from cx ha i,← show S.L b a = _ from i] at k
    unfold g
    conv_rhs => rhs; rw [← k]
    abel
  refine ⟨_,hy,cx hy cy,le_antisymm ?_ ?_⟩
  · rw [← sub_nonneg,dif hy cy,sub_nonneg]
    apply gl _ (ge y hy)
    intro n
    cases n with
    | zero => exact (ge y hy).1
    | succ n => rw [step]; exact gm (lb _)
  have approx (n : ℕ) : g (v n)-v n ≤ (1-t)^n • (t • U) := by
    induction n with
    | zero => simp [g,z]
    | succ n ih =>
      rw [← dif (ve n) (bc n)] at ih
      have k := S.mono hb ih
      rw [dif (ve n) (bc n),map_sub,map_smul,map_smul,S.unit hb] at k
      rw [step]
      unfold g at *
      rw [add_sub_add_left_eq_sub,pow_succ,mul_smul,smul_comm (1-t)]
      apply k.trans
      apply smul_le_smul_of_nonneg_left _ (pow_nonneg (sub_nonneg.mpr t1) _)
      apply smul_le_smul_of_nonneg_left _ ht.le
      rw [sub_smul,one_smul]
      exact sub_le_sub_left tu U
  have lim : Tendsto (fun n : ℕ => (1-t)^n • (t • U)) atTop (𝓝 (0:V)) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr t1)
      (by linarith : 1-t < 1)).smul_const (t • U)
  rw [← sub_nonpos]
  exact S.leftLimit lim (.of_forall fun n => (sub_le_sub_left (S.mono hx (lb n)) _).trans
    (by rw [dif (ve n) (bc n)]; exact approx n))

lemma trans (hx : Inside x) : ∃ G : Auto S, G.f U = x := by
  obtain ⟨t,ht,l⟩ := hx
  obtain ⟨s,hs,i⟩ := unitIn.dominates x
  have he : E (s • x) := ⟨smul_nonneg hs.le ((smul_nonneg ht.le OrderUnitSpace.ousUnit_nonneg).trans l),i⟩
  have lo := smul_le_smul_of_nonneg_left l hs.le
  rw [smul_smul] at lo
  have h := mul_pos hs ht
  obtain ⟨y,hy,c,j⟩ := H.reciprocal he h lo
  have r := S.realCentral H.cc h (H.ucmp.mp (by rw [one_smul]; exact lo.trans i))
  let G : Auto S := {
    f := S.L (s • x)
    g := (s*t)⁻¹ • S.L y
    fg := by
      intro a
      change S.L _ ((s*t)⁻¹ • S.L y a) = a
      rw [map_smul,S.comp he hy c,j,S.scalar r,inv_smul_smul₀ h.ne']
    gf := by
      intro a
      change (s*t)⁻¹ • S.L y (S.L _ a) = _
      rw [S.comp hy he (Eq.symm c),← show S.L (s • x) y = _ from c,j,S.scalar r,inv_smul_smul₀ h.ne']
    mono := S.mono he
    back := fun _ _ e => smul_le_smul_of_nonneg_left (S.mono hy e) (inv_pos.mpr h).le
    central := fun _ hz => hz.commute he }
  refine ⟨(Auto.scale S (inv_pos.mpr hs)).mul G,?_⟩
  change s⁻¹ • S.L (s • x) U = x
  rw [S.unit he,inv_smul_smul₀ hs.ne']
end Law
end InfiniteReduction
end
