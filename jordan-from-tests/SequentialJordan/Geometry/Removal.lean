/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import SequentialJordan.Geometry.Motion

/-!
# Subtracting a common part

`Triples V` says that for each `t > 0` three positive elements with sum 1 can each have norm above `1 - t`.
In that case a common part can be subtracted from two incomparable interior elements so that both stay
interior and their sum becomes small in some direction (`remove`).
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
def Triples (V : Type uOct) [OrderUnitSpace V] := ∀ t : ℝ, 0 < t →
  ∃ a b c : V, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b+c = orderUnit V ∧
    1-t < ‖a‖ ∧ 1-t < ‖b‖ ∧ 1-t < ‖c‖

def Cross (x y : V) := ¬ x ≤ y ∧ ¬ y ≤ x

namespace Geometry
variable (H : Geometry V)
include H
lemma scalars (e : x = t • U) : M x = t ∧ m x = t := by
  have u := (H.upper _ _).mp e.le
  have v := (H.lower _ _).mp e.ge
  exact ⟨le_antisymm u (v.trans (H.gap _)),le_antisymm ((H.gap _).trans u) v⟩

lemma almostSharp (hx : E x) (ht : t < 1/2) (u : 1-t < ‖x‖) (v : 1-t < ‖U-x‖) :
    ∃ p, Edge p ∧ ‖x-p‖ ≤ 2*t := by
  have m0 : 0 ≤ m x := (H.lower x 0).mp (by rw [zero_smul]; exact hx.1)
  have m1 : M x ≤ 1 := (H.upper x 1).mp (by rw [one_smul]; exact hx.2)
  rw [← H.posM hx.1] at u
  have r : m x < t := by
    have k := H.norm_le (Support.compl hx).1 (by linarith [H.gap x] : 0 ≤ 1-m x)
      (by rw [sub_smul,one_smul]; exact sub_le_sub_left (H.lo x) U)
    linarith
  have n : ¬ Scalar x := by
    rintro ⟨s,e⟩
    obtain ⟨i,j⟩ := H.scalars e
    linarith
  obtain ⟨p,hp,e⟩ := H.spectral n
  refine ⟨p,hp,?_⟩
  rw [show x-p = (M x-1) • p + m x • (U-p) by
    conv_lhs => rw [e]
    module]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,hp.norm,hp.co.norm,Real.norm_of_nonneg m0,Real.norm_eq_abs,
    abs_of_nonpos (by linarith : M x-1 ≤ 0)]
  linarith

lemma align (hp : Edge p) (hx : E x) (ht : 0 < t) (h : t < 1/2)
    (u : 1-t < ‖x‖) (v : 1-t < ‖U-x‖) :
    ∃ F : Iso V, (1-t) • U ≤ F.f U ∧ ‖F.f x-p‖ ≤ 5*t ∧ ‖F.f (U-x)-(U-p)‖ ≤ 6*t := by
  obtain ⟨q,hq,i⟩ := H.almostSharp hx h u v
  obtain ⟨F,j,k⟩ := H.transport hq hp ht
  have a := nearNorm j
  rw [H.unorm] at a
  have m := (F.estimateNorm H (x-q)).trans (mul_le_mul i a (norm_nonneg _) (by positivity))
  rw [map_sub] at m
  have b := norm_sub_le_norm_sub_add_norm_sub (F.f x) (F.f q) p
  have l : ‖F.f x-p‖ ≤ 5*t := by nlinarith
  refine ⟨F,?_,l,?_⟩
  · rw [sub_smul,one_smul]; exact (H.near j.le).1
  rw [map_sub,sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans (by linarith)

lemma rotatedTriple (tr : Triples V) (hp : Edge p) (ht : 0 < t) (h : t < 1/2)
    {α : ℝ} (a0 : 0 ≤ α) (a1 : α ≤ 1) :
    ∃ a b c, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ (1/2:ℝ) • U ≤ a+b+c ∧
      ‖a+α • c-p‖ ≤ 6*t ∧ ‖b+(1-α) • c-(U-p)‖ ≤ 6*t ∧ 1-2*t < ‖c‖ := by
  obtain ⟨a,b,c,ha,hb,hc,e,i,j,k⟩ := tr t ht
  let z := a + α • c
  have l : a ≤ z := le_add_of_nonneg_right (smul_nonneg a0 hc)
  have r : U-z = b + (1-α) • c := by rw [← e]; unfold z; module
  have m : b ≤ U-z := by rw [r]; exact le_add_of_nonneg_right (smul_nonneg (sub_nonneg.mpr a1) hc)
  have ez : E z := ⟨ha.trans l,sub_nonneg.mp (hb.trans m)⟩
  obtain ⟨F,v,g,w⟩ := H.align hp ez ht h (i.trans_le (H.nmono ha l)) (j.trans_le (H.nmono hb m))
  unfold z at g
  rw [map_add,map_smul] at g
  rw [r,map_add,map_smul] at w
  refine ⟨F.f a,F.f b,F.f c,F.pos ha,F.pos hb,F.pos hc,?_,by linarith,w,?_⟩
  · rw [← map_add,← map_add,e]
    exact (smul_smaller OrderUnitSpace.ousUnit_nonneg (by linarith)).trans v
  have d := F.back v
  rw [map_smul,F.gf] at d
  have m' := smul_le_smul_of_nonneg_left (H.le_norm (F.f c)) (by linarith : 0 ≤ 1-t)
  have bound := F.back m'
  rw [map_smul,map_smul,map_smul,F.gf,smul_comm] at bound
  have y := bound.trans (smul_le_smul_of_nonneg_left d (norm_nonneg (F.f c)))
  have q := H.norm_le (smul_nonneg (by linarith : 0 ≤ 1-t) hc) (norm_nonneg _) y
  rw [norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ 1-t)] at q
  nlinarith

omit H in
lemma margin (S : Geometry V) (ha : 0 ≤ a) (hb : 0 ≤ b) (_hc : 0 ≤ c)
    (low : (1/2:ℝ) • U ≤ a+b+c) {α A B : ℝ}
    (i : ‖a+α • c-p‖ ≤ 6*t) (j : ‖b+(1-α) • c-(U-p)‖ ≤ 6*t)
    (ht : 0 < t) (a0 : 32*t ≤ A) (b0 : 32*t ≤ B) (a1 : A ≤ 1) (b1 : B ≤ 1)
    (e : A*α+B*(1-α) = 1/2) :
    Inside (A • p+B • (U-p)-(1/2-32*t) • c) := by
  have u := smul_le_smul_of_nonneg_left (S.near i).2 (by linarith : 0 ≤ A)
  have v := smul_le_smul_of_nonneg_left (S.near j).2 (by linarith : 0 ≤ B)
  have w := add_le_add u v
  rw [show A • (a+α • c)+B • (b+(1-α) • c) = A • a+B • b+(A*α+B*(1-α)) • c by module,
    e] at w
  have y := (smul_le_smul_of_nonneg_left low (by positivity : 0 ≤ 32*t)).trans
    (by rw [smul_add,smul_add]
        exact add_le_add (add_le_add (smul_smaller ha a0) (smul_smaller hb b0)) le_rfl :
      (32*t) • (a+b+c) ≤ A • a+B • b+(32*t) • c)
  have z := (add_le_add_left y ((1/2-32*t) • c)).trans_eq
    (show A • a+B • b+(32*t) • c + (1/2-32*t) • c = A • a+B • b+(1/2:ℝ) • c by module)
  have l := sub_nonneg.mpr (z.trans w)
  refine ⟨16*t-(A+B)*(6*t),by nlinarith,?_⟩
  rw [← sub_nonneg]
  convert l using 1
  module

lemma splitCross (hx : Inside x) (hy : Inside y) (e : x+y = U) (k : Cross x y) :
    ∃ p, ∃ A B : ℝ, Edge p ∧ 1/2 < A ∧ A < 1 ∧ 0 < B ∧ B < 1/2 ∧
      x = A • p+B • (U-p) ∧ y = (1-A) • p+(1-B) • (U-p) := by
  have yx : y = U-x := (eq_sub_of_add_eq' e)
  have lo : m x < 1/2 := by
    by_contra! l
    have j := (H.lower x _).mpr l
    exact k.2 (yx.trans_le ((sub_le_sub_left j U).trans
      ((show U-(1/2:ℝ) • U = (1/2:ℝ) • U by module).trans_le j)))
  have hi : 1/2 < M x := by
    by_contra! l
    have j := (H.upper x _).mpr l
    exact k.1 (j.trans ((show (1/2:ℝ) • U = U-(1/2:ℝ) • U by module).trans_le
      ((sub_le_sub_left j U).trans_eq yx.symm)))
  have n : ¬ Scalar x := by
    rintro ⟨s,f⟩
    obtain ⟨u,v⟩ := H.scalars f
    linarith
  obtain ⟨p,hp,w⟩ := H.spectral n
  obtain ⟨r,hr,a⟩ := hx
  obtain ⟨s,hs,b⟩ := hy
  rw [yx,le_sub_comm,← one_smul ℝ U,smul_smul,← sub_smul,H.upper] at b
  refine ⟨p,M x,m x,hp,hi,by linarith,hr.trans_le ((H.lower x _).mp a),lo,w,?_⟩
  conv_lhs => rw [yx,w]
  module

lemma removeUnit (tr : Triples V) (hx : Inside x) (hy : Inside y) (e : x+y = U) (k : Cross x y)
    (hr : 0 < r) : ∃ z : V, 0 ≤ z ∧ Inside (x-z) ∧ Inside (y-z) ∧ ¬ r • U ≤ (x-z)+(y-z) := by
  obtain ⟨p,A,B,hp,al,au,bl,bu,f,g⟩ := H.splitCross hx hy e k
  obtain ⟨t,ht,h⟩ := exists_between
    (lt_min (lt_min bl (sub_pos.mpr au)) (lt_min hr (by norm_num : (0:ℝ) < 1/2)))
  obtain ⟨⟨i,j⟩,l,m⟩ := (show (t < B ∧ t < 1-A) ∧ t < r ∧ t < 1/2 by simpa only [lt_min_iff] using h)
  let α := (1/2-B)/(A-B)
  have ab : 0 < A-B := by linarith
  have a0 : 0 ≤ α := div_nonneg (by linarith) ab.le
  have a1 : α ≤ 1 := (div_le_one ab).mpr (by linarith)
  have av : A*α+B*(1-α)=1/2 := by
    have v : α*(A-B)=1/2-B := div_mul_cancel₀ _ ab.ne'
    linarith
  obtain ⟨a,b,c,ha,hb,hc,low,u,v,w⟩ := H.rotatedTriple tr hp
    (by positivity : 0 < t/128) (by linarith) a0 a1
  have d : 0 < 1/2-32*(t/128) := by linarith
  have mg {A B : ℝ} := margin (A := A) (B := B) H ha hb hc low u v (by positivity)
  refine ⟨(1/2-32*(t/128)) • c,smul_nonneg d.le hc,?_,?_,?_⟩
  · rw [f]; exact mg (by linarith) (by linarith) au.le (by linarith) av
  · rw [g]; exact mg (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  intro h
  rw [sub_add_sub_comm,e,← add_smul,le_sub_comm,show U-r • U = (1-r) • U by module,H.upper,
    H.posM (smul_nonneg (add_nonneg d.le d.le) hc),norm_smul,Real.norm_of_nonneg
    (add_nonneg d.le d.le)] at h
  nlinarith
end Geometry
namespace Geometry
variable (H : Geometry V)
include H

lemma remove (tr : Triples V) (hx : Inside x) (hy : Inside y) (k : Cross x y)
    (hr : 0 < r) : ∃ z : V, 0 ≤ z ∧ Inside (x-z) ∧ Inside (y-z) ∧ ¬ r • U ≤ (x-z)+(y-z) := by
  obtain ⟨F,f⟩ := H.transitive (hx.up (le_add_of_nonneg_right hy.pos))
  have i : Cross (F.g x) (F.g y) := by
    constructor
    · intro h
      exact k.1 (by simpa only [F.fg] using F.mono h)
    · intro h
      exact k.2 (by simpa only [F.fg] using F.mono h)
  have e : F.g x + F.g y = U := by rw [← map_add,← f,F.gf]
  obtain ⟨s,hs,l⟩ := F.inv.inside (unitIn.scale hr)
  obtain ⟨z,hz,a,b,c⟩ := H.removeUnit tr (F.inv.inside hx) (F.inv.inside hy) e i hs
  refine ⟨F.f z,F.pos hz,?_,?_,fun h => c (l.trans ?_)⟩
  · simpa only [Iso.inv,map_sub,F.fg] using F.inside a
  · simpa only [Iso.inv,map_sub,F.fg] using F.inside b
  · simpa only [Iso.inv,map_add,map_sub,F.gf] using F.back h

end Geometry
end InfiniteReduction
end
