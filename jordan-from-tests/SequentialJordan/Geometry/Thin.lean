/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import SequentialJordan.Geometry.PointMaps

/-!
# Thin sharp effects

A sharp effect is thin at a point if near that point every sharp effect below it is 0 or all of it.
Selected ones are thin everywhere.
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
namespace Auto
structure Link (G : Auto S) (a b : V) : Prop where
  left : S.Sharp a
  right : S.Sharp b
  upper : G.f a ≼ᵈ b
  lower : b ≼ᵈ G.f a

variable {G : Auto S}
lemma Link.rev (i : G.Link a b) : G.inv.Link b a := by
  have l := i.lower.map G.back
  have r := i.upper.map G.back
  rw [G.gf] at l r
  exact ⟨i.right,i.left,l,r⟩

lemma link (G : Auto S) (H : Law S) (hp : S.Sharp p) : ∃ d, G.Link p d := by
  obtain ⟨d,h,i,j⟩ := H.image G hp
  exact ⟨d,hp,h,i,j⟩
lemma pre (G : Auto S) (H : Law S) (hp : S.Sharp p) : ∃ d, G.Link d p := by
  obtain ⟨d,h⟩ := G.inv.link H hp
  exact ⟨d,h.rev⟩
lemma Link.cut (i : G.Link a b) (hz : S.Central z) : G.Link (S.L z a) (S.L z b) := by
  have l := i.upper.map (S.mono hz.1.1)
  have r := i.lower.map (S.mono hz.1.1)
  rw [G.central z hz] at l r
  exact ⟨hz.cut i.left,hz.cut i.right,l,r⟩
lemma Link.mono (i : G.Link a b) (j : G.Link c d) (l : a ≤ c) : b ≤ d :=
  (i.lower.trans ((dom (G.mono l)).trans j.upper)).absorb j.right i.right.1
lemma bottom (G : Auto S) : G.Link 0 0 := by
  refine ⟨(Central.zero S).1,(Central.zero S).1,dom ?_,dom ?_⟩ <;> rw [map_zero]
lemma top (G : Auto S) : G.Link U U := by
  refine ⟨S.compression_base.one,S.compression_base.one,unitIn.major _,(G.inside unitIn).major _⟩
end Auto

namespace Point
variable (K : Point S) {G : Auto S}

def Le (a b : V) := ∀ᶠ z in K.F, S.L z a ≤ S.L z b
lemma le (h : a ≤ b) : K.Le a b := K.cuts.mono fun _ i => S.mono i.1.1.1 h
variable {K}
lemma Le.trans (h : K.Le a b) (i : K.Le b c) : K.Le a c := (show ∀ᶠ _z in K.F, _ from h).and i |>.mono
  fun _ d => d.1.trans d.2
lemma Le.co (h : K.Le a b) : K.Le (U-b) (U-a) := by
  unfold Le at *
  filter_upwards [h] with z l
  rw [map_sub,map_sub]
  exact sub_le_sub_left l _
lemma Le.push (h : K.Le a c) (i : G.Link a b) (j : G.Link c d) : K.Le b d := by
  unfold Le at *
  filter_upwards [K.cuts,h] with z hz m
  exact (i.cut hz.1).mono (j.cut hz.1) m
lemma Le.pull (h : K.Le b d) (i : G.Link a b) (j : G.Link c d) : K.Le a c :=
  h.push i.rev j.rev

def Thin (K : Point S) (p : V) := ∀ d, S.Sharp d → K.Le d p → K.Le d 0 ∨ K.Le p d
lemma Thin.down (hp : Thin K p) (hx : K.Le x p) : Thin K x := by
  intro d hd l
  exact (hp d hd (l.trans hx)).imp_right hx.trans
lemma Thin.push (h : Thin K a) (H : Law S) (i : G.Link a b) : Thin K b := by
  intro d hd l
  obtain ⟨c,j⟩ := G.pre H hd
  exact (h c j.left (l.pull j i)).imp (fun k => k.push j G.bottom) (fun k => k.push i j)
lemma Thin.other (h : Thin K (U-a)) (H : Law S) (i : G.Link a b) : Thin K (U-b) := by
  intro d hd l
  obtain ⟨c,j⟩ := G.pre H (S.co hd)
  have m := l.co
  rw [sub_sub_cancel] at m
  rcases h _ (S.co j.left) (m.pull i j).co with k|k
  · have u := k.co
    rw [sub_zero,sub_sub_cancel] at u
    have v := (u.push G.top j).co
    left; rwa [sub_sub_cancel,sub_self] at v
  have u := k.co
  rw [sub_sub_cancel,sub_sub_cancel] at u
  have v := (u.push j i).co
  right; rwa [sub_sub_cancel] at v

variable (K)
lemma thin (hp : S.Selected p) : K.Thin p := by
  intro d hd l
  obtain ⟨z,hz,i⟩ := (K.nearby.and l).exists
  obtain ⟨w,⟨hw,v⟩,_⟩ := hp.2.1 _ (hz.1.cut hd) (i.trans (hz.1.down hp.1.1.1))
  rcases K.either hw with a|a
  · right
    unfold Le
    filter_upwards [K.cuts,K.below hz,K.below a] with u hu uz uw
    have j := congrArg (S.L u) v
    rw [S.nest hw.1 hu.1.1 uw,S.nest hz.1.1 hu.1.1 uz] at j
    exact j.le
  left
  unfold Le
  filter_upwards [K.cuts,K.below hz,K.below a] with u hu uz uw
  have j := congrArg (S.L u) v
  rw [S.nest hz.1.1 hu.1.1 uz,hu.1.commute hw.1.1] at j
  rw [map_zero,← j]
  exact (S.orth hw.1 (S.EL hu.1.1.1 hp.1.1) ((S.left hu.1.1.1 hp.1.1).trans uw)).le

lemma crossThin (H : Law S) (hp : S.Sharp p) (hq : S.Sharp q)
    (tq : K.Thin q) (cq : K.Thin (U-q)) (n : ¬ K.Le U p)
    (hz : K.near z) (h : Inside (p+q+(U-z))) : K.Thin p := by
  obtain ⟨G,g⟩ := H.trans h
  obtain ⟨a,i⟩ := G.pre H hp
  obtain ⟨b,j⟩ := G.pre H hq
  have t := tq.push H j.rev
  have c := cq.other H j.rev
  have sub {x d : V} (k : G.Link x d) (v : d ≤ G.f U) : G.g d ≤ x := by
    have l := k.lower.map G.back
    rw [G.gf] at l
    exact l.absorb k.left ⟨G.inv.pos k.right.1.1,(G.back v).trans_eq (G.gf _)⟩
  have l := sub i (by rw [g]; exact (le_add_of_nonneg_right hq.1.1).trans (le_add_of_nonneg_right hz.1.co.1.1.1))
  have r := sub j (by rw [g]; exact (le_add_of_nonneg_left hp.1.1).trans (le_add_of_nonneg_right hz.1.co.1.1.1))
  have d : K.Le (U-a) b := by
    unfold Le
    filter_upwards [K.cuts,K.below hz] with w hw wz
    have e := G.gf U
    rw [g,map_add,map_add] at e
    have m := congrArg (S.L w) e
    rw [map_add,map_add,show S.L w (G.g (U-z)) = G.g (S.L w (U-z)) from G.inv.central w hw.1 _,S.orth hw.1.1 hz.1.co.1.1
      (sub_le_sub_left wz U),map_zero,add_zero] at m
    rw [map_sub,← m]
    exact sub_le_iff_le_add'.mpr (add_le_add (S.mono hw.1.1.1 l) (S.mono hw.1.1.1 r))
  rcases t _ (S.co i.left) d with u|u
  · have v := u.co
    rw [sub_zero,sub_sub_cancel] at v
    exact (n (v.push G.top i)).elim
  have e := u.co
  rw [sub_sub_cancel] at e
  exact (c.down e).push H i
end Point
end InfiniteReduction
end
