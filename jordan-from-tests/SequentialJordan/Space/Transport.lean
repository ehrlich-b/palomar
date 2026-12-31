/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import SequentialJordan.Space.OrderUnit
public import SequentialJordan.Space.Rules

/-!
# The product on the interval of the space

A product on `E` is carried over to `[0,u]`, and gives a `RedC.Setting` there.
-/

@[expose] public section

universe uOct
noncomputable section
open TauCeti TauCeti.EffectAlgebra Sequential Sequential.Reconstruction
namespace Bridge
attribute [local instance] RedC.ordered
variable {E W : Type uOct} [EffectAlgebra E] [Action E] [OrderUnitSpace W]
variable {e : E → W} {p : E → E → E}

open Classical in
def decode (e : E → W) (x : W) : E :=
  if h : ∃ a, e a = x then h.choose else 0
def transport (e : E → W) (p : E → E → E) (x y : W) :=
  e (p (decode e x) (decode e y))
namespace Fits
variable (h : Fits (orderUnit W) e)
include h
lemma back (a : E) : decode e (e a) = a := by
  have k : ∃ b, e b = e a := ⟨_,rfl⟩
  rw [decode,dite_eq_left k]
  exact h.inj k.choose_spec
lemma product (p : E → E → E) (a b : E) :
    transport e p (e a) (e b) = e (p a b) := by rw [transport,h.back,h.back]
lemma commutes (p : E → E → E) (a b : E) :
    transport e p (e a) (e b) = transport e p (e b) (e a) ↔ Comm p a b := by
  rw [h.product,h.product,h.inj.eq_iff]; rfl
lemma pick {v : W} (hv : orderEffect v) : ∃ x, e x = v := (h.full v).mp hv
lemma effect (x : E) : orderEffect (e x) := h.mem x

def five (h : Fits (orderUnit W) e) (R : Rules p) : FiveProduct W where
  sp := transport e p
  closed _ _ _ _ := h.effect _
  S1 x y z hx hy hz hw := by
    obtain ⟨a,rfl⟩ := h.pick hx
    obtain ⟨b,rfl⟩ := h.pick hy
    obtain ⟨c,rfl⟩ := h.pick hz
    obtain ⟨d,hd⟩ := h.pick hw
    rw [← hd,h.product,h.product,h.product]
    exact (h.sum.mpr (R.add a (h.sum.mp hd.symm))).symm
  S3 x hx := by
    obtain ⟨a,rfl⟩ := h.pick hx
    rw [← h.unit,h.product,R.unit]
  S4 x y hx hy h0 := by
    obtain ⟨a,rfl⟩ := h.pick hx
    obtain ⟨b,rfl⟩ := h.pick hy
    rw [h.product] at h0
    rw [h.product,R.vanish (h.inj (h0.trans h.zero.symm)),h.zero]
  S6_compl x y hx hy hxy := by
    obtain ⟨a,rfl⟩ := h.pick hx
    obtain ⟨b,rfl⟩ := h.pick hy
    rw [← h.compl b]
    exact (h.commutes _ _ _).mpr (R.compl ((h.commutes _ _ _).mp hxy))
  S5 x y z hx hy hz hxy := by
    obtain ⟨a,rfl⟩ := h.pick hx
    obtain ⟨b,rfl⟩ := h.pick hy
    obtain ⟨c,rfl⟩ := h.pick hz
    simp only [h.product,R.assoc c ((h.commutes _ _ _).mp hxy)]
  S6_sum x y z hx hy hz hw hxy hxz := by
    obtain ⟨a,rfl⟩ := h.pick hx
    obtain ⟨b,rfl⟩ := h.pick hy
    obtain ⟨c,rfl⟩ := h.pick hz
    obtain ⟨d,hd⟩ := h.pick hw
    rw [← hd]
    exact (h.commutes _ _ _).mpr (R.plus (h.sum.mp hd.symm)
      ((h.commutes _ _ _).mp hxy) ((h.commutes _ _ _).mp hxz))

theorem SC (sc : CountableInf E) : SupportC.SeqComplete (orderUnit W) := by
  intro f hf hd
  choose g hg using fun n => h.pick (v:=f n) (hf n)
  obtain ⟨x,l,k⟩ := rise sc g (fun n => h.order.mp (by rw [hg,hg]; exact hd n))
  refine ⟨e x,h.mem _,fun n => ?_,fun z hz hz' => ?_⟩
  · rw [← hg]; exact h.order.mpr (l n)
  · obtain ⟨y,rfl⟩ := h.pick (v:=z) hz
    exact h.order.mpr (k y (fun n => h.order.mp (by rw [hg]; exact hz' n)))

theorem CC (R : Rules p) (cc : DownCC p) (f : ℕ → W) (x a : W)
    (hf : ∀ i, orderEffect (f i)) (hd : ∀ i, f i ≤ f (i+1)) (hs : RedC.IntervalSup f x)
    (ha : orderEffect a) (hc : ∀ i, transport e p a (f i) = transport e p (f i) a) :
    transport e p a x = transport e p x a := by
  choose g hg using fun n => h.pick (hf n)
  obtain ⟨z,rfl⟩ := h.pick hs.1
  obtain ⟨b,rfl⟩ := h.pick ha
  apply (h.commutes _ _ _).mpr
  apply rise_cc R cc g z b
  · intro i; exact h.order.mp (by rw [hg,hg]; exact hd i)
  · refine ⟨fun i => h.order.mp (by rw [hg]; exact hs.2.1 i),fun y hy => ?_⟩
    apply h.order.mp
    exact hs.2.2 _ (h.effect _) (fun i => by rw [← hg]; exact h.order.mpr (hy i))
  · intro n
    apply (h.commutes _ _ _).mp
    rw [hg]; exact hc n

def setting (h : Fits (orderUnit W) e) (on : OrderNorm W) (R : Rules p)
    (sc : CountableInf E) (cc : DownCC p) : RedC.Setting W where
  toFiveProduct := h.five R
  order_norm := on
  cone_closed := RedC.Redundant.closed_of on
  complete := RedC.Redundant.complete_of on (h.SC sc)
  SC := h.SC sc
  CC := h.CC R cc
end Fits
end Bridge
