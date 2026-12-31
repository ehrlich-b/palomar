/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Tactic.Module
public import SequentialJordan.Space.Embedding

/-!
# Effect algebras as intervals

`Fits u e` says that `e` maps `E` onto the interval `[0,u]` and keeps zero, unit, order, sums and scalars.
-/

@[expose] public section

universe uOct
noncomputable section
open TauCeti TauCeti.EffectAlgebra
namespace Bridge

def Desc {E : Type uOct} [EffectAlgebra E] (f : ℕ → E) := ∀ n, le (f (n+1)) (f n)
def Infimum {E : Type uOct} [EffectAlgebra E] (f : ℕ → E) (x : E) :=
  (∀ n, le x (f n)) ∧ ∀ z, (∀ n, le z (f n)) → le z x
def CountableInf (E : Type uOct) [EffectAlgebra E] :=
  ∀ f : ℕ → E, Desc f → ∃ x, Infimum f x

variable {E W : Type uOct} [EffectAlgebra E] [Action E]
  [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [Module ℝ W] [IsOrderedModule ℝ W]
def Eff (u x : W) := 0 ≤ x ∧ x ≤ u
def IntervalInf (u : W) :=
  ∀ f : ℕ → W, (∀ n, Eff u (f n)) → (∀ n, f (n+1) ≤ f n) →
    ∃ x, Eff u x ∧ (∀ n, x ≤ f n) ∧ ∀ z, Eff u z → (∀ n, z ≤ f n) → z ≤ x
def Bounds (u : W) := ∀ v, ∃ r : ℝ, 0 ≤ r ∧ v ≤ r • u

structure Fits (u : W) (e : E → W) : Prop where
  zero : e 0 = 0
  unit : e 1 = u
  full : ∀ v, Eff u v ↔ ∃ x, e x = v
  order : ∀ {x y}, e x ≤ e y ↔ le x y
  sum : ∀ {x y z}, e x + e y = e z ↔ Sum x y z
  scale : ∀ (r : I) (x : E), e (Action.act r x) = (r:ℝ) • e x

namespace Fits
variable {u : W} {e : E → W} (h : Fits u e)
include h
omit [IsOrderedAddMonoid W] [IsOrderedModule ℝ W] in
lemma inj : Function.Injective e := by
  intro x y p
  exact EffectAlgebra.le_antisymm (h.order.mp p.le) (h.order.mp p.ge)
omit [IsOrderedAddMonoid W] [IsOrderedModule ℝ W] in
lemma mem (x : E) : Eff u (e x) := (h.full _).mpr ⟨_,rfl⟩
omit [IsOrderedModule ℝ W] in
lemma dom (x y : E) : Orth x y ↔ e x + e y ≤ u := by
  constructor
  · intro p
    rw [h.sum.mpr (show Sum x y (oplus p) from ⟨p,rfl⟩)]
    exact (h.mem _).2
  · intro p
    obtain ⟨z,hz⟩ := (h.full _).mp ⟨add_nonneg (h.mem _).1 (h.mem _).1,p⟩
    exact (h.sum.mp hz.symm).choose
omit [IsOrderedAddMonoid W] [IsOrderedModule ℝ W] in
lemma value {x y : E} (p : Orth x y) : e (oplus p) = e x + e y :=
  (h.sum.mpr ⟨p,rfl⟩).symm
omit [IsOrderedAddMonoid W] [IsOrderedModule ℝ W] in
lemma compl (x : E) : e (orthocompl x) = u - e x := by
  rw [eq_sub_iff_add_eq,add_comm,← h.value (orth_orthocompl x),oplus_orthocompl,h.unit]
omit [IsOrderedAddMonoid W] [IsOrderedModule ℝ W] in
lemma scalar {r : ℝ} (p : Valid r) (x : E) : e (s r x) = r • e x := by
  rw [s,extend,dite_eq_left (show r ∈ Set.Icc (0:ℝ) 1 from p)]
  exact h.scale _ _
omit [IsOrderedAddMonoid W] [IsOrderedModule ℝ W] in
lemma convex {r t : ℝ} (p : Valid r) (q : Valid t) (k : r+t ≤ 1) (x y : E) :
    ∃ z, Sum (s r x) (s t y) z ∧ e z = r • e x + t • e y := by
  obtain ⟨z,w,_⟩ := (s_add p q k (1:E)).down (s_mono p (le_one x)) (s_mono q (le_one y))
  exact ⟨z,w,by rw [← h.sum.mpr w,h.scalar p,h.scalar q]⟩
def equiv (h : Fits u e) : E ≃ Set.Icc 0 u :=
  Equiv.ofBijective (fun x => ⟨e x,h.mem x⟩)
    ⟨fun _ _ p => h.inj (congrArg Subtype.val p), fun y => by
      obtain ⟨x,p⟩ := (h.full _).mp y.property
      exact ⟨x,Subtype.ext p⟩⟩
omit [IsOrderedAddMonoid W] [IsOrderedModule ℝ W] in
lemma down (sc : CountableInf E) : IntervalInf u := by
  intro f hf hd
  choose g hg using fun n => (h.full _).mp (hf n)
  obtain ⟨x,l,k⟩ := sc g (fun n => h.order.mp (by rw [hg,hg]; exact hd n))
  refine ⟨e x,h.mem _,fun n => ?_,fun z hz hz' => ?_⟩
  · rw [← hg]; exact h.order.mpr (l n)
  · obtain ⟨y,rfl⟩ := (h.full _).mp hz
    exact h.order.mpr (k y (fun n => h.order.mp (by rw [hg]; exact hz' n)))
end Fits

theorem algebraic (E : Type uOct) [EffectAlgebra E] [Action E] :
    Fits (V.emb (1:E)) (V.emb (E:=E)) ∧ Bounds (V.emb (1:E)) := by
  refine ⟨⟨V.emb_zero,rfl,fun _ => V.interval,V.emb_le,V.emb_sum,?_⟩,V.bound⟩
  intro r x
  rw [← s_act]
  exact V.emb_s r.property x

theorem linear_unique {X : Type uOct} [AddCommGroup X] [Module ℝ X]
    (F G : V E →ₗ[ℝ] X) (h : ∀ x : E, F (V.emb x) = G (V.emb x)) : F = G := by
  have k : ∀ a : Mass E, F (V.j a) = G (V.j a) := by
    intro a
    obtain ⟨r,x,_,p⟩ := V.generate (V.j_nn a)
    rw [p,map_smul,map_smul,h]
  ext v
  obtain ⟨a,b,rfl⟩ := V.diff v
  rw [map_sub,map_sub,k,k]
end Bridge
