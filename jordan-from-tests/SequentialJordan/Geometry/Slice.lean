/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import SequentialJordan.Geometry.Cap

/-!
# States close to certainty

Without `Triples`, states that are almost certain of the same edge are close to each other.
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
variable {D : Geometry V}
/- Uniform diameter of near-certainty slices, tested on all effects. -/
def Slice (_D : Geometry V) (d : ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∀ p : V, Edge p → ∀ f g, St f → St g →
    1-t < f p → 1-t < g p → ∀ x, E x → f x-g x ≤ d

def Shrinks (_D : Geometry V) (s k : ℝ) :=
  ∀ p : V, Edge p → ∃ F : Iso V, F.f U = U+(s-1) • (U-p) ∧ F.f p = p ∧
    ∀ x, E x → ‖F.g x‖ ≤ k ∨ ‖F.g (U-x)‖ ≤ k

namespace Geometry
variable (H : Geometry V)
include H

lemma shrink (n : ¬ Triples V) :
    ∃ s k : ℝ, 1 ≤ s ∧ 0 < k ∧ k < 1 ∧ Shrinks H s k := by
  unfold Triples at n
  push Not at n
  obtain ⟨ε,he,h⟩ := n
  let t := min (ε/2) (1/2)
  have ht : 0 < t := by unfold t; positivity
  have l : t ≤ ε/2 := min_le_left _ _
  have m : t ≤ 1/2 := min_le_right _ _
  have s1 : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr (by linarith)
  refine ⟨t⁻¹,1-t,s1,by linarith,by linarith,fun q hq => ?_⟩
  obtain ⟨F,f,i⟩ := H.axis hq.co s1
  rw [sub_sub_cancel] at i
  have j : F.f U = U+(t⁻¹-1) • (U-q) := by
    rw [map_sub] at f
    rw [i] at f
    rw [sub_eq_iff_eq_add.mp f]
    module
  refine ⟨F,j,i,fun x hx => ?_⟩
  by_contra! b
  have g : F.g x + F.g (U-x) + (1-t) • (U-q) = U := by
    apply (show Function.Injective F.f from Function.LeftInverse.injective F.gf)
    rw [map_add,map_add,F.fg,F.fg,map_smul,f,smul_smul,add_sub_cancel,j]
    rw [show (1-t)*t⁻¹ = t⁻¹-1 by rw [sub_mul,one_mul,mul_inv_cancel₀ ht.ne']]
  have a : 0 ≤ 1-t := by linarith
  have e := h _ _ _ (F.inv.pos hx.1) (F.inv.pos (Support.compl hx).1)
    (smul_nonneg a (hq.co.ray H.toModel).1) g (by change 1-ε < ‖F.g x‖; linarith [b.1])
    (by change 1-ε < ‖F.g (U-x)‖; linarith [b.2])
  rw [norm_smul,hq.co.norm,Real.norm_of_nonneg a] at e
  linarith
end Geometry
lemma slice_one (D : Geometry V) : Slice D 1 := by
  refine ⟨1,zero_lt_one,?_⟩
  intro p _ f g hf hg _ _ x hx
  linarith [hf.eff hx,hg.pos hx.1]

lemma pulled {f : V → ℝ} (hf : St f) (hp : Edge p) (F : Iso V)
    (hu : F.f U = U+(s-1) • (U-p)) (eq : F.f p = p) (hs : 1 ≤ s)
    {η : ℝ} (hη : 0 < η) (ht : 0 < t) (h : 1-t/s < f p) (i : 1-η/s < f p) :
    St (fun y => f (F.f y) / f (F.f U)) ∧ 1-t < f (F.f p) / f (F.f U) ∧
    ∀ x, E x → 0 ≤ f x - f (F.f (F.g x)) / f (F.f U) ∧
      f x - f (F.f (F.g x)) / f (F.f U) ≤ η := by
  have n : 0 < s := by linarith
  have a : f (F.f U) = 1+(s-1)*(1-f p) := by rw [hu,hf.add,hf.smul,hf.sub,hf.unit]
  have b : 1 ≤ f (F.f U) := by
    rw [a]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr (hf.eff hp.eff)))
  have c : 0 < f (F.f U) := by linarith
  have v : s*(1-f p) < t := by
    rw [mul_comm,← lt_div_iff₀ n]
    linarith
  have w : s*(1-f p) < η := by
    rw [mul_comm,← lt_div_iff₀ n]
    linarith
  refine ⟨hf.pull F c,?_,fun x hx => ?_⟩
  · rw [eq,lt_div_iff₀ c]
    nlinarith
  rw [F.fg]
  have l := hf.pos hx.1
  have r := hf.eff hx
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ c).mpr (le_mul_of_one_le_right l b))
  · rw [sub_le_comm,le_div_iff₀ c]
    nlinarith [mul_le_mul_of_nonneg_right r (sub_nonneg.mpr b),hf.eff hp.eff,le_mul_of_one_le_right hη.le b]

lemma slice_step {k d : ℝ} (hs : 1 ≤ s) (hk : 0 < k) (v : Shrinks D s k)
    (w : Slice D d) {η : ℝ} (he : 0 < η) : Slice D (k*d+η) := by
  obtain ⟨δ,hδ,m⟩ := w
  have h : 0 < s := by linarith
  refine ⟨min (δ/s) (η/s),by positivity,?_⟩
  intro p hp f g hf hg i j x hx
  obtain ⟨F,u,e,small⟩ := v p hp
  have aux {f : V → ℝ} (hf : St f) (i : 1-min (δ/s) (η/s) < f p) :=
    pulled hf hp F u e hs he hδ
      (by linarith [min_le_left (δ/s) (η/s)]) (by linarith [min_le_right (δ/s) (η/s)])
  have side {f g : V → ℝ} (hf : St f) (hg : St g)
      (i : 1-min (δ/s) (η/s) < f p) (j : 1-min (δ/s) (η/s) < g p)
      {y : V} (hy : E y) (l : ‖F.g y‖ ≤ k) : f y - g y ≤ k*d+η := by
    obtain ⟨hf',i',a⟩ := aux hf i
    obtain ⟨hg',j',b⟩ := aux hg j
    have ny : 0 ≤ F.g y := F.inv.pos hy.1
    have ey : E (k⁻¹ • F.g y) := by
      refine ⟨smul_nonneg (by positivity) ny,?_⟩
      have z := ((D.order_norm _ _ hk.le).mp l).2
      simpa only [inv_smul_smul₀ hk.ne'] using smul_le_smul_of_nonneg_left z (inv_pos.mpr hk).le
    have z := m p hp _ _ hf' hg' i' j' _ ey
    rw [hf'.smul,hg'.smul,← mul_sub,inv_mul_le_iff₀ hk] at z
    linarith only [z,(a y hy).2,(b y hy).1]
  rcases small _ hx with a|a
  · exact side hf hg i j hx a
  have z := side hg hf j i (Support.compl hx) a
  rw [hf.sub,hg.sub,hf.unit,hg.unit] at z
  linarith

namespace Geometry
variable (H : Geometry V)
include H
lemma slices (nt : ¬ Triples V) (ht : 0 < t) : Slice H t := by
  obtain ⟨s,k,hs,hk,k1,v⟩ := H.shrink nt
  let c := (1+k)/2
  have h : 0 < c := by unfold c; positivity
  have l : c < 1 := by unfold c; linarith
  have r : 0 < c-k := by unfold c; linarith
  have it (n : ℕ) : Slice H (c^n) := by
    induction n with
    | zero => rw [pow_zero]; exact slice_one H
    | succ n ih =>
      rw [show c^(n+1)=k*c^n+(c-k)*c^n by ring]
      exact slice_step hs hk v ih (by positivity)
  obtain ⟨n,u⟩ := exists_pow_lt_of_lt_one ht l
  obtain ⟨a,ha,m⟩ := it n
  exact ⟨a,ha,fun _ i _ _ j b g f _ e => (m _ i _ _ j b g f _ e).trans u.le⟩

end Geometry
end InfiniteReduction
end
