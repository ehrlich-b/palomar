/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import SequentialJordan.Geometry.Slice

/-!
# Symmetry without triples

Without `Triples`, some state is `1/2` on every edge. It leads to a symmetry between any two edges.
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
namespace Geometry
variable (H : Geometry V)
include H

/- The diameter bound controls the two optimizers at q ± t p. -/
lemma secondDiff (hp : Edge p) (hq : Edge q) (ht : 0 < t)
    (sl : ∀ f g, St f → St g → 1-2*t < f q → 1-2*t < g q → f p-g p ≤ s) :
    M (q+t • p)+M (q-t • p) ≤ 2+t*s ∧ m (q+t • p)+m (q-t • p) ≤ 0 := by
  obtain ⟨f,hf,i⟩ := H.maximize hp (q+t • p)
  obtain ⟨g,hg,j⟩ := H.maximize hp (q-t • p)
  obtain ⟨a,ha,u⟩ := H.compress hq
  obtain ⟨b,hb,v⟩ := H.compress hq.co
  have l := (H.stBounds ha (q+t • p)).2
  have r := (H.stBounds ha (q-t • p)).2
  rw [ha.add,u,ha.smul,← i,hf.add,hf.smul] at l
  rw [ha.sub,u,ha.smul,← j,hg.sub,hg.smul] at r
  have e := sl f g hf hg (by nlinarith [ha.pos (hp.ray H.toModel).1,hf.eff hp.eff])
    (by nlinarith [ha.eff hp.eff,hg.pos (hp.ray H.toModel).1])
  constructor
  · rw [← i,← j,hf.add,hf.smul,hg.sub,hg.smul]
    linarith [hf.eff hq.eff,hg.eff hq.eff,mul_le_mul_of_nonneg_left e ht.le]
  have k := add_le_add (H.stBounds hb (q+t • p)).1 (H.stBounds hb (q-t • p)).1
  rw [hb.add,hb.sub] at k
  rw [hb.sub,hb.unit] at v
  linarith

lemma agree (nt : ¬ Triples V) (hp : Edge p) (hr : Best H r) {f g : V → ℝ}
    (hf : St f) (hg : St g) (c : Cap H r f) (k : Cap H r g) : f p ≤ g p := by
  by_contra! bad
  let d := f p - g p
  have hd : 0 < d := sub_pos.mpr bad
  obtain ⟨δ,hδ,h⟩ := H.slices nt (half_pos hd)
  let t := δ/2
  have ht : 0 < t := half_pos hδ
  obtain ⟨q,hq,e⟩ := hr.high (hf.average hg) (show r-t*d/8 < r by
    exact sub_lt_self _ (by positivity))
  obtain ⟨a,b⟩ := H.secondDiff hp hq ht (s := d/2)
    (fun u v i j l m => h _ hq _ _ i j (by unfold t at l; linarith)
      (by unfold t at m; linarith) _ hp.eff)
  have z := add_le_add (H.capped hf c (q+t • p)).2 (H.capped hg k (q-t • p)).2
  rw [hf.add,hf.smul,hg.sub,hg.smul] at z
  obtain ⟨i,j⟩ := hr.range hp
  have A := mul_le_mul_of_nonneg_left a (by linarith : 0 ≤ r)
  have B := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr j) b
  have C := mul_le_mul_of_nonneg_right j (mul_pos ht hd).le
  have D : d = f p - g p := rfl
  linarith only [A,B,C,z,e,mul_pos ht hd,congrArg (t * ·) D]

lemma half (nt : ¬ Triples V) (hp : Edge p) : ∃ f : V → ℝ, St f ∧ ∀ q, Edge q → f q = 1/2 := by
  obtain ⟨r,hr⟩ := H.best hp
  obtain ⟨f,hf,i,k⟩ := H.saturate hp hr
  obtain ⟨g,hg,j,l⟩ := H.saturate hp.co hr
  rw [hg.sub,hg.unit] at l
  have z := H.agree nt hp hr hf hg i j
  refine ⟨f,hf,fun q hq => ?_⟩
  have u := i _ hq.co
  rw [hf.sub,hf.unit] at u
  linarith [i _ hq]
end Geometry
namespace Geometry
variable (H : Geometry V) {f g τ : V → ℝ}
include H

lemma halfIsMid (hf : St f) (h : ∀ q, Edge q → f q = 1/2) (x : V) : f x = mid x := by
  by_cases k : Scalar x
  · obtain ⟨t,e⟩ := k
    obtain ⟨a,b⟩ := H.scalars e
    rw [mid,a,b,e,hf.smul,hf.unit]; ring
  obtain ⟨p,hp,e⟩ := H.spectral k
  rw [hf.eval e,h p hp,mid]
  ring

lemma certain (nt : ¬ Triples V) (hp : Edge p) (hf : St f) (hg : St g) (i : f p = 1) (j : g p = 1)
    (hx : E x) : f x = g x := by
  have l {u v : V → ℝ} (hu : St u) (hv : St v) (a : u p = 1) (b : v p = 1) : u x ≤ v x := by
    by_contra! k
    obtain ⟨δ,hδ,m⟩ := H.slices nt (half_pos (sub_pos.mpr k))
    linarith [m _ hp _ _ hu hv (by linarith) (by linarith) x hx]
  exact le_antisymm (l hf hg i j) (l hg hf j i)

lemma reflected (hτ : St τ) (k : ∀ q, Edge q → τ q = 1/2) (hf : St f) :
    St (fun x => 2*τ x-f x) := by
  constructor
  · rw [hτ.unit,hf.unit]; norm_num
  · intro x y; rw [hτ.add,hf.add]; ring
  · intro t x; rw [hτ.smul,hf.smul]; ring
  intro x y h
  have a := (H.stBounds hf (y-x)).2
  have b : 0 ≤ m (y-x) := (H.lower _ _).mp (by rw [zero_smul]; exact sub_nonneg.mpr h)
  have c := H.halfIsMid hτ k (y-x)
  rw [hf.sub] at a
  rw [hτ.sub,mid] at c
  linarith

lemma dilate (nt : ¬ Triples V) (hp : Edge p) (hq : Edge q) (hf : St f) (i : f p = 1)
    (hs : 1 ≤ s) (F : Iso V) (a : F.f p = s • p) (b : F.f (U-p) = U-p) : ‖F.f q‖ = 1+(s-1)*f q := by
  obtain ⟨τ,hτ,k⟩ := H.half nt hp
  let g (x : V) := 2*τ x-f x
  have hg : St g := H.reflected hτ k hf
  have gp : g p = 0 := by unfold g; rw [k _ hp,i]; norm_num
  have j : g (U-p) = 1 := by rw [hg.sub,hg.unit,gp,sub_zero]
  have un : F.f U = U+(s-1) • p := by
    rw [map_sub,a] at b
    rw [sub_eq_iff_eq_add.mp b]
    module
  have v : f (F.f U) = s := by rw [un,hf.add,hf.unit,hf.smul,i]; ring
  have w : g (F.f U) = 1 := by rw [un,hg.add,hg.unit,hg.smul,gp]; ring
  have sn : 0 < s := by linarith
  have r := H.certain nt hp (hf.pull F (by rw [v]; exact sn)) hf
    (by rw [a,hf.smul,i,v,mul_one,div_self sn.ne']) i hq.eff
  have l := H.certain nt hp.co (hg.pull F (by rw [w]; norm_num)) hg
    (by rw [b,j,w,div_one]) j hq.eff
  change f (F.f q) / f (F.f U) = f q at r
  change g (F.f q) / g (F.f U) = g q at l
  rw [v,div_eq_iff sn.ne'] at r
  rw [w,div_one] at l
  obtain ⟨d,hd,e⟩ := H.boundary (F.ray (hq.ray H.toModel))
  have z := congrArg τ e
  rw [hτ.smul,k _ hd] at z
  unfold g at l
  linarith [k _ hq]

lemma symmetry (nt : ¬ Triples V) (hp : Edge p) (hq : Edge q)
    (hf : St f) (hg : St g) (i : f p = 1) (k : g q = 1) : g p ≤ f q := by
  have a := hf.pos (hq.ray H.toModel).1
  have b := hg.pos (hp.ray H.toModel).1
  by_contra! bad
  let t := (g p-f q)/2
  have ht : 0 < t := half_pos (sub_pos.mpr bad)
  let s := 1+t
  have hs : 1 ≤ s := by unfold s; linarith
  have sn : 0 < s := by linarith
  obtain ⟨F,u,v⟩ := H.axis hp hs
  have gu : F.g U = s⁻¹ • p+(U-p) := by
    apply (show Function.Injective F.f from Function.LeftInverse.injective F.gf)
    rw [F.fg,map_add,map_smul,u,v,inv_smul_smul₀ sn.ne',add_sub_cancel]
  have w := hg.mono (F.back (H.le_norm (F.f q)))
  rw [F.gf,k,map_smul,hg.smul,gu,hg.add,hg.smul,hg.sub,hg.unit,H.dilate nt hp hq hf i hs F u v] at w
  have j' := mul_le_mul_of_nonneg_left w sn.le
  rw [mul_left_comm s (1+(s-1)*f q),mul_add s (s⁻¹*g p),← mul_assoc s s⁻¹,mul_inv_cancel₀ sn.ne'] at j'
  have m := hf.eff hq.eff
  have y : g p ≤ s*f q := by
    have z : 0 ≤ (s-1)^2*f q*g p := mul_nonneg (mul_nonneg (sq_nonneg _) a) b
    exact le_of_mul_le_mul_left (show (s-1)*g p ≤ (s-1)*(s*f q) by linarith only [j',z])
      (show 0 < s-1 by unfold s; linarith)
  unfold s at y
  have q' := mul_le_mul_of_nonneg_left m ht.le
  unfold t at y q'
  linarith only [y,q',bad]
end Geometry
end InfiniteReduction
end
