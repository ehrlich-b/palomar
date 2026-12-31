/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import SequentialJordan.Geometry.Model

/-!
# The quotient at a point has two levels

With a selected sharp effect, every quotient `K.Q` satisfies `Geometry`.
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
namespace Point
variable (K : Point S)
lemma state (H : Law S) (he : S.Selected e) (hp : S.Sharp p) (n : K.π p ≠ 0)
    (m : K.π p ≠ K.π U) :
    ∃ f, St f ∧ f (K.π p) = 1 ∧ ∀ x, K.π (S.L p x) = f (K.π x) • K.π p := by
  obtain ⟨A,mono,i⟩ := K.liftMap (S.L p) (S.mono hp.1) (fun _ hz => hz.commute hp.1)
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_eq_one ℝ n
  let f := g.comp A
  have l : ∀ x, K.π (S.L p x) = f (K.π x) • K.π p := by
    have eq : ∀ x, E x → K.π (S.L p x) = f (K.π x) • K.π p := by
      intro x hx
      have v := K.corner H hp (K.properThin H he hp n m) (S.EL hp.1 hx) (S.left hp.1 hx)
      change K.π _ = g (A (K.π x)) • K.π p
      rw [i,v,map_smul,hg,smul_eq_mul,mul_one]
    have extend (x : V) (hx : 0 ≤ x) : K.π (S.L p x) = f (K.π x) • K.π p := by
      obtain ⟨t,ht,u⟩ := unitIn.dominates x
      have h := eq _ ⟨smul_nonneg ht.le hx,u⟩
      rw [map_smul,map_smul,map_smul,map_smul,smul_assoc] at h
      exact (smul_right_injective _ ht.ne') h
    intro x
    obtain ⟨t,ht,k⟩ := OrderUnitSpace.archimedean (-x)
    have j := extend _ (neg_le_iff_add_nonneg.mp k)
    rw [map_add,map_add,map_add,map_add,add_smul,extend _ (smul_nonneg ht OrderUnitSpace.ousUnit_nonneg)] at j
    exact add_left_cancel j
  refine ⟨f,⟨?_,map_add f,map_smul f,?_⟩,?_,l⟩
  · change g (A (K.π U)) = _
    rw [i,S.unit hp.1,hg]
  · intro x y h
    obtain ⟨a,rfl⟩ := K.onto x
    obtain ⟨b,rfl⟩ := K.onto y
    have j := mono h
    rw [i,i,l,l] at j
    exact (scalar_le (K.pos hp.1.1) n).mp j
  change g (A (K.π p)) = _
  rw [i,hp.2,hg]

lemma level (H : Law S) (x : V) (t : ℝ) :
    ∃ d, S.Sharp d ∧ x = S.L d x + S.L (U-d) x ∧ t • d ≤ S.L d x ∧ S.L (U-d) x ≤ t • (U-d) := by
  obtain ⟨d,hd,h,_,l,r⟩ := S.comparable H.sc H.cc (x-t • U)
  unfold Splits at h
  rw [map_sub,map_sub,map_smul,map_smul,S.unit hd.1,S.unit (S.co hd).1] at h
  rw [map_sub,map_smul,S.unit hd.1,sub_nonneg] at r
  rw [map_sub,map_smul,S.unit (S.co hd).1,sub_nonpos] at l
  refine ⟨_,hd,?_,r,l⟩
  rw [sub_add_sub_comm,← smul_add,add_sub_cancel] at h
  exact sub_left_inj.mp h

lemma raiseEdge (H : Law S) (he : S.Selected e) {v : K.Q} (hv : Edge v) :
    ∃ p, S.Sharp p ∧ K.π p = v := by
  obtain ⟨x,rfl⟩ := K.onto v
  obtain ⟨p,hp,l,i,j⟩ := level H x (1/2)
  have v := congrArg K.π l
  rw [map_add] at v
  have small {a b : V} (ha : S.Sharp a) (hb : b ≤ (1/2:ℝ) • a)
      (k : Edge (K.π b)) : False := by
    have l := K.mono (hb.trans (smul_le_smul_of_nonneg_left ha.1.2 (by norm_num)))
    rw [map_smul] at l
    linarith [K.model.norm_le k.eff.1 (by norm_num : (0:ℝ) ≤ 1/2) l,k.norm]
  have nz {d y : V} (hd : S.Sharp d) (hy : Edge (K.π y))
      (eq : y = S.L d y + S.L (U-d) y) (b : S.L (U-d) y ≤ (1/2:ℝ) • (U-d)) :
      K.π d ≠ 0 := by
    intro n
    have m := K.zeroSharp hd n
    have u : K.π (S.L d y) = 0 := by
      rw [← map_zero K.π]
      apply K.eq
      filter_upwards [K.cuts,m] with z hz i
      rw [S.comp hz.1.1.1 hd.1 (Eq.symm (hz.1.comm hd.1)),i,map_zero]
      have zero := (Central.zero S).2 y
      rw [sub_zero,S.idU] at zero
      exact add_eq_right.mp zero
    have r := congrArg K.π eq
    rw [map_add,u,zero_add] at r
    exact small (S.co hd) b (r ▸ hy)
  have n := nz hp hv l j
  have m : K.π (U-p) ≠ 0 := by
    apply nz (S.co hp) (y := U-x)
    · rw [map_sub,K.unit]; exact hv.co
    · rw [sub_sub_cancel,map_sub,map_sub,S.unit hp.1,S.unit (S.co hp).1,sub_add_sub_comm,
        sub_add_cancel,add_comm (S.L (U-p) x),← l]
    rw [sub_sub_cancel,map_sub,S.unit hp.1,sub_le_comm,show p-(1/2:ℝ) • p = (1/2:ℝ) • p by module]
    exact i
  obtain ⟨f,hf,u,a⟩ := K.state H he hp n (by rw [map_sub,sub_ne_zero] at m; exact Ne.symm m)
  obtain ⟨g,hg,w,b⟩ := K.state H he (S.co hp) m (by rw [map_sub]; exact fun k => n (sub_eq_self.mp k))
  rw [a,b] at v
  have gp := K.mono j
  rw [b,map_smul] at gp
  have r := (scalar_le (K.pos (S.co hp).1.1) m).mp gp
  have fp := K.mono i
  rw [a,map_smul] at fp
  have t := (scalar_le (K.pos hp.1.1) n).mp fp
  have maxeq {y : K.Q} {s t : ℝ} (k : Edge y)
      (eq : y = s • K.π p + t • K.π (U-p)) : 1 ≤ max s t := by
    have upper := add_le_add (smul_smaller (K.pos hp.1.1) (le_max_left s t))
      (smul_smaller (K.pos (S.co hp).1.1) (le_max_right s t))
    rw [← smul_add,← map_add,add_sub_cancel,← eq,K.unit] at upper
    exact k.norm.ge.trans (K.model.norm_le k.eff.1
      (K.model.ucmp.mp (by rw [zero_smul]; exact k.eff.1.trans upper)) upper)
  have one : f (K.π x) = 1 := le_antisymm (hf.eff hv.eff) ((le_max_iff.mp (maxeq hv v)).resolve_right (by linarith))
  have co := maxeq (s := 1-f (K.π x)) (t := 1-g (K.π x)) hv.co (by
    rw [sub_smul,sub_smul,one_smul,one_smul,sub_add_sub_comm,← v,← map_add,add_sub_cancel,K.unit])
  have zero : g (K.π x) = 0 := le_antisymm (by rcases le_max_iff.mp co with h|h <;> linarith)
    (hg.pos hv.eff.1)
  rw [one,zero,one_smul,zero_smul,add_zero] at v
  exact ⟨_,hp,v.symm⟩

lemma geometry (H : Law S) (he : S.Selected e) : Geometry K.Q where
  toModel := K.model
  axis := by
    intro p s hp hs
    obtain ⟨a,ha,rfl⟩ := K.raiseEdge H he hp
    obtain ⟨G,i,j,_⟩ := H.axis ha hs
    obtain ⟨D,d⟩ := K.downIso G
    exact ⟨D,by rw [d,i,map_smul],by rw [← K.unit,← map_sub,d,j]⟩
  compress := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := K.raiseEdge H he hp
    obtain ⟨f,hf,i,_⟩ := K.state H he ha hp.nz (fun h => hp.co.nz (by rw [h,K.unit,sub_self]))
    exact ⟨_,hf,i⟩
end Point
end InfiniteReduction
end
