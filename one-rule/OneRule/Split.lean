/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import OneRule.Fourier

/-!
# Splitting an operator in two

On a separable infinite-dimensional space every self-adjoint operator is a sum of two commuting
self-adjoint operators, each of which vanishes on a copy of the space (`Twist.BH.split_infinite`).
-/

@[expose] public section

universe u v w
noncomputable section
namespace Twist.BH
open NormedSpace ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {s : Eff (Op H) → Eff (Op H) → Eff (Op H)}
variable {x y u v p q : Op H}
set_option maxHeartbeats 800000
open TopologicalSpace Submodule

/-- The range of `p` has infinite dimension. -/
def Big (p : Op H) := ¬ FiniteDimensional ℂ p.range

lemma mirror (hp : IsStarProjection p) (hq : IsStarProjection q) (a : p*q = q) : q*p = q := by
  simpa only [star_mul,hp.isSelfAdjoint.star_eq,hq.isSelfAdjoint.star_eq] using congrArg star a

lemma range_closed (hp : IsStarProjection p) : IsClosed (p.range : Set H) := by
  have e : p.range = (1-p).ker := by
    apply le_antisymm
    · rintro _ ⟨w,rfl⟩
      exact DFunLike.congr_fun hp.one_sub_mul_self w
    · intro w hw
      exact ⟨w,(sub_eq_zero.mp (show w - p w = 0 from hw)).symm⟩
  rw [e]; exact isClosed_ker _

omit [CompleteSpace H] in
lemma big_part (e : p = x + y) (m : Big p) : Big x ∨ Big y := by
  by_contra! k
  unfold Big at k
  push Not at k
  obtain ⟨_,_⟩ := k
  apply m
  apply Submodule.finiteDimensional_of_le (S₂ := x.range ⊔ y.range)
  rintro _ ⟨v,rfl⟩
  exact Submodule.mem_sup.mpr ⟨x v,⟨v,rfl⟩,y v,⟨v,rfl⟩,by rw [e];rfl⟩

lemma small_sub [Nontrivial H] (b : Blocks H) (iso : star v*v = 1) (k : p*v = v) :
    ∃ q, IsStarProjection q ∧ p*q = q ∧ q ≠ 0 ∧ q ≠ p := by
  let w := v*b.i 0
  let z := v*b.i 1
  have l (n : ℤ) : star (v*b.i n)*(v*b.i n) = 1 := by
    rw [star_mul,← mul_assoc,mul_assoc _ (star v),iso,mul_one,b.iso]
  have iw : star w*w = 1 := l 0
  have g : star w*z = 0 := by
    unfold w z
    rw [star_mul,← mul_assoc,mul_assoc _ (star v),iso,mul_one,b.orth _ _ (by decide)]
  have hw : p*w = w := by unfold w; rw [← mul_assoc,k]
  have hz : p*z = z := by unfold z; rw [← mul_assoc,k]
  refine ⟨w*star w,⟨by rw [IsIdempotentElem,← mul_assoc,mul_assoc w,iw,mul_one],
      by rw [IsSelfAdjoint,star_mul,star_star]⟩,by rw [← mul_assoc,hw],fun d => ?_,fun d => ?_⟩
  · have f := mul_star_self_eq_zero.mp d
    rw [f,mul_zero] at iw
    exact zero_ne_one iw
  · rw [← d,mul_assoc,g,mul_zero] at hz
    have a : star z*z = 1 := l 1
    rw [← hz,mul_zero] at a
    exact zero_ne_one a

/-- If the projection `p` commutes with `x` and has a part `q` other than 0 and `p`, then it has
such a part that commutes with `x`. -/
lemma reducing (hx : IsSelfAdjoint x) (hp : IsStarProjection p) (c : Commute x p)
    (hq : IsStarProjection q) (k : p*q = q) (nq : q ≠ 0) (np : q ≠ p) :
    ∃ u : Op H, IsStarProjection u ∧ Commute x u ∧ p*u = u ∧ u ≠ 0 ∧ u ≠ p := by
  by_contra no
  let S : Set (Op H) := {x,p}
  have h := family_density (S := S) hx (by
    intro a ha
    rcases ha with rfl|ha
    · exact .refl _
    · rw [show a = p from ha]; exact c.symm)
  have ck (y) (hy : y ∈ familyProjs S) : Commute q y := by
    have a := hy.2 x (by simp [S])
    have d := hy.2 p (by simp [S])
    have t : p*y = 0 ∨ p*y = p := by
      by_contra! e
      exact no ⟨p*y,hp.mul hy.1 d,c.mul_right a,by rw [← mul_assoc,hp.isIdempotentElem.eq],e⟩
    have r := mirror hp hq k
    calc
      q*y = q*(p*y) := by rw [← mul_assoc,r]
      _ = (p*y)*q := by rcases t with l|l <;> rw [l] <;> simp only [mul_zero,zero_mul,r,k]
      _ = y*q := by rw [d.eq,mul_assoc,k]
  let F := mulLeftRight ℝ (Op H) q 1 - mulLeftRight ℝ (Op H) 1 q
  have l : (span ℝ (familyProjs S)).topologicalClosure ≤ F.ker := by
    refine Submodule.topologicalClosure_minimal _ (span_le.mpr (fun y hy => ?_)) F.isClosed_ker
    change q*y*1 - 1*y*q = 0
    rw [mul_one,one_mul,(ck _ hy).eq,sub_self]
  have cq : q*x*1 - 1*x*q = 0 := l h
  rw [mul_one,one_mul,sub_eq_zero] at cq
  exact no ⟨q,hq,cq.symm,k,nq,np⟩

variable [SeparableSpace H] [Fact (¬ FiniteDimensional ℂ H)] [Nontrivial H]

omit [Nontrivial H] in
lemma embed (hp : IsStarProjection p) (m : Big p) :
    ∃ v : Op H, star v*v = 1 ∧ p*v = v := by
  have : CompleteSpace p.range := (range_closed hp).completeSpace_coe
  let e : H ≃ₗᵢ[ℂ] p.range := (hilbertEquiv Fact.out m).some
  let v := p.range.subtypeₗᵢ.comp e.toLinearIsometry
  refine ⟨v.toContinuousLinearMap,v.adjoint_comp_self,ContinuousLinearMap.ext fun i => ?_⟩
  change p (e i : H) = e i
  obtain ⟨w,d⟩ := (e i).property
  rw [← d]
  exact DFunLike.congr_fun hp.isIdempotentElem.eq w

def chainSet (x : Op H) := {p : Op H | IsStarProjection p ∧ Commute x p ∧ Big p}

lemma refine_big (b : Blocks H) (hx : IsSelfAdjoint x) (l : p ∈ chainSet x) :
    ∃ q ∈ chainSet x, p*q = q ∧ q ≠ p := by
  obtain ⟨hp,c,m⟩ := l
  obtain ⟨v,iso,k⟩ := embed hp m
  obtain ⟨q,hq,t,n,r⟩ := small_sub b iso k
  obtain ⟨u,hu,d,f,g,j⟩ := reducing hx hp c hq t n r
  rcases big_part (show p = u + (p-u) by abel) m with a|a
  · exact ⟨u,⟨hu,d,a⟩,f,j⟩
  · exact ⟨p-u,⟨hu.sub_of_mul_eq_left hp (mirror hp hu f),c.sub_right d,a⟩,
      by rw [mul_sub,hp.isIdempotentElem.eq,f],fun e => g (sub_eq_self.mp e)⟩

lemma pieces (b : Blocks H) (hx : IsSelfAdjoint x) :
    ∃ f : ℕ → Op H, (∀ n, IsStarProjection (f n) ∧ Commute x (f n) ∧ f n ≠ 0) ∧
      ∀ i j, i ≠ j → f i*f j = 0 := by
  have next (p : chainSet x) : ∃ q : chainSet x, p.val*q.val = q.val ∧ q.val ≠ p.val := by
    obtain ⟨q,hq,k,e⟩ := refine_big b hx p.property
    exact ⟨⟨q,hq⟩,k,e⟩
  choose step f g using next
  have m : Big (1 : Op H) := by
    intro d
    exact (Fact.out : ¬FiniteDimensional ℂ H) (FiniteDimensional.of_surjective
      (1:Op H).range.subtype (fun y => ⟨⟨y,y,rfl⟩,rfl⟩))
  let s : ℕ → chainSet x := Nat.rec ⟨1, IsStarProjection.one _,Commute.one_right _,m⟩ (fun _ => step)
  let P := fun n => (s n).val
  have adj (n) : IsStarProjection (P n) := (s n).property.1
  have red (n) : Commute x (P n) := (s n).property.2.1
  have l (n) : P n*P (n+1) = P (n+1) := f (s n)
  have mono (i j) (h : i ≤ j) : P i*P j = P j := by
    induction j, h using Nat.le_induction with
    | base => exact (adj i).isIdempotentElem.eq
    | succ n _ ih =>
      calc
        _ = P i*(P n*P (n+1)) := by rw [l]
        _ = _ := by rw [← mul_assoc,ih,l]
  let Q := fun n => P n-P (n+1)
  have starQ (n) : IsStarProjection (Q n) :=
    (adj (n+1)).sub_of_mul_eq_left (adj n) (mirror (adj n) (adj (n+1)) (l n))
  have orth (i j) (k : i < j) : Q i*Q j = 0 := by
    unfold Q
    rw [sub_mul,mul_sub,mul_sub,mono i j k.le,mono i (j+1) (by omega),mono (i+1) j k,mono (i+1) (j+1) (by omega),
      sub_self]
  refine ⟨Q,fun n => ⟨starQ n,(red n).sub_right (red (n+1)),sub_ne_zero.mpr (Ne.symm (g (s n)))⟩,
    fun i j e => ?_⟩
  rcases lt_or_gt_of_ne e with a|a
  · exact orth i j a
  · exact Rule.reverse0 (starQ _).isSelfAdjoint (starQ _).isSelfAdjoint (orth j i a)

omit [Nontrivial H] [SeparableSpace H] [Fact (¬ FiniteDimensional ℂ H)] in
lemma big_family (f : ℕ → Op H) (a : ∀ n, IsStarProjection (f n)) (g : ∀ n, f n ≠ 0)
    (k : ∀ n, p*f n = f n) (o : ∀ i j, i ≠ j → f i*f j = 0) : Big p := by
  choose v hv using fun n => Rule.vec (g n)
  let u : ℕ → p.range := fun n => ⟨f n (v n),_,DFunLike.congr_fun (k n) (v n)⟩
  have l : LinearIndependent ℂ u := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun n e => hv n (congrArg Subtype.val e)) ?_
    intro i j e
    change ⟪f i (v i),f j (v j)⟫_ℂ = 0
    rw [← adjoint_inner_right,← star_eq_adjoint,(a i).isSelfAdjoint.star_eq,← mul_apply_eq_comp,
      o _ _ e,zero_apply,inner_zero_right]
  intro m
  exact (Infinite.not_finite (α := ℕ)) l.finite

/-- For every self-adjoint `x` the space splits into two infinite-dimensional parts that `x` maps
into themselves. -/
lemma split_big (b : Blocks H) (hx : IsSelfAdjoint x) :
    ∃ p, IsStarProjection p ∧ Commute x p ∧ Big p ∧ Big (1-p) := by
  obtain ⟨f,a,o⟩ := pieces b hx
  let M := ⨆ n : ℕ, (f (2*n)).range
  let K := M.topologicalClosure
  have : CompleteSpace K := M.isClosed_topologicalClosure.completeSpace_coe
  let p := K.starProjection
  have hp : IsStarProjection p := isStarProjection_starProjection
  have fix (n : ℕ) : p*f (2*n) = f (2*n) := by
    have le : (f (2*n)).range ≤ K :=
      (le_iSup (fun n : ℕ => (f (2*n)).range) n).trans M.le_topologicalClosure
    exact ContinuousLinearMap.ext fun y =>
      starProjection_eq_self_iff.mpr (le (LinearMap.mem_range_self _ y))
  have test (w : Op H) (g : ∀ n, w*f (2*n) = 0) : w*p = 0 := by
    have l : K ≤ w.ker := by
      refine Submodule.topologicalClosure_minimal _ (iSup_le fun n => ?_) w.isClosed_ker
      rintro _ ⟨z,rfl⟩
      exact DFunLike.congr_fun (g n) z
    exact ContinuousLinearMap.ext fun y => l (K.starProjection_apply_mem y)
  have d := test (p*x-x) (fun n => by
    rw [sub_mul,mul_assoc,(a _).2.1.eq,← mul_assoc,fix,sub_self])
  rw [sub_mul,sub_eq_zero] at d
  have d' := congrArg star d
  rw [star_mul,star_mul,star_mul,hp.isSelfAdjoint.star_eq,hx.star_eq,← mul_assoc] at d'
  refine ⟨p,hp,d.symm.trans d',big_family (fun n => f (2*n))
    (fun n => (a _).1) (fun n => (a _).2.2) fix (fun i j e => o _ _ (by omega)),
    big_family (fun n => f (2*n+1)) (fun n => (a _).1) (fun n => (a _).2.2)
    (fun n => ?_) (fun i j e => o _ _ (by omega))⟩
  have l := test (f (2*n+1)) (fun j => o _ _ (by omega))
  rw [sub_mul,one_mul,Rule.reverse0 (a _).1.isSelfAdjoint hp.isSelfAdjoint l,sub_zero]

/-- Every self-adjoint `x` is a sum of two commuting self-adjoint operators, each of which vanishes
on a copy of the space. -/
lemma split_infinite (b : Blocks H) (hx : IsSelfAdjoint x) :
    ∃ y z : Op H, IsSelfAdjoint y ∧ IsSelfAdjoint z ∧ Commute y z ∧ x = y+z ∧
      (∃ v, star v*v = 1 ∧ y*v = 0) ∧ (∃ v, star v*v = 1 ∧ z*v = 0) := by
  obtain ⟨p,hp,c,m,n⟩ := split_big b hx
  obtain ⟨i,hi,e⟩ := embed hp m
  obtain ⟨j,hj,f⟩ := embed hp.one_sub n
  have g := (Commute.one_right x).sub_right c
  refine ⟨x*p,x*(1-p),prod_sa hx hp.isSelfAdjoint c,prod_sa hx hp.one_sub.isSelfAdjoint g,
    ((Commute.refl x).mul_left c.symm).mul_right (g.mul_left ((Commute.one_right p).sub_right (.refl _))),?_,⟨j,hj,?_⟩,⟨i,hi,?_⟩⟩
  · rw [mul_sub,mul_one,add_sub_cancel]
  · rw [sub_mul,one_mul,sub_eq_self] at f
    rw [mul_assoc,f,mul_zero]
  · rw [mul_assoc,sub_mul,one_mul,e,sub_self,mul_zero]
end Twist.BH
