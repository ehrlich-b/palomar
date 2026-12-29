/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import OneRule.Shape

/-!
# Compatible means commuting

`a ∘ b = b ∘ a` if and only if `a b = b a` (`Twist.BH.compatible_three`). It follows that the laws
S1, S2 and S4 imply S3 and S5 (`Twist.BH.laws_three`).
-/

@[expose] public section

universe u v w
noncomputable section
namespace Twist.BH
open CFC CStarConverse ComplexStarModule
open scoped InnerProductSpace
open ContinuousLinearMap InnerProductSpace
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {seq : Eff A → Eff A → Eff A}

omit [StarOrderedRing A] in
lemma Shape.comm_compat (g : Shape seq) {a b : Eff A} (c : Commute a.val b.val) :
    (seq a b).val = a.val * b.val := by
  obtain ⟨X,_,d,k,e⟩ := g a
  have t := k _ c.symm
  rw [e, ← t.eq, mul_assoc, d, c.eq]

omit [StarOrderedRing A] in
lemma Shape.compress (g : Shape seq) {p : Eff A}
    (hp : IsStarProjection p.val) (b : Eff A) : (seq p b).val = p.val*b.val*p.val := by
  obtain ⟨X,n,r,k,e⟩ := g p
  have l := n.star_comm_self.eq.trans r
  have f : X * (1-p.val) = 0 := by
    apply star_mul_self_eq_zero.mp
    rw [star_mul, hp.one_sub.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc (1-p.val),
      l, hp.one_sub_mul_self, zero_mul]
  rw [mul_sub, mul_one, sub_eq_zero] at f
  have v := congrArg star f
  rw [star_mul, hp.isSelfAdjoint.star_eq] at v
  have w : Commute (p.val*b.val*p.val) p.val := by
    rw [Commute, SemiconjBy, mul_assoc _ p.val, hp.isIdempotentElem.eq,
      ← mul_assoc, ← mul_assoc, hp.isIdempotentElem.eq]
  rw [e]
  calc
    _ = X*(p.val*b.val*p.val)*star X := by
      rw [← mul_assoc, ← mul_assoc, ← f, mul_assoc _ p.val, ← v]
    _ = _ := by rw [← (k _ w).eq, mul_assoc, r, mul_assoc _ p.val, hp.isIdempotentElem.eq]

variable {s : Eff (Op H) → Eff (Op H) → Eff (Op H)}

/-- The order of `a` and `b` doesn't matter if and only if `a` and `b` commute. -/
theorem compatible_three (h : Three s) {a b : Eff (Op H)} :
    Compatible s a b ↔ Commute a.val b.val := by
  refine ⟨fun c => ?_, h.compat⟩
  have g := shape_three h
  obtain ⟨X,nx,rx,_,ex⟩ := g a
  obtain ⟨Y,ny,ry,_,ey⟩ := g b
  have d : ∀ z : Eff (Op H), X*Y*z.val*star (X*Y) = Y*X*z.val*star (Y*X) := by
    intro z
    have w := (h.S4 a b c).2 z
    rw [show s a b = s b a from c, ← (h.S4 b a (Eq.symm c)).2] at w
    have u := congrArg Subtype.val w
    rw [ex,ey,ey,ex] at u
    simpa only [star_mul,mul_assoc] using u
  obtain ⟨w,hw,k⟩ := ratio (Twist.extend d)
  rw [← rx, ← ry]
  exact phase_comm nx ny hw k

variable {seq : Eff (Op H) → Eff (Op H) → Eff (Op H)}

theorem compatible_iff {a b : Eff (Op H)} :
    Laws seq → (Compatible seq a b ↔ Commute a.val b.val) := fun h => compatible_three (three h)

theorem s3 (h : Three seq) (a b : Eff (Op H)) (e : seq a b = zero) : seq b a = zero := by
  have g := shape_three h
  obtain ⟨X,n,r,_,ex⟩ := g a
  obtain ⟨Y,_,t,_,_⟩ := g b
  have k : X*Y = 0 := by
    apply mul_star_self_eq_zero.mp
    have z := ex b
    rw [e] at z
    rw [star_mul, ← mul_assoc, mul_assoc X, t, ← z]
    rfl
  have v : a.val*b.val = 0 := by
    rw [← n.star_comm_self.eq.trans r, ← t, ← mul_assoc, mul_assoc (star X) X, k,
      mul_zero, zero_mul]
  have u := congrArg star v
  rw [star_mul, a.property.1.isSelfAdjoint.star_eq, b.property.1.isSelfAdjoint.star_eq, star_zero] at u
  exact Subtype.ext ((h.multiply (show Commute b.val a.val from u.trans v.symm)).trans u)

theorem s5 (h : Three seq) (z x y : Eff (Op H)) (hx : Compatible seq z x)
    (hy : Compatible seq z y) :
    Compatible seq z (seq x y) ∧ ∀ w, sum x y = some w → Compatible seq z w := by
  have a := (compatible_three h).mp hx
  have b := (compatible_three h).mp hy
  obtain ⟨X,_,_,k,e⟩ := shape_three h x
  have c := k _ a
  have d := c.star_star
  rw [z.property.1.isSelfAdjoint.star_eq] at d
  refine ⟨h.compat ?_,fun w hw => h.compat ?_⟩
  · rw [e]
    exact (c.mul_right b).mul_right d
  · rw [← sum_eq.mp hw]
    exact a.add_right b

/-- S1, S2 and S4 imply S3 and S5. -/
theorem laws_three (h : Three seq) : Laws seq := ⟨h.S1,h.S2,s3 h,h.S4,s5 h⟩

end Twist.BH
