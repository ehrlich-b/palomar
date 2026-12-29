/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Lp.lpHolder
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import OneRule.Period

/-!
# Working inside one copy

The quotient `D` from `Period.lean` for an operator that lives on one of two orthogonal copies of
the space.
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

/-- Two orthogonal copies of `H` in `H`, given by the isometries `i` and `j`. -/
structure Room (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  i : Op H
  j : Op H
  iso : star i*i = 1
  spare : star j*j = 1
  apart : star i*j = 0

namespace Room
variable (r : Room H)
/-- The operator `x`, acting on the first copy only. -/
def L (x : Op H) := r.i*x*star r.i
lemma app (x : Op H) : r.L x * r.i = r.i*x := by
  rw [L,mul_assoc,r.iso,mul_one]
lemma kill (x : Op H) : r.L x * r.j = 0 := by
  rw [L,mul_assoc,r.apart,mul_zero]
lemma add (x y : Op H) : r.L (x+y) = r.L x + r.L y := by rw [L,L,L,mul_add,add_mul]
lemma mul (x y : Op H) : r.L (x*y) = r.L x * r.L y := by
  rw [show r.L y = r.i*y*star r.i by rfl,← mul_assoc,← mul_assoc,r.app,L,mul_assoc r.i x]
lemma sa (hx : IsSelfAdjoint x) : IsSelfAdjoint (r.L x) := hx.conjugate _
lemma comm (c : Commute x y) : Commute (r.L x) (r.L y) := by
  rw [Commute,SemiconjBy,← r.mul,← r.mul,c.eq]

lemma liftE (t : ℝ) (x : Op H) :
    E t (r.L x) = r.L (E t x) + (1-r.i*star r.i) := by
  have g : r.L x*(1-r.i*star r.i) = 0 := by
    rw [mul_sub,mul_one,← mul_assoc,r.app]; exact sub_self _
  have k := Efix t g
  rw [mul_sub,mul_one,← mul_assoc,Einter t (r.app x)] at k
  rw [show r.L (E t x) = r.i*E t x*star r.i by rfl,add_comm,← k,sub_add_cancel]

variable [Nontrivial H]
lemma nj : r.j ≠ 0 := fun e => one_ne_zero (r.spare.symm.trans (by rw [e,mul_zero]))
omit [Nontrivial H] in
lemma cancel {a b : Op H} (e : r.i*a = r.i*b) : a = b := by
  simpa only [← mul_assoc,r.iso,one_mul] using congrArg (star r.i * ·) e

variable [Fact (¬ FiniteDimensional ℂ H)]
/-- The quotient `D` for `x` acting on the first copy only. -/
def W (h : Rule s) (t : ℝ) (x : Op H) := star r.i * h.D t (r.L x) * r.i
variable (h : Rule s) (t : ℝ)

omit [Fact (¬ FiniteDimensional ℂ H)] in
lemma actW (hx : IsSelfAdjoint x) : r.i*r.W h t x = h.D t (r.L x)*r.i := by
  have w := h.Dcomm t (r.sa hx) (r.comm (Commute.one_left x))
  rw [W,← mul_assoc,← mul_assoc, show r.i*star r.i = r.L 1 by rw [L,mul_one],
    w.eq,mul_assoc,r.app,mul_one]

omit [Fact (¬ FiniteDimensional ℂ H)] in
lemma Wadd (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) (c : Commute x y) :
    r.W h t (x+y) = r.W h t x * r.W h t y := by
  apply r.cancel
  rw [r.actW h t (hx.add hy), r.add, h.Dadd t (r.sa hx) (r.sa hy) (r.comm c)
    r.nj (r.kill _) (r.kill _), ← mul_assoc r.i,r.actW h t hx,
    mul_assoc, mul_assoc _ r.i,r.actW h t hy]

omit [Fact (¬ FiniteDimensional ℂ H)] in
lemma Winter (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) (f : x*v = v*y) :
    r.W h t x*v = v*r.W h t y := by
  have e := h.Dinter t (r.sa hx) (r.sa hy) r.spare (r.kill _) (r.kill _)
    (v := r.L v) (by rw [← r.mul,← r.mul,f])
  apply r.cancel
  rw [← mul_assoc,r.actW h t hx,mul_assoc,← r.app,← mul_assoc,e,
    mul_assoc,← r.actW h t hy,← mul_assoc,r.app,mul_assoc]

lemma Weq (d : h.psi tau = cis t tau) (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y)
    (c : Commute x y) (l : E 1 x = E 1 y) : r.W h t x = r.W h t y := by
  have e := h.Deq d (r.sa hx) (r.sa hy) (r.comm c) r.nj (r.kill _) (r.kill _)
    (by rw [r.liftE,r.liftE,l])
  rw [W,W,e]

omit [Fact (¬ FiniteDimensional ℂ H)] in
lemma Winj (hx : IsSelfAdjoint x) (e : r.W h t x * v = 0) : v = 0 := by
  have a := congrArg (r.i * ·) e
  rw [← mul_assoc,r.actW h t hx,mul_assoc,mul_zero] at a
  have b : IsUnit (h.D t (r.L x)) := @Unitary.isUnit_coe _ _ _ ⟨_,h.Dunit t (r.sa hx)⟩
  exact r.cancel (b.mul_left_cancel (by rw [a,mul_zero,mul_zero]))

omit [Fact (¬ FiniteDimensional ℂ H)] in
lemma restriction (hx : IsSelfAdjoint x) (_e : x*r.i = 0) (f : x*r.j = 0) :
    r.W h t x = h.D t x :=
  r.cancel ((r.actW h t hx).trans
    (h.Dinter t (r.sa hx) hx r.spare (r.kill x) f (r.app x)))

end Room
end Twist.BH
