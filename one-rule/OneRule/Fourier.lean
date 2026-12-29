/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import OneRule.Rotation

/-!
# The phase on a smaller space

If `x` vanishes on a copy of the space, its phase is `e^(i t x)`, with the `t` of `Rotation.lean`.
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
variable [Nontrivial H] [Fact (¬ FiniteDimensional ℂ H)]

/-- If `x` vanishes on a copy of the space, then the phase of `e^x` is `e^(i t x)`. -/
lemma fourier (b : Blocks H) (h : Rule s) {t : ℝ} (ht : ∀ a, h.psi a = cis t a)
    (hx : IsSelfAdjoint x) (iso : star v*v = 1) (zero : x*v = 0) :
    h.V x = E t x := by
  have a (n : ℤ) : star (v*b.i n)*(v*b.i n) = 1 := by
    rw [star_mul,← mul_assoc,mul_assoc _ (star v),iso,mul_one,b.iso]
  have c (m n : ℤ) (k : m ≠ n) : star (v*b.i m)*(v*b.i n) = 0 := by
    rw [star_mul,← mul_assoc,mul_assoc _ (star v),iso,mul_one,b.orth _ _ k]
  let r : Room H := ⟨v*b.i 0,v*b.i 1,a 0,a 1,c 0 1 (by decide)⟩
  obtain ⟨u,k⟩ := local_time b r h
  have w := char_local r h k (v*b.i 2) (a 2) (c 2 0 (by decide)) (c 2 1 (by decide))
  have e : t = u := time_inj fun y => (ht y).symm.trans (w y)
  have f (n : ℤ) : x*(v*b.i n) = 0 := by rw [← mul_assoc,zero,zero_mul]
  rw [e,k x hx (f 0) (f 1)]

end Twist.BH
