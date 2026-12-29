/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Lp.lpHolder
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import OneRule.Blocks
public import OneRule.Corner

/-!
# One real number for all phases

Moving each copy to the next, and multiplying copy `n` by `e^(i n x)`, shows that the phases of all
effects come from one real number `t` (`Twist.BH.rotation`). No continuity in the effect is assumed.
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
set_option maxHeartbeats 220000

namespace Blocks
variable (b : Blocks H)

lemma extL (k : ∀ n, star (b.i n)*x = star (b.i n)*y) : x = y := by
  apply star_injective
  apply b.ext
  intro n
  simpa only [star_mul,star_star] using congrArg star (k n)

lemma adj {T : ℤ → Op H} (k : ∀ n, x * b.i n = b.i n * T n) (m : ℤ) :
    star (b.i m) * x = T m * star (b.i m) := by
  apply b.ext
  intro n
  rw [mul_assoc,k,← mul_assoc,mul_assoc (T m)]
  by_cases r : m = n
  · subst n; rw [b.iso,one_mul,mul_one]
  · rw [b.orth m n r,zero_mul,mul_zero]

lemma starD {T : ℤ → Op H} (k : ∀ n, x * b.i n = b.i n * T n) (m : ℤ) :
    star x * b.i m = b.i m * star (T m) := by
  simpa only [star_mul,star_star] using congrArg star (b.adj k m)

lemma amp (x : Op H) : ∃ a, (∀ n, a*b.i n = b.i n*x) ∧ Commute a b.S := by
  obtain ⟨a,k⟩ := b.diag (fun _ => x) ‖x‖ (norm_nonneg _) (fun _ => le_rfl)
  refine ⟨a,k,b.ext fun n => ?_⟩
  rw [mul_assoc,b.shift,k,mul_assoc,k,← mul_assoc,b.shift]

/-- The unitary that multiplies copy `n` by `e^(i n x)`. -/
lemma gauge [Nontrivial H] (hx : IsSelfAdjoint x) :
    ∃ d : Op H, d ∈ unitary (Op H) ∧ ∀ n, d*b.i n = b.i n * E n x := by
  obtain ⟨d,k⟩ := b.diag (fun n => E n x) 1 zero_le_one (fun n =>
    (CStarRing.norm_of_mem_unitary (E := Op H) (U := E n x) (Eunit (n:ℝ) hx)).le)
  refine ⟨d,⟨b.ext fun n => ?_, b.ext fun n => ?_⟩,k⟩
  · rw [mul_assoc,k,← mul_assoc,b.starD (T := fun n => E n x) k,mul_assoc,(Eunit (n:ℝ) hx).1,mul_one,one_mul]
  · rw [mul_assoc,b.starD (T := fun n => E n x) k,← mul_assoc,k,mul_assoc,(Eunit (n:ℝ) hx).2,mul_one,one_mul]

lemma gauge_shift {a d : Op H} (k : ∀ n, a*b.i n = b.i n*x)
    (l : ∀ n, d*b.i n = b.i n * E n x) : d*b.S = E 1 a*b.S*d := by
  apply b.ext
  intro n
  rw [mul_assoc,b.shift,l,mul_assoc,l,← mul_assoc _ (b.i n),mul_assoc _ b.S,
    b.shift,Einter _ (k _),mul_assoc]
  push_cast
  rw [add_comm (n:ℝ),Etime]

variable [Nontrivial H] [Fact (¬ FiniteDimensional ℂ H)]
variable (r : Room H) (h : Rule s) (t : ℝ)

omit [Fact (¬ FiniteDimensional ℂ H)] in
lemma entry (hy : IsSelfAdjoint y) (bc : ∀ a, Commute a b.S → Commute a y) :
    ∃ m : ℤ, let g := star (b.i m) * r.W h t y * b.i 0
             g ≠ 0 ∧ ∀ x, Commute g x := by
  have ne : ∃ m, star (b.i m) * r.W h t y * b.i 0 ≠ 0 := by
    by_contra! k
    have a := b.extL (x := r.W h t y * b.i 0) (y := 0) (fun m => by
      rw [← mul_assoc,k,mul_zero])
    have e := r.Winj h t hy a
    have g := b.iso 0
    rw [e,mul_zero] at g
    exact zero_ne_one g
  obtain ⟨m,hm⟩ := ne
  refine ⟨m,hm,fun x => ?_⟩
  obtain ⟨a,k,c⟩ := b.amp x
  have w := r.Winter h t hy hy (bc a c).symm.eq
  rw [Commute,SemiconjBy,mul_assoc,← k,mul_assoc,← mul_assoc _ a,w,← mul_assoc,← mul_assoc,
    b.adj (T := fun _ => x) k]
  simp only [mul_assoc]

/-- If `d` moves the shift `S` to `e^(i a) S`, then the quotient `W` moves in the same way. This
compares `W` at the shift with `W` at `e^(i a) S`. -/
lemma rotate (dt : h.psi tau = cis t tau) (hy : IsSelfAdjoint y) (ey : E 1 y = b.S)
    (bc : ∀ a, Commute a b.S → Commute a y) {a d : Op H}
    (ha : IsSelfAdjoint a) (c : Commute a b.S)
    (ud : d ∈ unitary (Op H)) (g : d*b.S = E 1 a*b.S*d) :
    d*r.W h t y = r.W h t a * r.W h t y * d := by
  let z := d*y*star d
  have e : z*d = d*y := by unfold z; rw [mul_assoc,ud.1,mul_one]
  have ac := bc a c
  have l : E 1 z = E 1 (a+y) := by
    have u : IsUnit d := @Unitary.isUnit_coe _ _ _ ⟨_,ud⟩
    apply u.mul_right_cancel
    rw [Einter _ e,Eadd _ ac,ey,g]
  have co : Commute (a+y) (E 1 z) := by
    rw [l]
    exact ((Commute.refl _).smul_right _).exp_right
  have sy : Commute (star d*(a+y)*d) b.S := by
    have m : d*b.S = E 1 z * d := by rw [Einter _ e,ey]
    have n : star d*E 1 z = b.S*star d := by
      calc
        _ = star d*(E 1 z * d)*star d := by simp only [mul_assoc,ud.2,mul_one]
        _ = _ := by rw [← m,← mul_assoc,ud.1,one_mul]
    rw [Commute,SemiconjBy,mul_assoc,m,mul_assoc,← mul_assoc (a+y),co.eq,
      ← mul_assoc,← mul_assoc,n]; simp only [mul_assoc]
  have cz : Commute z (a+y) := by
    have w := congrArg (fun v => d*v*star d) (bc _ sy).eq
    have f : d*(star d*(a+y)*d) = (a+y)*d := by rw [← mul_assoc,← mul_assoc,ud.2,one_mul]
    have k : star d*(a+y)*d*star d = star d*(a+y) := by rw [mul_assoc,ud.2,mul_one]
    rw [← mul_assoc d _ y,f,← mul_assoc d y, mul_assoc (d*y), k] at w
    unfold z
    simpa only [Commute,SemiconjBy,mul_assoc] using w.symm
  have hz : IsSelfAdjoint z := hy.conjugate d
  rw [← r.Winter h t hz hy e,r.Weq h t dt hz (ha.add hy) cz l,r.Wadd h t ha hy ac]

include b in
/-- The quotient is `e^(i m x)` with one integer `m` for all `x`. -/
lemma joint (dt : h.psi tau = cis t tau) :
    ∃ m : ℤ, ∀ x : Op H, IsSelfAdjoint x → r.W h t x = E m x := by
  obtain ⟨y,hy,ey,bc⟩ := uni_log b.unit
  obtain ⟨m,nz,mc⟩ := b.entry r h t hy bc
  refine ⟨m,fun x hx => ?_⟩
  obtain ⟨a,k,c⟩ := b.amp x
  have ha : IsSelfAdjoint a := b.ext fun n => by
    rw [b.starD (T := fun _ => x) k,hx.star_eq,k]
  obtain ⟨d,ud,l⟩ := b.gauge hx
  have f := b.rotate r h t dt hy ey bc ha c ud (b.gauge_shift k l)
  have w (n : ℤ) := r.Winter h t ha hx (k n)
  let g := star (b.i m) * r.W h t y * b.i 0
  have eq : E m x * g = r.W h t x * g := by
    have z := congrArg (fun v => star (b.i m)*v*b.i 0) f
    have l0 : d*b.i 0 = b.i 0 := by rw [l]; simp [E,exp_zero]
    rw [← mul_assoc _ d,b.adj (T := fun n => E n x) l,← mul_assoc _ _ d,mul_assoc _ d,l0,
      ← mul_assoc _ (r.W h t a),b.adj (T := fun _ => r.W h t x) w] at z
    simpa only [g,mul_assoc] using z
  by_contra fail
  apply nz
  apply prime_op (a := r.W h t x - E m x) _ (sub_ne_zero.mpr fail)
  intro v
  change (r.W h t x - E m x) * v * g = 0
  have cg : Commute g v := mc v
  rw [mul_assoc,← cg.eq,← mul_assoc,sub_mul,eq,sub_self,zero_mul]
end Blocks

def Blocks.room (b : Blocks H) : Room H :=
  ⟨b.i 0,b.i 1,b.iso _,b.iso _,b.orth _ _ (by decide)⟩

variable [Nontrivial H] [Fact (¬ FiniteDimensional ℂ H)]
variable (b : Blocks H) (r : Room H) (h : Rule s)

include b r h in
lemma local_time :
    ∃ t : ℝ, ∀ x : Op H, IsSelfAdjoint x → x*r.i = 0 → x*r.j = 0 → h.V x = E t x := by
  obtain ⟨t,dt⟩ := h.angle
  obtain ⟨m,k⟩ := b.joint r h t dt
  refine ⟨m+t,fun x hx e f => ?_⟩
  have w := k x hx
  rw [r.restriction h t hx e f,Rule.D] at w
  rw [Etime,← w,mul_assoc,Ecancel,mul_one]

/-- If the phase of `e^x` is `e^(i t x)` whenever `x` vanishes on two given copies of the space,
then `psi a = e^(i t a)`. -/
lemma char_local {t : ℝ} (k : ∀ x : Op H, IsSelfAdjoint x → x*r.i = 0 →
    x*r.j = 0 → h.V x = E t x) (v : Op H) (hv : star v*v = 1)
    (e : star v*r.i = 0) (f : star v*r.j = 0) (a : ℝ) : h.psi a = cis t a := by
  let p := v*star v
  have hp : IsStarProjection p := ⟨by
      rw [IsIdempotentElem]; unfold p; rw [← mul_assoc,mul_assoc v,hv,mul_one],
    by rw [IsSelfAdjoint,star_mul,star_star]⟩
  have j : p*r.j = 0 := by unfold p; rw [mul_assoc,f,mul_zero]
  have n : p ≠ 1 := fun l => r.nj (by rwa [l,one_mul] at j)
  have m : p ≠ 0 := by
    intro l
    have z := mul_star_self_eq_zero.mp l
    rw [z,mul_zero] at hv
    exact zero_ne_one hv
  have w := h.V_smul_proj a hp n
  rw [k _ (Rule.scalar_sa hp a) (by unfold p; rw [smul_mul_assoc,mul_assoc,e,mul_zero,smul_zero])
    (by rw [smul_mul_assoc,j,smul_zero]),Epoint t (a := a)
    (by rw [smul_mul_assoc,hp.isIdempotentElem.eq])] at w
  exact smul_left_injective ℂ m w.symm

include b h in
/-- There is one real `t` with `psi a = e^(i t a)` for all `a`. -/
lemma rotation : ∃ t : ℝ, ∀ a, h.psi a = cis t a := by
  obtain ⟨t,k⟩ := local_time b b.room h
  exact ⟨t,char_local b.room h k (b.i 2) (b.iso 2)
    (b.orth 2 0 (by decide)) (b.orth 2 1 (by decide))⟩

lemma time_inj {t u : ℝ} (e : ∀ a, cis t a = cis u a) : t = u := by
  by_contra l
  have g := Complex.exp_eq_exp_iff_exp_sub_eq_one.mp (e (Real.pi / (t-u)))
  rw [← sub_mul,← sub_mul,← Complex.ofReal_sub,mul_right_comm,← Complex.ofReal_mul,
    mul_div_cancel₀ _ (sub_ne_zero.mpr l),Complex.exp_pi_mul_I] at g
  norm_num at g

end Twist.BH
