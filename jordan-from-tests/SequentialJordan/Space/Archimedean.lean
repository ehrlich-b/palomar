/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import SequentialJordan.Space.Interval

/-!
# The Archimedean property

Infima of decreasing sequences of effects make the space Archimedean: `x ≤ r • u` for all `r > 0` gives
`x ≤ 0`.
-/

@[expose] public section

universe uOct
noncomputable section
namespace Bridge

variable {W : Type uOct} [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W]
  [Module ℝ W] [IsOrderedModule ℝ W] {u : W}
structure Ready (u : W) : Prop where
  pos : 0 ≤ u
  bounds : Bounds u
  down : IntervalInf u

namespace Ready
def eps (n : ℕ) : ℝ := 1 / (2 * (n+1:ℝ))
lemma eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity
lemma eps_le (n : ℕ) : eps n ≤ 1/2 := by
  unfold eps
  apply one_div_le_one_div_of_le (by norm_num)
  linarith [Nat.cast_nonneg (α:=ℝ) n]
lemma eps_decr (n : ℕ) : eps (n+1) ≤ eps n := by
  unfold eps
  apply one_div_le_one_div_of_le (by positivity)
  push_cast
  linarith
lemma eps_half (n : ℕ) : eps (2*n+1) + eps (2*n+1) = eps n := by
  unfold eps
  push_cast
  field_simp
  ring

variable (H : Ready u)
include H
lemma scalar (r t : ℝ) (h : r ≤ t) : r • u ≤ t • u :=
  smul_le_smul_of_nonneg_right h H.pos

/-- Take the infimum above half the unit. Doubling the excess still gives a lower bound. -/
theorem half {z : W} (hz : 0 ≤ z)
    (h : ∀ n, z ≤ (1/2:ℝ) • u + eps n • u) : z ≤ (1/2:ℝ) • u := by
  let c := (1/2:ℝ) • u
  let f := fun n => c + eps n • u
  have cp : 0 ≤ c := smul_nonneg (by norm_num) H.pos
  have fp : ∀ n, c ≤ f n := fun n => le_add_of_nonneg_right (smul_nonneg (eps_pos n).le H.pos)
  have fu : ∀ n, f n ≤ u := by
    intro n
    exact (add_le_add le_rfl (H.scalar _ _ (eps_le n)) : f n ≤ c + c).trans_eq
      (by unfold c; module)
  obtain ⟨d,_,lo,hi⟩ := H.down f (fun n => ⟨cp.trans (fp n),fu n⟩)
    (fun n => add_le_add le_rfl (H.scalar _ _ (eps_decr n)))
  have cd := hi c ⟨cp,(fp 0).trans (fu 0)⟩ fp
  have ll : ∀ n, d+d-c ≤ f n := by
    intro n
    rw [sub_le_iff_le_add]
    apply (add_le_add (lo (2*n+1)) (lo (2*n+1))).trans_eq
    change (c + _)+(c + _) = (c + _) + c
    rw [← eps_half n,add_smul]
    abel
  have dl : d+d-c ≤ d :=
    hi _ ⟨sub_nonneg.mpr (cd.trans (le_add_of_nonneg_right (cp.trans cd))),
      (ll 0).trans (fu 0)⟩ ll
  exact (hi z ⟨hz,(h 0).trans (fu 0)⟩ h).trans
    (add_le_add_iff_left d |>.mp (sub_le_iff_le_add.mp dl))

/-- The test point can be incomparable with zero. First move a small copy above zero. -/
theorem arch {x : W} (hx : ∀ r : ℝ, 0 < r → x ≤ r • u) : x ≤ 0 := by
  obtain ⟨b,p,q⟩ := H.bounds (-x)
  let t : ℝ := 1 / (2*(b+1))
  have pt : 0 < t := by unfold t; positivity
  have tb : t*b ≤ 1/2 := by
    unfold t
    field_simp
    linarith
  have h1 : -(t • x) ≤ (1/2:ℝ) • u := by
    rw [← smul_neg]
    refine (smul_le_smul_of_nonneg_left q pt.le).trans ?_
    rw [smul_smul]
    exact H.scalar _ _ tb
  have h2 : ∀ n, t • x ≤ eps n • u := by
    intro n
    have k := smul_le_smul_of_nonneg_left (hx (eps n / t) (div_pos (eps_pos n) pt)) pt.le
    rwa [smul_smul,mul_div_cancel₀ _ pt.ne'] at k
  have k := H.half (show 0 ≤ (1/2:ℝ) • u + t • x by
    rw [← sub_neg_eq_add]; exact sub_nonneg.mpr h1)
    (fun n => add_le_add le_rfl (h2 n))
  have h3 : t • x ≤ 0 := by
    apply (add_le_add_iff_left ((1/2:ℝ) • u)).mp
    rwa [add_zero]
  have j := smul_le_smul_of_nonneg_left h3 (inv_pos.mpr pt).le
  rwa [smul_smul,inv_mul_cancel₀ pt.ne',one_smul,smul_zero] at j

theorem inf_unit : IsGLB (Set.range fun n : ℕ => (1 / ((n:ℝ)+1)) • u) 0 := by
  constructor
  · rintro _ ⟨n,rfl⟩
    exact smul_nonneg (by positivity) H.pos
  · intro x hx
    apply H.arch
    intro r p
    obtain ⟨k,hk,hr⟩ := small p
    exact (hx (Set.mem_range_self k)).trans (H.scalar _ _
      ((one_div_le_one_div_of_le (by positivity) (by linarith : (k:ℝ) ≤ k+1)).trans hr))
end Ready

theorem ready {E : Type uOct} [TauCeti.EffectAlgebra E] [Action E] (sc : CountableInf E) :
    Ready (V.emb (1:E)) :=
  ⟨V.emb_pos _,V.bound,(algebraic E).1.down sc⟩
end Bridge
