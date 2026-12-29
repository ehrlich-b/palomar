/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import OneRule.Linear

/-!
# Projections compress

If `p` is a projection, then `p ∘ b = p · b · p` (`Twist.BH.Three.compress`).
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
open Filter Topology

def proj {p : A} (hp : IsStarProjection p) : Eff A := ⟨p, hp.nonneg, hp.le_one⟩

lemma support_mul {p x : A} (hp : IsStarProjection p) (hx : 0 ≤ x)
    {r : ℝ} (le : x ≤ r • p) : x * p = x := by
  have s := hp.one_sub.isSelfAdjoint
  have k := IsSelfAdjoint.conjugate_le_conjugate le s
  rw [mul_smul_comm, hp.one_sub_mul_self, smul_zero, zero_mul] at k
  have l : sqrt x * (1-p) = 0 := by
    apply star_mul_self_eq_zero.mp
    rw [star_mul, s.star_eq, (sqrt_nonneg x).isSelfAdjoint.star_eq,
      ← mul_assoc, mul_assoc (1-p), sqrt_mul_sqrt_self x hx]
    exact le_antisymm k (IsSelfAdjoint.conjugate_nonneg hx s)
  have m := congrArg (sqrt x * ·) l
  rw [← mul_assoc, sqrt_mul_sqrt_self x hx, mul_sub, mul_one, mul_zero] at m
  exact (sub_eq_zero.mp m).symm

lemma support_le {p x : A} (hp : IsStarProjection p) (hx : 0 ≤ x) (h : x ≤ 1)
    (e : x * p = x) : x ≤ p := by
  have k := congrArg star e
  rw [star_mul, hp.isSelfAdjoint.star_eq, hx.isSelfAdjoint.star_eq] at k
  have t := IsSelfAdjoint.conjugate_le_conjugate h hp.isSelfAdjoint
  rwa [k, e, mul_one, hp.isIdempotentElem.eq] at t

lemma vanish_cross {F : A →L[ℂ] A} (pos : ∀ {x}, 0 ≤ x → 0 ≤ F x)
    {q : A} (hq : IsStarProjection q) (e : F q = 0) (x : A) (hx : IsSelfAdjoint x) :
    0 ≤ F (x*q + q*x) := by
  have t : Tendsto (fun r : ℝ => r • F (x*x) + F (x*q + q*x))
      (𝓝[>] 0) (𝓝 (F (x*q + q*x))) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_id.tendsto (0 : ℝ)) (s := Set.Ioi 0)).smul
      (tendsto_const_nhds (x := F (x*x)))).add (tendsto_const_nhds (x := F (x*q + q*x)))
  apply ge_of_tendsto t
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  have u := pos (star_mul_self_nonneg (r • x + q))
  rw [star_add, star_smul, star_trivial, hx.star_eq, hq.isSelfAdjoint.star_eq,
    add_mul, mul_add, mul_add, hq.isIdempotentElem.eq, smul_mul_assoc,
    smul_mul_assoc, mul_smul_comm, mul_smul_comm, map_add, map_add, map_add,
    e, add_zero, map_smul_of_tower, map_smul_of_tower, map_smul_of_tower,
    map_smul_of_tower, ← smul_add, ← smul_add] at u
  have v := smul_nonneg (inv_nonneg.mpr hr.le) u
  rwa [inv_smul_smul₀ hr.ne', add_assoc, ← map_add] at v

lemma discard {F : A →L[ℂ] A} (pos : ∀ {x}, 0 ≤ x → 0 ≤ F x)
    {p : A} (hp : IsStarProjection p) (e : F (1-p) = 0) (x : Eff A) :
    F x.val = F (p*x.val*p) := by
  let q := 1-p
  have c := vanish_cross pos hp.one_sub e x.val x.property.1.isSelfAdjoint
  have d := vanish_cross pos hp.one_sub e (-x.val) x.property.1.isSelfAdjoint.neg
  rw [neg_mul, mul_neg, ← neg_add, map_neg, neg_nonneg] at d
  have z := le_antisymm d c
  have u := IsSelfAdjoint.conjugate_le_conjugate x.property.2 hp.one_sub.isSelfAdjoint
  rw [mul_one, hp.one_sub.isIdempotentElem.eq] at u
  have v := pos (sub_nonneg.mpr u)
  rw [map_sub, e, zero_sub, neg_nonneg] at v
  have w := le_antisymm v (pos (IsSelfAdjoint.conjugate_nonneg x.property.1 hp.one_sub.isSelfAdjoint))
  rw [show p*x.val*p = x.val - (x.val*(1-p)+(1-p)*x.val)+(1-p)*x.val*(1-p) by noncomm_ring,
    map_add, map_sub, z, w, sub_zero, add_zero]

namespace Three
variable (h : Three seq)
include h

lemma telescope {p x : Eff A} (hp : IsStarProjection p.val) (hx : x.val ≤ p.val) :
    seq x (compl p) = zero := by
  let z := (seq x (compl p)).val
  have c := (h.S4 x x rfl).1
  have recstep (n : ℕ) : ∃ y : Eff A, h.L x y.val = y.val - h.L (compl x) y.val ∧
      n • z ≤ 1 - y.val ∧ 1 - y.val ≤ n • p.val := by
    induction n with
    | zero =>
      refine ⟨one, ?_, ?_, ?_⟩
      · change h.L x 1 = 1 - h.L (compl x) 1
        rw [h.unit, h.unit]
        exact (sub_sub_cancel _ _).symm
      · simp [one]
      · simp [one]
    | succ n ih =>
      obtain ⟨y, ey, lo, hi⟩ := ih
      have hy := support_mul hp (sub_nonneg.mpr y.property.2)
        (r := (n : ℝ)) (by rwa [Nat.cast_smul_eq_nsmul])
      have hy' := support_le hp (sub_nonneg.mpr y.property.2) (sub_le_self _ y.property.1) hy
      have hz : z ≤ h.L x y.val := (h.onE x (compl p)).symm.trans_le
        (h.mono _ (sub_le_comm.mp hy'))
      have hb : h.L x y.val ≤ p.val := (h.onE x _).trans_le ((h.le x y).trans hx)
      refine ⟨seq (compl x) y, ?_, ?_, ?_⟩
      · rw [← h.onE, h.swap c, ey, map_sub]
      · rw [succ_nsmul, ← h.onE]
        exact (add_le_add lo hz).trans_eq (by rw [ey]; abel)
      · rw [succ_nsmul, ← h.onE]
        exact (show 1 - h.L (compl x) y.val = 1 - y.val + h.L x y.val by rw [ey]; abel).trans_le (add_le_add hi hb)
  apply Subtype.ext
  change z = 0
  by_contra ne
  obtain ⟨n, hn⟩ := exists_nat_gt (‖(1 : A)‖ / ‖z‖)
  obtain ⟨y, _, lo, _⟩ := recstep n
  have t := CStarAlgebra.norm_le_norm_of_le_of_nonneg (lo.trans (sub_le_self 1 y.property.1))
    (nsmul_nonneg (seq x (compl p)).property.1 n)
  rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)] at t
  exact ((div_lt_iff₀ (norm_pos_iff.mpr ne)).mp hn).not_ge t

omit h in
lemma cc (x : Eff A) : compl (compl x) = x := Subtype.ext (sub_sub_cancel _ _)

lemma face {p x : Eff A} (hp : IsStarProjection p.val) (hx : x.val ≤ p.val) :
    Compatible seq x (compl p) ∧ Compatible seq x p ∧ seq p x = x := by
  have a := h.telescope hp hx
  have b := h.telescope (x := compl p) (p := compl p) hp.one_sub le_rfl
  rw [cc] at b
  have c : seq (compl p) x = zero := by
    apply Subtype.ext
    refine le_antisymm ?_ (seq _ _).property.1
    rw [← h.onE]
    exact (h.mono _ hx).trans_eq ((h.onE _ _).trans (congrArg Subtype.val b))
  have d : Compatible seq x (compl p) := a.trans c.symm
  have e := (h.S4 _ _ d).1
  rw [cc] at e
  refine ⟨d, e, (Eq.symm e).trans (Subtype.ext ?_)⟩
  have z := h.flip x p
  rw [a] at z
  exact (sub_eq_zero.mp z.symm).symm

/-- If `p` is a projection, then `p ∘ b = p · b · p`. -/
theorem compress {p : Eff A} (hp : IsStarProjection p.val) (b : Eff A) :
    (seq p b).val = p.val * b.val * p.val := by
  have e : h.L p (1 - p.val) = 0 :=
    (h.onE p (compl p)).trans (congrArg Subtype.val (h.telescope hp le_rfl))
  have hb := IsSelfAdjoint.conjugate_le_conjugate b.property.2 hp.isSelfAdjoint
  rw [mul_one, hp.isIdempotentElem.eq] at hb
  let x : Eff A := ⟨_, IsSelfAdjoint.conjugate_nonneg b.property.1 hp.isSelfAdjoint,
    hb.trans p.property.2⟩
  rw [← h.onE, discard (h.pos p) hp e b]
  exact (h.onE p x).trans (congrArg Subtype.val (h.face hp hb).2.2)

lemma compressL {p : Eff A} (hp : IsStarProjection p.val) (x : A) :
    h.L p x = p.val * x * p.val :=
  extE (F := h.L p) (G := mulLeftRight ℂ A p.val p.val)
    (fun y => (h.onE p y).trans (h.compress hp y)) x

end Three
end Twist.BH
