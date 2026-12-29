/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import OneRule.Compress

/-!
# Commuting effects multiply

If `a b = b a`, then `a ∘ b = a · b` (`Twist.BH.Three.multiply`), so `a` and `b` are compatible. The
proof approximates an effect by sums of projections that commute with it.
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

lemma support {x : Op H} (hx : IsSelfAdjoint x) :
    ∃ p : Op H, IsStarProjection p ∧ x * p = x ∧ (∀ b, b*x = 0 → b*p = 0) ∧
    ∀ c, Commute c x → Commute c p := by
  let K := x.range.topologicalClosure
  have : CompleteSpace K := x.range.isClosed_topologicalClosure.completeSpace_coe
  let p := K.starProjection
  have hp : IsStarProjection p := isStarProjection_starProjection
  have l : p*x = x := ContinuousLinearMap.ext fun v => Submodule.starProjection_eq_self_iff.mpr
    (x.range.le_topologicalClosure (LinearMap.mem_range_self _ v))
  have r := congrArg star l
  rw [star_mul, hx.star_eq, hp.isSelfAdjoint.star_eq] at r
  have ann (b : Op H) (e : b*x = 0) : b*p = 0 := by
    have k : K ≤ b.ker := by
      refine x.range.topologicalClosure_minimal ?_ b.isClosed_ker
      rintro _ ⟨v, rfl⟩
      exact DFunLike.congr_fun e v
    exact ContinuousLinearMap.ext fun v => k (K.starProjection_apply_mem v)
  refine ⟨p, hp, r, ann, fun c hc => ?_⟩
  have inv (b : Op H) (hb : Commute b x) : p*b*p = b*p := by
    have e := ann (b-p*b) (by rw [sub_mul, mul_assoc, hb.eq, ← mul_assoc, l, sub_self])
    rwa [sub_mul, sub_eq_zero, eq_comm] at e
  have hs := hc.star_star
  rw [hx.star_eq] at hs
  have e := congrArg star (inv _ hs)
  rw [star_mul, star_mul, star_mul, star_star, hp.isSelfAdjoint.star_eq, ← mul_assoc] at e
  exact (inv c hc).symm.trans e

/-- Strict threshold cut. No spectral measure is needed. -/
lemma cut (x : Eff (Op H)) (r : ℝ) :
    ∃ p : Op H, IsStarProjection p ∧ (∀ c, Commute c x.val → Commute c p) ∧
      r • p ≤ x.val * p ∧ x.val * (1-p) ≤ r • (1-p) := by
  let t := x.val - r • (1 : Op H)
  have ht : IsSelfAdjoint t := x.property.1.isSelfAdjoint.sub (IsSelfAdjoint.smul (show IsSelfAdjoint r from star_trivial _) (IsSelfAdjoint.one _))
  obtain ⟨p,hp,ep,ann,comm⟩ := support (CFC.posPart_nonneg t).isSelfAdjoint
  have k := ann t⁻ (CFC.negPart_mul_posPart t)
  have e : t*p = t⁺ := by
    calc
      _ = (t⁺ - t⁻)*p := by rw [CFC.posPart_sub_negPart t ht]
      _ = _ := by rw [sub_mul, ep, k, sub_zero]
  have f : t*(1-p) = -t⁻ := by
    rw [mul_sub, mul_one, e]
    exact sub_eq_iff_eq_add.mpr (by rw [add_comm, ← sub_eq_add_neg, CFC.posPart_sub_negPart _ ht])
  refine ⟨p,hp,fun c hc => comm c
    (((hc.sub_right ((Commute.one_right c).smul_right r)).symm.cfcₙ_real _).symm), ?_, ?_⟩
  · have u := (CFC.posPart_nonneg t).trans_eq e.symm
    unfold t at u
    rwa [sub_mul, smul_mul_assoc, one_mul, sub_nonneg] at u
  · have u := f.trans_le (neg_nonpos.mpr (CFC.negPart_nonneg _))
    unfold t at u
    rwa [sub_mul, smul_mul_assoc, one_mul, sub_nonpos] at u

lemma part_le {p x : A} (hp : IsStarProjection p) (hx : x ≤ 1) (c : Commute x p) :
    x*p ≤ p := by
  have k := IsSelfAdjoint.conjugate_le_conjugate hx hp.isSelfAdjoint
  rwa [← c.eq, mul_assoc, hp.isIdempotentElem.eq, mul_one, hp.isIdempotentElem.eq] at k

lemma digit (x : Eff (Op H)) :
    ∃ p : Op H, IsStarProjection p ∧ (∀ c, Commute c x.val → Commute c p) ∧
      ∃ y : Eff (Op H), x.val = (1/2 : ℝ) • (p + y.val) := by
  obtain ⟨p,hp,k,l,u⟩ := cut x (1/2)
  have c := k _ (.refl _)
  have d := (Commute.one_right _).sub_right c
  have m : x.val * p + x.val * (1-p) = x.val := by noncomm_ring
  have b : (1/2 : ℝ) • p ≤ x.val := by
    exact l.trans ((le_add_of_nonneg_right (d.mul_nonneg x.property.1 hp.one_sub.nonneg)).trans_eq m)
  have a : x.val ≤ (1/2 : ℝ) • p + (1/2 : ℝ) • (1 : Op H) :=
    m.symm.trans_le ((add_le_add (part_le hp x.property.2 c) u).trans_eq (by module))
  have e : x.val+x.val-p ≤ 1 := by
    rw [sub_le_iff_le_add]
    exact (add_le_add a a).trans_eq (by module)
  have f : p ≤ x.val+x.val := (show p = (1/2 : ℝ) • p + (1/2 : ℝ) • p by module).trans_le (add_le_add b b)
  refine ⟨p,hp,k,⟨_, sub_nonneg.mpr f, e⟩,?_⟩
  dsimp
  module

def commutingProjs (a : Op H) := {p : Op H | IsStarProjection p ∧ Commute a p}

def familyProjs (S : Set (Op H)) :=
  {p : Op H | IsStarProjection p ∧ ∀ a ∈ S, Commute a p}

lemma binary_approx (S : Set (Op H)) (n : ℕ) (x : Eff (Op H))
    (c : ∀ a ∈ S, Commute a x.val) :
    ∃ b ∈ Submodule.span ℝ (familyProjs S), ‖x.val-b‖ ≤ (1/2 : ℝ)^n := by
  induction n generalizing x with
  | zero =>
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [sub_zero, pow_zero]
    exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ x.property.1).mpr x.property.2
  | succ n ih =>
    obtain ⟨p,hp,k,y,e⟩ := digit x
    have g (a) (ha : a ∈ S) : Commute a y.val := by
      have t := c a ha
      rw [e] at t
      have f : Commute a (p + y.val) := by
        apply smul_right_injective (Op H) (show (1/2 : ℝ) ≠ 0 by norm_num)
        simpa only [smul_mul_assoc, mul_smul_comm] using t.eq
      simpa only [add_sub_cancel_left] using f.sub_right (k _ (c a ha))
    obtain ⟨b,hb,eb⟩ := ih y g
    let V := Submodule.span ℝ (familyProjs S)
    refine ⟨_, V.smul_mem (1/2 : ℝ) (V.add_mem (show p ∈ V from Submodule.subset_span ⟨hp,fun a ha => k a (c a ha)⟩) hb),?_⟩
    rw [e, ← smul_sub, add_sub_add_left_eq_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2),
      pow_succ', mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 1/2)]
    exact eb

lemma family_density {S : Set (Op H)} {x : Op H} (hx : IsSelfAdjoint x)
    (c : ∀ a ∈ S, Commute a x) :
    x ∈ (Submodule.span ℝ (familyProjs S)).topologicalClosure := by
  let V := (Submodule.span ℝ (familyProjs S)).topologicalClosure
  have pos (z : Op H) (hz : 0 ≤ z) (cz : ∀ a ∈ S, Commute a z) : z ∈ V := by
    by_cases he : z = 0
    · rw [he]; exact V.zero_mem
    have hp := norm_pos_iff.mpr he
    have hu : ‖‖z‖⁻¹ • z‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
    have hk := smul_nonneg (inv_nonneg.mpr hp.le) hz
    let w : Eff (Op H) := ⟨_, hk, (CStarAlgebra.norm_le_one_iff_of_nonneg _ hk).mp hu⟩
    have m : ‖z‖⁻¹ • z ∈ V := by
      apply Metric.mem_closure_iff.mpr
      intro r hr
      obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1/2 : ℝ) < 1)
      obtain ⟨b,hb,k⟩ := binary_approx S n w (fun a ha => (cz a ha).smul_right _)
      exact ⟨b,hb,by rw [dist_eq_norm]; exact k.trans_lt hn⟩
    simpa only [smul_inv_smul₀ hp.ne'] using V.smul_mem ‖z‖ m
  rw [← CFC.posPart_sub_negPart x hx]
  exact V.sub_mem (pos x⁺ (CFC.posPart_nonneg _) fun a ha => ((c a ha).symm.cfcₙ_real _).symm)
    (pos x⁻ (CFC.negPart_nonneg _) fun a ha => ((c a ha).symm.cfcₙ_real _).symm)

lemma real_density {a x : Op H} (hx : IsSelfAdjoint x) (c : Commute a x) :
    x ∈ (Submodule.span ℝ (commutingProjs a)).topologicalClosure := by
  simpa only [familyProjs, Set.mem_singleton_iff, forall_eq, commutingProjs] using
    family_density (S := {a}) hx (by simpa using c)

lemma density {a x : Op H} (ha : IsSelfAdjoint a) (c : Commute a x) :
    x ∈ (Submodule.span ℂ (commutingProjs a)).topologicalClosure := by
  let V := (Submodule.span ℂ (commutingProjs a)).topologicalClosure
  have m : (Submodule.span ℝ (commutingProjs a)).topologicalClosure ≤ V.restrictScalars ℝ := by
    apply Submodule.topologicalClosure_minimal
    · exact Submodule.span_le.mpr fun _ hp =>
        (Submodule.span ℂ (commutingProjs a)).le_topologicalClosure (Submodule.subset_span hp)
    · exact Submodule.isClosed_topologicalClosure _
  have d := c.star_star
  rw [ha.star_eq] at d
  rw [← realPart_add_I_smul_imaginaryPart x]
  refine V.add_mem (m (real_density (ℜ x).property ?_))
    (V.smul_mem _ (m (real_density (ℑ x).property ?_)))
  · rw [realPart_apply_coe]
    exact (c.add_right d).smul_right _
  · rw [imaginaryPart_apply_coe]
    exact ((c.sub_right d).smul_right _).smul_right _

lemma by_projs {a x : Op H} (ha : IsSelfAdjoint a) (c : Commute a x)
    (F G : Op H →L[ℂ] Op H)
    (e : ∀ p, IsStarProjection p → Commute a p → F p = G p) : F x = G x := by
  have k : (Submodule.span ℂ (commutingProjs a)).topologicalClosure ≤ (F-G).ker :=
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr
      fun p h => sub_eq_zero.mpr (e p h.1 h.2)) (F-G).isClosed_ker
  exact sub_eq_zero.mp (k (density ha c))

namespace Three
variable (h : Three seq)
include h

lemma orth_zero {x y p : Eff A} (hp : IsStarProjection p.val)
    (hx : x.val ≤ p.val) (hy : y.val ≤ (compl p).val) : seq x y = zero := by
  apply Subtype.ext
  refine le_antisymm ?_ (seq x y).property.1
  rw [← h.onE]
  exact (h.mono _ hy).trans_eq ((h.onE x _).trans (congrArg Subtype.val (h.telescope hp hx)))

lemma compatible_part {p x y b : Eff A} (hp : IsStarProjection p.val)
    (hx : x.val ≤ p.val) (hy : y.val ≤ (compl p).val) (e : x.val + y.val = b.val) :
    Compatible seq p b := by
  have a := h.orth_zero hp hx hy
  have d := h.orth_zero (p := compl p) (y := x) hp.one_sub hy (by rwa [cc])
  have f : Compatible seq y (compl x) := (h.S4 y x (d.trans a.symm)).1
  have g : Compatible seq (compl x) (compl y) := (h.S4 _ _ (Eq.symm f)).1
  have u : seq (compl x) (compl y) = compl b := by
    apply Subtype.ext
    rw [h.flip, ← show seq y (compl x) = seq (compl x) y from f, h.flip, d]
    change 1 - x.val - (y.val - 0) = 1 - b.val
    rw [← e, sub_zero, sub_add_eq_sub_sub]
  have v := (h.S4 p x (Eq.symm (h.face hp hx).2.1)).1
  have w := (h.face (p := compl p) hp.one_sub hy).1
  rw [cc] at w
  have z := (h.S4 p y (Eq.symm w)).1
  have k : Compatible seq p (compl b) := by
    apply Subtype.ext
    rw [← h.onE, ← h.onE, ← h.unit (compl b), ← h.unit p]
    -- Avoid changing the projection parameter in the composition.
    rw [← u, ← h.comp g, h.swap v, h.swap z, h.comp g]
  simpa only [cc] using (h.S4 _ _ k).1

lemma proj_comm {b : Eff A} {p : A} (hp : IsStarProjection p) (c : Commute b.val p) :
    h.L b p = b.val * p := by
  have d := (Commute.one_right _).sub_right c
  have hx := part_le hp b.property.2 c
  have hy := part_le hp.one_sub b.property.2 d
  let x : Eff A := ⟨_, c.mul_nonneg b.property.1 hp.nonneg, hx.trans hp.le_one⟩
  let y : Eff A := ⟨_, d.mul_nonneg b.property.1 hp.one_sub.nonneg, hy.trans hp.one_sub.le_one⟩
  have v := h.compatible_part (b := b) (p := proj hp) (x := x) (y := y) hp hx hy
    (by change b.val*p + b.val*(1-p) = b.val; noncomm_ring)
  change h.L b (proj hp).val = _
  rw [h.onE, ← show seq (proj hp) b = seq b (proj hp) from v, h.compress hp]
  change p*b.val*p = _
  rw [← c.eq, mul_assoc, hp.isIdempotentElem.eq]

end Three

namespace Three
variable {s : Eff (Op H) → Eff (Op H) → Eff (Op H)} (h : Three s)
include h

theorem left_mul {b : Eff (Op H)} {x : Op H} (c : Commute b.val x) :
    h.L b x = b.val*x := by
  refine by_projs b.property.1.isSelfAdjoint c (h.L b) (mulLeftRight ℂ _ b.val 1) ?_ |>.trans (mul_one _)
  intro p hp k
  rw [h.proj_comm hp k, mulLeftRight_apply, mul_one]

/-- If `a` and `b` commute, then `a ∘ b = a · b`. -/
theorem multiply {a b : Eff (Op H)} (c : Commute a.val b.val) :
    (s a b).val = a.val*b.val := (h.onE a b).symm.trans (h.left_mul c)

/-- If `a` and `b` commute, then their order doesn't matter. -/
theorem compat {a b : Eff (Op H)} (c : Commute a.val b.val) : Compatible s a b :=
  Subtype.ext ((h.multiply c).trans (c.eq.trans (h.multiply c.symm).symm))

lemma compose {a b : Eff (Op H)} (c : Commute a.val b.val) (x : Op H) :
    h.L a (h.L b x) = h.L (s a b) x := h.comp (h.compat c) x

end Three
end Twist.BH
