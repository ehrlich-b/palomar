/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import OneRule.Separable

/-!
# The infinite-dimensional case, separable or not

Any two vectors lie in a separable infinite-dimensional closed subspace that a given effect maps
into itself. The rule restricts to it, so the separable case decides every matrix element
(`Twist.BH.unique_all`). The laws S1, S2 and S4 are enough (`Twist.BH.all_three`).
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

namespace Slice
variable {K : Submodule ℂ H} [CompleteSpace K]

/-- An operator on the subspace `K`, extended by 0. -/
def up (K : Submodule ℂ H) [CompleteSpace K] (a : Op K) : Op H :=
  K.subtypeL.comp (a.comp K.orthogonalProjectionOnto)
def dn (K : Submodule ℂ H) [CompleteSpace K] (a : Op H) : Op K :=
  K.orthogonalProjectionOnto.comp (a.comp K.subtypeL)

omit [CompleteSpace H] in
lemma up_one : up K 1 = K.starProjection := rfl
omit [CompleteSpace H] in
lemma dn_one : dn K 1 = 1 := ContinuousLinearMap.ext fun x =>
  orthogonalProjectionOnto_mem_subspace_eq_self x
omit [CompleteSpace H] in
lemma dn_up (a : Op K) : dn K (up K a) = a := by
  apply ContinuousLinearMap.ext
  intro y
  change K.orthogonalProjectionOnto (a (K.orthogonalProjectionOnto (y:H)) : H) = a y
  rw [orthogonalProjectionOnto_mem_subspace_eq_self,orthogonalProjectionOnto_mem_subspace_eq_self]
omit [CompleteSpace H] in
lemma up_dn (a : Op H) : up K (dn K a) = K.starProjection*a*K.starProjection := rfl
omit [CompleteSpace H] in
lemma up_add (a b : Op K) : up K (a+b) = up K a + up K b := rfl
omit [CompleteSpace H] in
lemma up_sub (a b : Op K) : up K (a-b) = up K a - up K b := rfl

lemma up_pos {a : Op K} (ha : 0 ≤ a) : 0 ≤ up K a := by
  rw [nonneg_iff_isPositive] at ha ⊢
  have t := ha.conj_adjoint K.subtypeL
  rw [K.adjoint_subtypeL] at t
  exact t
lemma dn_pos {a : Op H} (ha : 0 ≤ a) : 0 ≤ dn K a := by
  rw [nonneg_iff_isPositive] at ha ⊢
  have t := ha.adjoint_conj K.subtypeL
  rw [K.adjoint_subtypeL] at t
  exact t

lemma up_le (a : Eff (Op K)) : up K a.val ≤ K.starProjection := by
  have t := up_pos (sub_nonneg.mpr a.property.2)
  rwa [up_sub,up_one,sub_nonneg] at t

/-- An effect of the subspace `K`, extended by 0 to an effect of `H`. -/
def U (K : Submodule ℂ H) [CompleteSpace K] (a : Eff (Op K)) : Eff (Op H) :=
  ⟨up K a.val,up_pos a.property.1,(up_le a).trans isStarProjection_starProjection.le_one⟩
def R (K : Submodule ℂ H) [CompleteSpace K] (a : Eff (Op H)) : Eff (Op K) :=
  ⟨dn K a.val,dn_pos a.property.1,by
    have t := dn_pos (K := K) (sub_nonneg.mpr a.property.2)
    have f : dn K (1-a.val) = dn K 1 - dn K a.val := by
      apply ContinuousLinearMap.ext
      intro y
      simp only [dn,comp_apply,sub_apply,map_sub]
    rwa [f,dn_one,sub_nonneg] at t⟩

lemma inj : Function.Injective (U K) := by
  intro a b k
  have t : up K a.val = up K b.val := congrArg Subtype.val k
  exact Subtype.ext ((dn_up a.val).symm.trans ((congrArg (dn K) t).trans (dn_up b.val)))

lemma sums (a b c : Eff (Op K)) : sum (U K a) (U K b) = some (U K c) ↔ sum a b = some c := by
  rw [sum_eq,sum_eq]
  change up K a.val + up K b.val = up K c.val ↔ _
  rw [← up_add]
  exact (Function.LeftInverse.injective (show Function.LeftInverse (dn K) (up K) from dn_up)).eq_iff

def P (K : Submodule ℂ H) [CompleteSpace K] := proj (isStarProjection_starProjection (U := K))
/-- The rule that `s` induces on the subspace `K`. -/
def localRule (s : Eff (Op H) → Eff (Op H) → Eff (Op H)) (K : Submodule ℂ H)
    [CompleteSpace K] (a b : Eff (Op K)) := R K (s (U K a) (U K b))

variable (l : Laws s)
include l

lemma compress (b : Eff (Op H)) : U K (R K b) = s (P K) b :=
  Subtype.ext ((up_dn _).trans ((three l).compress (p := P K) isStarProjection_starProjection _).symm)

lemma back (a b : Eff (Op K)) :
    U K (localRule s K a b) = s (U K a) (U K b) := by
  rw [localRule,compress l]
  exact ((three l).face (p := P K) isStarProjection_starProjection
    ((sh_le (shape l) _ _).trans (up_le a))).2.2

lemma laws : Three (localRule s K) := by
  refine ⟨fun a b c d k => ?_,fun a => ?_,fun a b k => ?_⟩
  · rw [← sums,back l,back l,back l]
    exact l.S1 _ _ _ _ ((sums _ _ _).mpr k)
  · apply inj
    rw [back l]
    exact ((three l).face (p := P K) isStarProjection_starProjection (up_le a)).2.2
  · have t := congrArg (U K) (show localRule s K a b = localRule s K b a from k)
    rw [back l,back l] at t
    constructor
    · apply inj
      rw [back l,back l]
      apply (compatible_iff l).mpr
      have d := (compatible_iff l).mp (show Compatible s (U K a) (U K b) from t)
      have e := (compatible_iff l).mp (((three l).face (x := U K a) (p := P K)
        isStarProjection_starProjection (up_le a)).2.1)
      have g : (U K (compl b)).val = (P K).val - (U K b).val := up_sub _ _
      rw [g]; exact e.sub_right d
    · intro c
      apply inj
      rw [back l,back l,back l,back l]
      exact (l.S4 _ _ t).2 _

lemma local_eq [SeparableSpace K] [Fact (¬ FiniteDimensional ℂ K)]
    (a b : Eff (Op K)) : s (U K a) (U K b) = U K (textbook a b) := by
  rw [← back l,unique_three (laws l)]

lemma compare_rows [SeparableSpace K] [Fact (¬ FiniteDimensional ℂ K)]
    (a b : Eff (Op H)) (c : Commute K.starProjection a.val) :
    K.starProjection * (s a b).val * K.starProjection =
      K.starProjection * (textbook a b).val * K.starProjection := by
  suffices k : ∀ g : Eff (Op H) → Eff (Op H) → Eff (Op H), Laws g →
      g (P K) (g a b) = U K (textbook (R K a) (R K b)) by
    have t := congrArg Subtype.val ((k s l).trans (k textbook (textbook_laws (A := Op H))).symm)
    rwa [(three l).compress (p := P K) isStarProjection_starProjection,
      (three (textbook_laws (A := Op H))).compress (p := P K) isStarProjection_starProjection] at t
  intro g h
  have pa := ((three h).face (p := P K) (x := g (P K) a) isStarProjection_starProjection
    (sh_le (shape h) _ _))
  rw [← local_eq h,compress h,compress h,(h.S4 _ _ ((compatible_iff h).mpr c)).2,
    (h.S4 _ _ pa.2.1).2,show g (g (P K) a) (P K) = g (P K) a from
      Eq.trans pa.2.1 pa.2.2]
end Slice

variable [Fact (¬ FiniteDimensional ℂ H)]

omit [CompleteSpace H] in
lemma independent_seq (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fact (¬ FiniteDimensional ℂ H)] : ∃ f : ℕ → H, LinearIndependent ℂ f := by
  let b := Module.Free.chooseBasis ℂ H
  have : Infinite (Module.Free.ChooseBasisIndex ℂ H) := by
    refine ⟨fun l => ?_⟩
    exact (Fact.out : ¬ FiniteDimensional ℂ H) (Module.Finite.of_basis b)
  let i := Infinite.natEmbedding (Module.Free.ChooseBasisIndex ℂ H)
  exact ⟨b ∘ i,b.linearIndependent.comp i i.injective⟩

/-- Any two vectors lie in a separable infinite-dimensional closed subspace that `x` maps into
itself. -/
lemma envelope (x : Op H) (u v : H) :
    ∃ K : Submodule ℂ H, CompleteSpace K ∧ SeparableSpace K ∧ ¬ FiniteDimensional ℂ K ∧
      u ∈ K ∧ v ∈ K ∧ ∀ z ∈ K, x z ∈ K := by
  obtain ⟨f,hf⟩ := independent_seq H
  let T := insert u (insert v (Set.range f))
  let S := ⋃ n : ℕ, (x^n) '' T
  have cnt : T.Countable := ((Set.countable_range f).insert _).insert _
  have cs : S.Countable := Set.countable_iUnion (fun n => cnt.image _)
  let M := span ℂ S
  let K := M.topologicalClosure
  have g : T ⊆ K := fun y h => M.le_topologicalClosure (subset_span
    (Set.mem_iUnion.mpr ⟨0,y,h,by rw [pow_zero,one_apply_eq_self]⟩))
  have t : IsSeparable (K : Set H) := (cs.isSeparable.span (R := ℂ)).closure
  refine ⟨K,M.isClosed_topologicalClosure.completeSpace_coe,t.separableSpace,?_,
    g (by simp [T]),g (by simp [T]),?_⟩
  · intro fin
    let w : ℕ → K := fun n => ⟨f n,g (by simp [T])⟩
    have h : LinearIndependent ℂ w := LinearIndependent.of_comp K.subtype hf
    exact Infinite.not_finite h.finite
  · have k : K ≤ K.comap x.toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ (span_le.mpr ?_)
        (M.isClosed_topologicalClosure.preimage x.continuous)
      intro z hz
      obtain ⟨n,y,hy,rfl⟩ := Set.mem_iUnion.mp hz
      exact M.le_topologicalClosure (subset_span (Set.mem_iUnion.mpr
        ⟨n+1,y,hy,by rw [pow_succ',mul_apply_eq_comp];rfl⟩))
    exact fun _ hz => k hz

/-- On every infinite-dimensional space, separable or not, only the textbook rule obeys the five
laws. -/
theorem unique_all : Laws s → s = textbook := by
  intro l
  funext a b
  apply Subtype.ext
  let y := (s a b).val - (textbook a b).val
  suffices y = 0 from sub_eq_zero.mp this
  apply ContinuousLinearMap.ext
  intro u
  obtain ⟨K,complete,sep,inf,hu,hv,inv⟩ := envelope a.val u (y u)
  have : Fact (¬ FiniteDimensional ℂ K) := ⟨inf⟩
  let p := K.starProjection
  have m : p*a.val*p = a.val*p := ContinuousLinearMap.ext fun i =>
    starProjection_eq_self_iff.mpr (inv _ (K.starProjection_apply_mem i))
  have g := congrArg star m
  rw [star_mul,star_mul,star_mul,(isSelfAdjoint_starProjection K).star_eq,
    a.property.1.isSelfAdjoint.star_eq,← mul_assoc] at g
  have c : Commute p a.val := g.symm.trans m
  have eq : p*y*p = 0 := by
    unfold y
    rw [mul_sub,sub_mul,Slice.compare_rows l a b (K := K) c,sub_self]
  have w : p (y (p u)) = 0 := DFunLike.congr_fun eq u
  rw [show p u = u from starProjection_eq_self_iff.mpr hu,
    show p (y u) = y u from starProjection_eq_self_iff.mpr hv] at w
  exact w

/-- S1, S2 and S4 are enough. -/
theorem all_three (l : Three s) : s = textbook := unique_all (laws_three l)
end Twist.BH
