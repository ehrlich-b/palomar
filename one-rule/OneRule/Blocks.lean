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
# Infinitely many copies

A separable infinite-dimensional Hilbert space is a sum of copies of itself, one for each integer
(`Twist.BH.blocks`).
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
open scoped lp

lemma hrep (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] (inf : ¬ FiniteDimensional ℂ H) : Nonempty (H ≃ₗᵢ[ℂ] Half) := by
  classical
  obtain ⟨w,b,hb⟩ := exists_hilbertBasis ℂ H
  have : DiscreteTopology w := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro i
    have k : {i} = {j : w | ⟪(i : H), (j : H)⟫_ℂ ≠ 0} := by
      ext j
      change j = i ↔ ⟪(i : H), (j : H)⟫_ℂ ≠ 0
      rw [← show b i = (i:H) from congrFun hb i,← show b j = (j:H) from congrFun hb j]
      exact ⟨fun e => e.symm ▸ inner_self_ne_zero.mpr (b.orthonormal.ne_zero _),
        fun e => by_contra fun n => e (b.orthonormal.2 (Ne.symm n))⟩
    rw [k]
    exact isOpen_ne_fun (by fun_prop) continuous_const
  have : Countable w := countable_of_Lindelof_of_discrete
  have : Infinite w := by
    refine ⟨fun k => inf ?_⟩
    have := FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
    let K := span ℂ (Set.range b)
    have f : K = ⊤ := K.isClosed_of_finiteDimensional.submodule_topologicalClosure_eq.symm.trans
      b.dense_span
    exact FiniteDimensional.of_surjective K.subtype
      (LinearMap.range_eq_top.mp (K.range_subtype.trans f))
  let := (nonempty_denumerable w).some
  let e := (Denumerable.eqv w).symm
  exact ⟨(HilbertBasis.mk (b.orthonormal.comp e e.injective)
    (by rw [e.surjective.range_comp, b.dense_span])).repr⟩

lemma hilbertEquiv {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [SeparableSpace H] [SeparableSpace K] (a : ¬ FiniteDimensional ℂ H)
    (b : ¬ FiniteDimensional ℂ K) : Nonempty (H ≃ₗᵢ[ℂ] K) :=
  ⟨(hrep H a).some.trans (hrep K b).some.symm⟩

lemma seq_sep (ι : Type v) (H : Type u) [Countable ι] [DecidableEq ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [SeparableSpace H] :
    SeparableSpace (lp (fun _ : ι => H) 2) := by
  let F := lp.singleContinuousLinearMap ℂ (fun _ : ι => H) 2
  let S := ⋃ i, Set.range (F i)
  have s : IsSeparable S := IsSeparable.iUnion fun i => isSeparable_range (F i).continuous
  refine isSeparable_univ_iff.mp ((s.span (R := ℂ)).closure.mono ?_)
  intro x _
  apply mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2:ENNReal) ≠ ⊤) x)
  filter_upwards with t
  exact sum_mem fun i _ => subset_span (Set.mem_iUnion.mpr ⟨i,x i,rfl⟩)

abbrev Row (H : Type u) [NormedAddCommGroup H] := lp (fun _ : ℤ => H) 2

def slot (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (i : ℤ) : H →ₗᵢ[ℂ] Row H :=
  { lp.lsingle (𝕜 := ℂ) (E := fun _ : ℤ => H) 2 i with
    norm_map' := fun x => lp.norm_single (E := fun _ : ℤ => H) (p := 2) (by norm_num) i x }

variable [SeparableSpace H] [Fact (¬ FiniteDimensional ℂ H)]

lemma row_equiv (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] [Fact (¬ FiniteDimensional ℂ H)] : Nonempty (H ≃ₗᵢ[ℂ] Row H) := by
  have : SeparableSpace (Row H) := seq_sep ℤ H
  have g : ¬ FiniteDimensional ℂ H := Fact.out
  exact hilbertEquiv g (fun _ => g (FiniteDimensional.of_injective (slot H 0).toLinearMap
    (slot H 0).injective))

/-- `H` as a sum of copies of itself, one for each integer `n`, with the isometry `i n` onto copy
`n`. `S` moves each copy to the next. -/
structure Blocks (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  i : ℤ → Op H
  iso : ∀ m, star (i m) * i m = 1
  orth : ∀ m n, m ≠ n → star (i m) * i n = 0
  ext : ∀ {x y : Op H}, (∀ m, x*i m = y*i m) → x = y
  diag : ∀ (T : ℤ → Op H) (K : ℝ), 0 ≤ K → (∀ m, ‖T m‖ ≤ K) →
    ∃ A : Op H, ∀ m, A*i m = i m*T m
  S : Op H
  unit : S ∈ unitary (Op H)
  shift : ∀ m, S*i m = i (m+1)

lemma blocks (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] [Fact (¬ FiniteDimensional ℂ H)] : Nonempty (Blocks H) := by
  let e := (row_equiv H).some
  let b := fun m => e.symm.toLinearIsometry.comp (slot H m)
  let i := fun m => (b m).toContinuousLinearMap
  have iso (m) : star (i m) * i m = 1 := (b m).adjoint_comp_self
  have ort (m n : ℤ) (hne : m ≠ n) (x y : H) :
      ⟪b m x,b n y⟫_ℂ = 0 := by
    rw [show ⟪b m x,b n y⟫_ℂ = ⟪slot H m x,slot H n y⟫_ℂ from
      e.symm.toLinearIsometry.inner_map_map _ _]
    change ⟪lp.single (E := fun _ : ℤ => H) 2 m x,lp.single (E := fun _ : ℤ => H) 2 n y⟫_ℂ = 0
    rw [lp.inner_single_left,lp.single_apply_ne _ _ _ hne,inner_zero_right]
  have orth (m n : ℤ) (hne : m ≠ n) : star (i m) * i n = 0 := by
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [mul_apply_eq_comp,star_eq_adjoint,adjoint_inner_right,zero_apply,inner_zero_right]
    exact ort m n hne x y
  let F := e.symm.toLinearIsometry.toContinuousLinearMap
  have ext {x y : Op H} (t : ∀ m, x*i m = y*i m) : x = y := by
    have k : x.comp F = y.comp F := lp.ext_continuousLinearMap (by norm_num : (2:ENNReal) ≠ ⊤) (fun m => t m)
    apply ContinuousLinearMap.ext
    intro z
    have g : x (e.symm (e z)) = y (e.symm (e z)) := DFunLike.congr_fun k (e z)
    rwa [e.symm_apply_apply] at g
  have o : OrthogonalFamily ℂ (fun _ : ℤ => H) (fun m => b (m+1)) :=
    fun m n h => ort _ _ (by omega)
  let V := o.linearIsometry.comp e.toLinearIsometry
  let S := V.toContinuousLinearMap
  have sh (m) : S*i m = i (m+1) := by
    apply ContinuousLinearMap.ext
    intro x
    change o.linearIsometry (e (e.symm (slot H m x))) = _
    rw [e.apply_symm_apply]
    exact o.linearIsometry_apply_single x
  have a : star S*S = 1 := V.adjoint_comp_self
  have u : S*star S = 1 := by
    apply ext
    intro m
    obtain ⟨n,rfl⟩ : ∃ n : ℤ, m = n+1 := ⟨m-1,by omega⟩
    rw [← sh, ← mul_assoc,mul_assoc S (star S),a,mul_one,one_mul]
  refine ⟨⟨i,iso,orth,@ext,?_,S,⟨a,u⟩,sh⟩⟩
  intro T K k d
  let A : Op (Row H) := lp.mapCLM (E := fun _ : ℤ => H) (F := fun _ => H) 2 T k d
  refine ⟨F.comp (A.comp e.toLinearIsometry.toContinuousLinearMap),fun m => ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  change e.symm (A (e (e.symm (slot H m x)))) = e.symm (slot H m (T m x))
  rw [e.apply_symm_apply]
  apply congrArg e.symm
  apply lp.ext
  funext n
  change T n (lp.single (E := fun _ : ℤ => H) 2 m x n) = lp.single (E := fun _ : ℤ => H) 2 m (T m x) n
  by_cases l : n = m
  · subst n; rw [lp.single_apply_self,lp.single_apply_self]
  · rw [lp.single_apply_ne _ _ _ l,lp.single_apply_ne _ _ _ l,map_zero]
end Twist.BH
