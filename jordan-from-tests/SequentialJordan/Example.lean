/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Tactic.FinCases
public import SequentialJordan.Statement

/-!
# Two examples

The axioms can hold together. `point` has a single effect, `0 = 1`. `MatrixExample.model` is the
interval `[0,1]` of a finite-dimensional C*-algebra with the product `√a b √a`, and for two by two
complex matrices this product doesn't commute. Nothing here uses the main theorem.
-/

@[expose] public section

namespace NormalSEA

/-- The algebra with one effect. -/
def point : SEA Unit where
  zero := ()
  one := ()
  compl _ := ()
  unit_eq := rfl
  sum _ _ := some ()
  swap _ _ _ h := h
  add_zero _ := rfl
  assoc _ _ _ _ _ _ _ := ⟨(),rfl,rfl⟩
  add_compl _ := rfl
  unique_compl _ _ _ := rfl
  add_one _ _ _ := rfl
  act _ _ := ()
  scale_scale _ _ _ := rfl
  scale_one _ := rfl
  scale_add _ _ _ _ := rfl
  scale_sum _ _ _ _ _ := rfl
  seq _ _ := ()
  S1 _ _ _ _ _ := rfl
  S2 _ := rfl
  S3 _ _ _ := rfl
  S4 _ _ _ := ⟨rfl,fun _ => rfl⟩
  S5 _ _ _ _ _ := ⟨rfl,fun _ _ => rfl⟩
  N1 _ _ := ⟨(),fun _ _ => ⟨(),rfl⟩,fun _ _ => ⟨(),rfl⟩⟩
  N2 _ _ _ _ _ := ⟨fun _ _ => ⟨(),rfl⟩,fun _ _ => ⟨(),rfl⟩⟩
  N3 _ _ _ _ _ _ := rfl

end NormalSEA

noncomputable section
namespace NormalSEA.MatrixExample
open CFC
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

def sandwich (a b : A) : A := sqrt a * b * sqrt a

lemma sqrtComm {a b : A} (h : Commute a b) : Commute (sqrt a) b := by
  rw [sqrt_eq_cfc]
  exact h.cfc_nnreal _

lemma pair {a b : A} (hb : 0 ≤ b) :
    sqrt a * sqrt b * (sqrt b * sqrt a) = sandwich a b := by
  rw [← mul_assoc, mul_assoc (sqrt a), sqrt_mul_sqrt_self _ hb]
  rfl

lemma adjPair (a b : A) : star (sqrt a * sqrt b) = sqrt b * sqrt a := by
  rw [star_mul, (IsSelfAdjoint.of_nonneg (sqrt_nonneg b)).star_eq,
    (IsSelfAdjoint.of_nonneg (sqrt_nonneg a)).star_eq]

lemma sandwich_eq_mul {a b : A} (ha : 0 ≤ a) (h : Commute a b) :
    sandwich a b = a * b := by
  rw [sandwich, mul_assoc, ← (sqrtComm h).eq, ← mul_assoc, sqrt_mul_sqrt_self _ ha]

/-- Apply Fuglede–Putnam with the first root as intertwiner. -/
theorem criterion {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sandwich a b = sandwich b a ↔ Commute a b := by
  constructor
  · intro h
    have n1 : IsStarNormal (sqrt b * sqrt a) := by
      constructor
      rw [adjPair]
      exact (pair hb).trans (h.trans (pair ha).symm)
    have n2 : IsStarNormal (sqrt a * sqrt b) := by
      constructor
      rw [adjPair]
      exact (pair ha).trans (h.symm.trans (pair hb).symm)
    have k : SemiconjBy (sqrt a) (sqrt b * sqrt a) (sqrt a * sqrt b) :=
      (mul_assoc _ _ _).symm
    have t := (k.star_right n1 n2).eq
    rw [adjPair, adjPair, ← mul_assoc, mul_assoc (sqrt b), sqrt_mul_sqrt_self _ ha] at t
    have u : Commute a (sqrt b) := t
    simpa only [sqrt_mul_sqrt_self _ hb] using u.mul_right u
  · intro h
    rw [sandwich_eq_mul ha h, sandwich_eq_mul hb h.symm, h.eq]

theorem reverseZero {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : sandwich a b = 0) : sandwich b a = 0 := by
  have h0 : sqrt a * sqrt b = 0 := by
    apply mul_star_self_eq_zero.mp
    rw [adjPair, pair hb, h]
  rw [← pair ha, h0, mul_zero]

theorem assoc {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : sandwich a b = sandwich b a) (c : A) :
    sandwich a (sandwich b c) = sandwich (sandwich a b) c := by
  have k := (sqrtComm (sqrtComm ((criterion ha hb).mp h)).symm).symm
  have s : sqrt (sandwich a b) = sqrt a * sqrt b := by
    apply sqrt_unique _ (k.mul_nonneg (sqrt_nonneg a) (sqrt_nonneg b))
    exact (congrArg (fun z => sqrt a * sqrt b * z) k.eq).trans (pair hb)
  change _ = sqrt (sandwich a b) * c * sqrt (sandwich a b)
  rw [s]
  conv_rhs => rhs; rw [k.eq]
  simp only [sandwich, mul_assoc]

abbrev Effects (A : Type) [CStarAlgebra A] [PartialOrder A] := Set.Icc (0:A) 1
local notation "E" => Effects A

open Classical in
def plus (x y : E) : Option E :=
  if h : x.val + y.val ≤ 1 then some ⟨_,add_nonneg x.property.1 y.property.1,h⟩ else none

lemma plus_iff (x y z : E) : plus x y = some z ↔ x.val + y.val = z.val := by
  unfold plus
  split
  · rw [Option.some.injEq,Subtype.ext_iff]
  · rename_i h
    exact iff_of_false (by simp) (fun e => h (e.trans_le z.property.2))

lemma order_iff (x y : E) : Below plus x y ↔ x.val ≤ y.val := by
  constructor
  · rintro ⟨z,h⟩
    exact (le_add_of_nonneg_right z.property.1).trans_eq ((plus_iff _ _ _).mp h)
  · intro h
    exact ⟨⟨_,sub_nonneg.mpr h,(sub_le_self _ x.property.1).trans y.property.2⟩,
      (plus_iff _ _ _).mpr (by change x.val + (y.val - x.val) = y.val; abel)⟩

def scale (r : unitInterval) (x : E) : E :=
  ⟨r.val • x.val,smul_nonneg r.property.1 x.property.1,
    (smul_le_smul_of_nonneg_right r.property.2 x.property.1).trans
      ((one_smul ℝ x.val).trans_le x.property.2)⟩

def nextEffect (x y : E) : E := by
  have p := sqrt_nonneg x.val
  have q := IsSelfAdjoint.conjugate_le_conjugate y.property.2 (IsSelfAdjoint.of_nonneg p)
  rw [mul_one,sqrt_mul_sqrt_self _ x.property.1] at q
  exact ⟨sandwich x.val y.val,conjugate_nonneg_of_nonneg y.property.1 p,q.trans x.property.2⟩

lemma compat (x y : E) : Compatible nextEffect x y ↔ Commute x.val y.val :=
  Subtype.ext_iff.trans (criterion x.property.1 y.property.1)

-- Compactness works for arbitrary directed subsets, including non-sequential ones.
lemma directedLimit {Y : Type} [TopologicalSpace Y] [PartialOrder Y] [OrderClosedTopology Y]
    [CompactSpace Y] (D : Set Y) (ne : D.Nonempty) (dir : DirectedOn (· ≤ ·) D) :
    ∃ b ∈ closure D, ∀ d ∈ D, d ≤ b := by
  let : Nonempty D := ne.to_subtype
  let T (d : D) := closure (D ∩ Set.Ici (d : Y))
  have mono {i j : D} (h : (i : Y) ≤ j) : T j ⊆ T i :=
    closure_mono (Set.inter_subset_inter_right _ (Set.Ici_subset_Ici.mpr h))
  have de : Directed (· ⊇ ·) T := by
    intro i j
    obtain ⟨k,hk,l,r⟩ := dir i i.property j j.property
    exact ⟨⟨k,hk⟩,mono l,mono r⟩
  obtain ⟨b,hb⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed T de
    (fun d => ⟨d,subset_closure ⟨d.property,le_rfl⟩⟩)
    (fun _ => isClosed_closure.isCompact) (fun _ => isClosed_closure)
  have h := Set.mem_iInter.mp hb
  obtain ⟨d,hd⟩ := ne
  exact ⟨b,closure_mono Set.inter_subset_left (h ⟨d,hd⟩),
    fun y hy => closure_minimal Set.inter_subset_right isClosed_Ici (h ⟨y,hy⟩)⟩

variable [ProperSpace A]

lemma compactInterval : IsCompact (Set.Icc (0:A) 1) := by
  apply (isCompact_closedBall (0:A) 1).of_isClosed_subset isClosed_Icc
  intro x h
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ h.1).mpr h.2

lemma limit (D : Set E) (h : Up plus D) : ∃ b ∈ closure D, Supremum plus D b := by
  let : CompactSpace E := isCompact_iff_compactSpace.mp compactInterval
  have g : DirectedOn (· ≤ ·) D := by
    intro i hi j hj
    obtain ⟨k,hk,l,r⟩ := h.2 i hi j hj
    exact ⟨k,hk,(order_iff _ _).mp l,(order_iff _ _).mp r⟩
  obtain ⟨b,hb,k⟩ := directedLimit D h.1 g
  refine ⟨b,hb,fun d hd => (order_iff _ _).mpr (k d hd),fun y hy => (order_iff _ _).mpr ?_⟩
  exact (show b ∈ Set.Iic y from closure_minimal (fun d hd => (order_iff _ _).mp (hy d hd))
    isClosed_Iic hb)

lemma sup_mem {D : Set E} {b : E} (h : Up plus D) (s : Supremum plus D b) : b ∈ closure D := by
  obtain ⟨c,hc,t⟩ := limit D h
  have e : b = c := Subtype.ext (le_antisymm ((order_iff _ _).mp (s.2 _ t.1))
    ((order_iff _ _).mp (t.2 _ s.1)))
  exact e.symm ▸ hc

lemma mul_sup (x : E) (D : Set E) (b : E) (h : Up plus D) (s : Supremum plus D b) :
    Supremum plus (nextEffect x '' D) (nextEffect x b) := by
  constructor
  · rintro _ ⟨d,hd,rfl⟩
    exact (order_iff _ _).mpr (IsSelfAdjoint.conjugate_le_conjugate
      ((order_iff _ _).mp (s.1 d hd)) (IsSelfAdjoint.of_nonneg (sqrt_nonneg x.val)))
  · intro y hy
    have ct : Continuous (fun d : E => sandwich x.val d.val) :=
      (continuous_const.mul continuous_subtypeVal).mul continuous_const
    apply (order_iff _ _).mpr
    exact closure_minimal (t := {d : E | sandwich x.val d.val ≤ y.val})
      (fun d hd => (order_iff _ _).mp (hy _ ⟨d,hd,rfl⟩))
      (isClosed_le ct continuous_const) (sup_mem h s)

lemma commute_sup (x : E) (D : Set E) (b : E) (h : Up plus D) (s : Supremum plus D b)
    (k : ∀ d ∈ D, Compatible nextEffect x d) : Compatible nextEffect x b := by
  apply (compat _ _).mpr
  exact closure_minimal (t := {d : E | x.val * d.val = d.val * x.val})
    (fun d hd => ((compat _ _).mp (k d hd)).eq)
    (isClosed_eq (continuous_const.mul continuous_subtypeVal)
      (continuous_subtypeVal.mul continuous_const)) (sup_mem h s)

def model (A : Type) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [ProperSpace A] :
    SEA (Effects A) where
  zero := ⟨0,le_rfl,zero_le_one⟩
  one := ⟨1,zero_le_one,le_rfl⟩
  compl x := ⟨1-x.val,sub_nonneg.mpr x.property.2,sub_le_self _ x.property.1⟩
  unit_eq := Subtype.ext (sub_zero _).symm
  sum := plus
  swap x y w h := (plus_iff _ _ _).mpr ((add_comm _ _).trans ((plus_iff _ _ _).mp h))
  add_zero x := (plus_iff _ _ _).mpr (add_zero _)
  assoc x y z w t hw ht := by
    have k := (plus_iff _ _ _).mp ht
    rw [← (plus_iff _ _ _).mp hw,add_assoc] at k
    have le := (le_add_of_nonneg_left x.property.1).trans (k.trans_le t.property.2)
    exact ⟨⟨_,add_nonneg y.property.1 z.property.1,le⟩,(plus_iff _ _ _).mpr rfl,
      (plus_iff _ _ _).mpr k⟩
  add_compl x := (plus_iff _ _ _).mpr (by change x.val + (1 - x.val) = 1; abel)
  unique_compl x y h := Subtype.ext (eq_sub_of_add_eq' ((plus_iff _ _ _).mp h))
  add_one x w h := Subtype.ext (le_antisymm
    (add_le_iff_nonpos_left.mp (((plus_iff _ _ _).mp h).trans_le w.property.2)) x.property.1)
  act := scale
  scale_scale r s x := Subtype.ext (smul_smul r.val s.val x.val)
  scale_one x := Subtype.ext (one_smul ℝ x.val)
  scale_add r s x _ := (plus_iff _ _ _).mpr (add_smul r.val s.val x.val).symm
  scale_sum r x y w h := (plus_iff _ _ _).mpr ((smul_add r.val x.val y.val).symm.trans
    (congrArg (fun z => r.val • z) ((plus_iff _ _ _).mp h)))
  seq := nextEffect
  S1 x y z w h := by
    apply (plus_iff _ _ _).mpr
    change sandwich x.val y.val + sandwich x.val z.val = sandwich x.val w.val
    rw [← (plus_iff _ _ _).mp h]
    simp only [sandwich,mul_add,add_mul]
  S2 x := by
    apply Subtype.ext
    change sandwich (1:A) x.val = x.val
    rw [sandwich,sqrt_one,one_mul,mul_one]
  S3 x y h := Subtype.ext (reverseZero x.property.1 y.property.1 (congrArg Subtype.val h))
  S4 x y h := ⟨(compat _ _).mpr ((Commute.one_right x.val).sub_right ((compat _ _).mp h)),
    fun z => Subtype.ext (assoc x.property.1 y.property.1 (congrArg Subtype.val h) z.val)⟩
  S5 z x y h k := by
    have hx := (compat _ _).mp h
    have hy := (compat _ _).mp k
    have r := (sqrtComm hx.symm).symm
    refine ⟨(compat _ _).mpr ((r.mul_right hy).mul_right r),fun w hw => (compat _ _).mpr ?_⟩
    rw [← (plus_iff _ _ _).mp hw]
    exact hx.add_right hy
  N1 D h := by
    obtain ⟨b,_,s⟩ := limit D h
    exact ⟨b,s⟩
  N2 := mul_sup
  N3 := commute_sup

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
abbrev M := Matrix (Fin 2) (Fin 2) ℂ

lemma projection (a : M) (h : star a = a) (k : a*a = a) : a ∈ Set.Icc (0:M) 1 := by
  have j := star_mul_self_nonneg a
  rw [h,k] at j
  have l := star_mul_self_nonneg (1-a)
  rw [star_sub,star_one,h,sub_mul,one_mul,mul_sub,mul_one,k,sub_self,sub_zero] at l
  exact ⟨j,sub_nonneg.mp l⟩

def p : M := !![1,0;0,0]
def q : M := !![1/2,1/2;1/2,1/2]

def first : Effects M := ⟨p,projection p
  (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [p,Matrix.star_apply])
  (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [p,Matrix.mul_apply,Fin.sum_univ_two])⟩

def second : Effects M := ⟨q,projection q
  (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [q,Matrix.star_apply])
  (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [q,Matrix.mul_apply,Fin.sum_univ_two])⟩

theorem noncommuting : (model M).seq first second ≠ (model M).seq second first := by
  intro e
  have h : p*q = q*p := ((compat first second).mp e).eq
  have k := congrArg (fun m : M => m 0 1) h
  norm_num [p,q,Matrix.mul_apply,Fin.sum_univ_two] at k

theorem exampleExists : ∃ (Y : Type) (G : SEA Y) (x y : Y), G.seq x y ≠ G.seq y x :=
  ⟨Effects M,model M,first,second,noncommuting⟩

end NormalSEA.MatrixExample
end
