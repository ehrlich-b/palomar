/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import SequentialJordan.Geometry.Removal

/-!
# States with the smallest maximum on edges

By compactness there is a state whose largest value on edges is as small as possible.
-/

@[expose] public section

universe uOct
noncomputable section
open Filter Topology Sequential Sequential.Reconstruction
namespace InfiniteReduction
attribute [local instance] ordered scaled
variable {V : Type uOct} [OrderUnitSpace V] {S : Base V}
local notation "U" => orderUnit V
local notation "E" => orderEffect
open Base
variable {a b c d x y z p q e f w : V} {r s t : ℝ}
namespace St
variable {f g : V → ℝ} (h : St f)
include h
lemma limitNorm (D : Geometry V) (x : V) : f x ≤ ‖x‖ := by
  simpa only [h.smul,h.unit,mul_one] using h.mono (D.le_norm x)
lemma close (D : Geometry V) (hxy : ‖x-y‖ < t) : f y-t < f x ∧ f x < f y+t := by
  have a := h.limitNorm D (x-y)
  have b := h.limitNorm D (y-x)
  rw [h.sub] at a
  rw [h.sub,norm_sub_rev] at b
  constructor <;> linarith
end St
variable {D : Geometry V}
def Cap (D : Geometry V) (r : ℝ) (f : V → ℝ) := ∀ p, Edge p → f p ≤ r
def Best (D : Geometry V) (r : ℝ) :=
  (∃ f, St f ∧ Cap D r f) ∧ ∀ s f, St f → Cap D s f → r ≤ s

def feasible (D : Geometry V) : Set (ℝ × (V → ℝ)) :=
  {z | z.1 ∈ Set.Icc (0:ℝ) 2 ∧ St z.2 ∧ Cap D z.1 z.2}

lemma compactFeasible (D : Geometry V) : IsCompact (feasible D) := by
  have c : IsCompact (Set.Icc (0:ℝ) 2 ×ˢ Set.Icc (fun x : V => -‖x‖) (fun x => ‖x‖)) :=
    isCompact_Icc.prod isCompact_Icc
  refine c.of_isClosed_subset ?_ ?_
  · have e : feasible D = {z : ℝ × (V → ℝ) | z.1 ∈ Set.Icc (0:ℝ) 2 ∧
        (z.2 U = 1 ∧ (∀ x y, z.2 (x+y) = z.2 x + z.2 y) ∧
        (∀ (t : ℝ) x, z.2 (t • x) = t * z.2 x) ∧
        (∀ x y, x ≤ y → z.2 x ≤ z.2 y)) ∧
        ∀ p, Edge p → z.2 p ≤ z.1} := by
      ext z
      exact ⟨fun ⟨a,h,k⟩ => ⟨a,⟨h.unit,h.add,h.smul,fun _ _ l => h.mono l⟩,k⟩,
        fun ⟨a,⟨u,v,w,b⟩,k⟩ => ⟨a,⟨u,v,w,fun x y => b x y⟩,k⟩⟩
    rw [e]
    simp only [Set.ofPred_and,Set.ofPred_forall]
    refine (isClosed_Icc.preimage continuous_fst).inter (IsClosed.inter ?_ ?_)
    · refine IsClosed.inter (isClosed_eq (by fun_prop) continuous_const) (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
      · exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq (by fun_prop) (by fun_prop)
      · exact isClosed_iInter fun t => isClosed_iInter fun x => isClosed_eq (by fun_prop) (by fun_prop)
      · exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
          isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_fst
  · rintro ⟨t,f⟩ ⟨i,h,_⟩
    refine ⟨i,fun x => ?_,fun x => h.limitNorm D x⟩
    have j := h.limitNorm D (-x)
    rw [h.neg,norm_neg] at j
    exact neg_le.mp j

variable {f g : V → ℝ}

lemma Cap.half (h : Cap D r f) (hf : St f) (hp : Edge p) : 1/2 ≤ r := by
  have k := h _ hp.co
  rw [hf.sub,hf.unit] at k
  linarith [h _ hp]

lemma Best.range (h : Best D r) (hp : Edge p) : 1/2 ≤ r ∧ r ≤ 1 := by
  obtain ⟨⟨f,hf,c⟩,l⟩ := h
  exact ⟨c.half hf hp,l 1 f hf (fun _ h => hf.eff h.eff)⟩

lemma Best.high (h : Best D r) (hf : St f) (ht : t < r) : ∃ q, Edge q ∧ t < f q := by
  by_contra! j
  exact ht.not_ge (h.2 t f hf j)

namespace Geometry
variable (H : Geometry V)
include H

lemma best (hp : Edge p) : ∃ r, Best H r := by
  obtain ⟨f,hf,_⟩ := H.compress hp
  have i : (1,f) ∈ feasible H := ⟨⟨zero_le_one,by norm_num⟩,hf,fun _ h => hf.eff h.eff⟩
  obtain ⟨⟨r,g⟩,⟨a,hg,c⟩,l⟩ := (compactFeasible H).exists_isMinOn ⟨_,i⟩ continuous_fst.continuousOn
  refine ⟨r,⟨g,hg,c⟩,fun s b hb k => ?_⟩
  rcases le_total s 2 with u|u
  · have m : 0 ≤ s := by linarith [k.half hb hp]
    exact l (show (s,b) ∈ feasible H from ⟨⟨m,u⟩,hb,k⟩)
  · exact a.2.trans u

lemma shift (hp : Edge p) (hr : Best H r) (he : 0 < t) (ht : t ≤ 1/4) :
    ∃ g, St g ∧ Cap H (r+4*t) g ∧ r-4*t ≤ g p := by
  obtain ⟨f,hf,c⟩ := hr.1
  obtain ⟨i,j⟩ := hr.range hp
  obtain ⟨q,hq,h⟩ := hr.high hf (show r-t < r by linarith)
  obtain ⟨F,a,b⟩ := H.transport hp hq he
  obtain ⟨l,u⟩ := hf.close H a
  rw [hf.unit] at l u
  have n : 0 < f (F.f U) := by linarith
  refine ⟨_,hf.pull F n,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,e⟩ := H.boundary (F.ray (hx.ray H.toModel))
    have v : ‖F.f x‖ ≤ ‖U‖+t := (F.estimateNorm H x).trans (by rw [hx.norm,one_mul]; exact nearNorm a)
    rw [H.unorm] at v
    apply (div_le_iff₀ n).mpr
    have k := (mul_le_mul (show ‖F.f x‖ ≤ 1+t from v) (c y hy) (hf.pos (hy.ray H.toModel).1) (by linarith))
    have z := congrArg f e
    rw [hf.smul] at z
    rw [z]
    exact k.trans (by nlinarith [mul_le_mul_of_nonneg_left l.le (show 0 ≤ r+4*t by linarith)])
  · apply (le_div_iff₀ n).mpr
    obtain ⟨v,_⟩ := hf.close H b
    nlinarith [mul_le_mul_of_nonneg_left u.le (by linarith : 0 ≤ r),
      mul_le_mul_of_nonneg_left l.le he.le]

lemma saturate (hp : Edge p) (hr : Best H r) :
    ∃ f, St f ∧ Cap H r f ∧ f p = r := by
  let L : ℝ × (V → ℝ) → ℝ × ℝ := fun z => (z.1,z.2 p)
  have cl := ((compactFeasible H).image (show Continuous L by unfold L; fun_prop)).isClosed
  have h : (r,r) ∈ L '' feasible H := by
    rw [← cl.closure_eq,Metric.mem_closure_iff]
    intro ε he
    let t := min (ε/8) (1/4)
    have ht : 0 < t := by unfold t; positivity
    have a : t ≤ ε/8 := min_le_left _ _
    have b : t ≤ 1/4 := min_le_right _ _
    obtain ⟨i,j⟩ := hr.range hp
    obtain ⟨f,hf,k,g⟩ := H.shift hp hr ht b
    have m : (r+4*t,f) ∈ feasible H := ⟨⟨by dsimp; linarith,by dsimp; linarith⟩,hf,k⟩
    refine ⟨_,⟨_,m,rfl⟩,?_⟩
    change dist (r,r) (r+4*t,f p) < ε
    rw [Prod.dist_eq]
    simp only [Real.dist_eq,max_lt_iff,abs_lt]
    have z := k p hp
    constructor <;> constructor <;> linarith
  obtain ⟨⟨s,f⟩,⟨_,hf,k⟩,e⟩ := h
  obtain ⟨rfl,w⟩ := Prod.mk.inj e
  exact ⟨f,hf,k,w⟩
end Geometry
lemma St.eval (h : St f) (e : x = M x • p + m x • (U-p)) :
    f x = m x + (M x-m x)*f p := by
  conv_lhs => rw [e,h.add,h.smul,h.smul,h.sub,h.unit]
  ring

namespace Geometry
variable (H : Geometry V)
include H

lemma stBounds (h : St f) (x : V) : m x ≤ f x ∧ f x ≤ M x := by
  have i := h.mono (H.lo x)
  have j := h.mono (H.hi x)
  rw [h.smul,h.unit,mul_one] at i j
  exact ⟨i,j⟩

lemma capped (hf : St f) (k : Cap H r f) (x : V) :
    (1-r)*M x+r*m x ≤ f x ∧ f x ≤ r*M x+(1-r)*m x := by
  by_cases l : Scalar x
  · obtain ⟨t,e⟩ := l
    obtain ⟨u,v⟩ := H.scalars e
    rw [u,v,e,hf.smul,hf.unit]
    constructor <;> linarith
  obtain ⟨p,hp,e⟩ := H.spectral l
  have i := k _ hp.co
  rw [hf.sub,hf.unit] at i
  rw [hf.eval e]
  have d := sub_nonneg.mpr (H.gap x)
  constructor
  · linarith [mul_le_mul_of_nonneg_left i d]
  · linarith [mul_le_mul_of_nonneg_left (k p hp) d]

lemma maximize (hp : Edge p) (x : V) : ∃ f, St f ∧ f x = M x := by
  by_cases l : Scalar x
  · obtain ⟨t,e⟩ := l
    obtain ⟨f,hf,_⟩ := H.compress hp
    exact ⟨f,hf,by rw [(H.scalars e).1,e,hf.smul,hf.unit,mul_one]⟩
  obtain ⟨q,hq,e⟩ := H.spectral l
  obtain ⟨f,hf,i⟩ := H.compress hq
  exact ⟨f,hf,by rw [hf.eval e,i]; ring⟩
end Geometry
end InfiniteReduction
end
