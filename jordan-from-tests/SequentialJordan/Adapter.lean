/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import SequentialJordan.Jordan.OfEffectAlgebra
public import SequentialJordan.Statement

/-!
# From the definition to the library

A `SEA` is a sequential effect algebra in the sense of `SequentialJordan.EffectAlgebra`, with scalars, and
its directed suprema give the monotone sequential limits that the proof uses.
-/

@[expose] public section

noncomputable section
open TauCeti TauCeti.EffectAlgebra TauCeti.SequentialEffectAlgebra
open Bridge
namespace NormalSEA
universe u
variable {X : Type u}

namespace SEA
variable (F : SEA X)

-- A default value never witnesses definedness by itself.
def val (x y : X) := (F.sum x y).getD F.zero
def dom (x y : X) := F.sum x y = some (F.val x y)

lemma result {x y w : X} (h : F.sum x y = some w) : F.val x y = w := by
  simp [val,h]

lemma definedAt {x y w : X} (h : F.sum x y = some w) : F.dom x y :=
  h.trans (congrArg some (F.result h).symm)

-- `EffectAlgebra` associates in the other direction, so reverse the three inputs.
lemma backwards {a b c : X} (k : F.dom b c) (h : F.dom a (F.val b c)) :
    F.dom a b ∧ F.sum (F.val a b) c = some (F.val a (F.val b c)) := by
  obtain ⟨v,g,r⟩ := F.assoc c b a _ _ (F.swap _ _ _ k) (F.swap _ _ _ h)
  have l := F.swap _ _ _ g
  exact ⟨F.definedAt l, by rw [F.result l]; exact F.swap _ _ _ r⟩

@[instance_reducible] def ea : EffectAlgebra X where
  zero := F.zero
  one := F.one
  Orth := F.dom
  oplus {a b} _ := F.val a b
  orth_symm h := F.definedAt (F.swap _ _ _ h)
  oplus_comm h := (F.result (F.swap _ _ _ h)).symm
  orth_of_orth_oplus h k := (F.backwards h k).1
  oplus_orth_of_orth_oplus h k := F.definedAt (F.backwards h k).2
  oplus_assoc_symm h k := (F.result (F.backwards h k).2).symm
  existsUnique_orthocompl x := by
    refine ⟨F.compl x, ⟨F.definedAt (F.add_compl x), F.result (F.add_compl x)⟩, ?_⟩
    rintro y ⟨h,g⟩
    exact F.unique_compl _ _ (Eq.trans h (congrArg some g))
  eq_zero_of_orth_one h := F.add_one _ _ h

lemma sum_eq {x y z : X} : letI := F.ea; Bridge.Sum x y z ↔ F.sum x y = some z := by
  let := F.ea
  exact ⟨fun ⟨h,g⟩ => Eq.trans (show F.dom x y from h) (congrArg some g),
    fun h => ⟨F.definedAt h,F.result h⟩⟩

lemma order_eq {x y : X} : letI := F.ea; EffectAlgebra.le x y ↔ F.le x y := by
  let := F.ea
  exact exists_congr (fun _ => F.sum_eq)

lemma complement_eq (x : X) : letI := F.ea; orthocompl x = F.compl x := by
  let := F.ea
  exact F.unique_compl _ _ (F.sum_eq.mp ⟨_,oplus_orthocompl x⟩)

@[instance_reducible] def sea : SequentialEffectAlgebra X := by
  let := F.ea
  exact {
    toEffectAlgebra := F.ea
    seqProd := F.seq
    orth_seqProd a {b c} h := F.definedAt (F.S1 a _ _ _ h)
    seqProd_oplus a {b c} h := (F.result (F.S1 a _ _ _ h)).symm
    one_seqProd := F.S2
    seqProd_eq_zero_symm h := F.S3 _ _ h
    seqProd_orthocompl_comm := by
      intro a b h
      rw [F.complement_eq]
      exact (F.S4 _ _ h).1
    seqProd_assoc_of_comm c h := (F.S4 _ _ h).2 c
    seqProd_comm_seqProd h k := (F.S5 _ _ _ h k).1
    seqProd_comm_oplus g h k := (F.S5 _ _ _ h k).2 _ g }

lemma ext_act {r : ℝ} (h : Valid r) (x : X) :
    Bridge.extend F.act r x = F.act ⟨r,h⟩ x := by
  rw [Bridge.extend, dite_eq_left (show r ∈ _root_.unitInterval from h)]

-- Definition 2.1 has no clause for the scalar 0. Cancel one copy of `0x` in `0x ⊕ 0x = 0x`.
lemma act_zero (x : X) : F.act 0 x = F.zero := by
  let := F.ea
  have k := F.scale_add 0 0 x (by change (0:ℝ) + 0 ≤ 1; norm_num)
  have g : ∀ t : _root_.unitInterval, t.val = 0 → t = 0 := fun _ ht => Subtype.ext ht
  have h : F.sum (F.act 0 x) (F.act 0 x) = some (F.act 0 x) :=
    k.trans (congrArg (fun r => some (F.act r x)) (g _ (zero_add 0)))
  exact (F.sum_eq.mpr h).cancel (F.sum_eq.mpr (F.add_zero _))

@[instance_reducible] def action : letI := F.ea; Action X := by
  let := F.ea
  exact {
    act := F.act
    add := by
      intro r t hr ht h x
      rw [F.ext_act hr,F.ext_act ht,F.ext_act (show Valid (r+t) from ⟨add_nonneg hr.1 ht.1,h⟩)]
      exact F.sum_eq.mpr (F.scale_add _ _ _ h)
    mul := by
      intro r t hr ht x
      have h : Valid (r*t) := _root_.unitInterval.mul_mem hr ht
      rw [F.ext_act hr,F.ext_act ht,F.ext_act h]
      exact F.scale_scale ⟨r,hr⟩ ⟨t,ht⟩ x
    zero := by
      intro x
      rw [F.ext_act (show Valid 0 from ⟨le_rfl,zero_le_one⟩)]
      exact F.act_zero x
    one := by
      intro x
      rw [F.ext_act (show Valid 1 from ⟨zero_le_one,le_rfl⟩)]
      exact F.scale_one x
    dist := by
      intro r hr x y z g
      rw [F.ext_act hr,F.ext_act hr,F.ext_act hr]
      exact F.sum_eq.mpr (F.scale_sum _ _ _ _ (F.sum_eq.mp g)) }

end SEA

-- With c ⊕ d = z ⊕ y = a, z ≤ c iff d ≤ y. This is the
-- order reversal in [0,a], including the case a = 0.
lemma reverseWithin [EffectAlgebra X] {c d z y a : X}
    (cd : Bridge.Sum c d a) (zy : Bridge.Sum z y a) (zc : le z c) : le d y := by
  obtain ⟨v,hv⟩ := zc
  obtain ⟨w,g,k⟩ := Bridge.Sum.assoc hv cd
  rw [k.cancel zy] at g
  exact g.symm.left

section
variable [SequentialEffectAlgebra X]
local notation "P" => seqProd (E:=X)

lemma infLeft {f : ℕ → X} {x b : X} (lb : ∀ i, le x (f i))
    (sup : Bridge.Supremum (fun i => P b (orthocompl (f i))) (P b (orthocompl x))) :
    Infimum (fun i => P b (f i)) (P b x) := by
  have pair (t : X) : Bridge.Sum (P b t) (P b (orthocompl t)) b :=
    ⟨_,seqProd_oplus_seqProd_orthocompl b t⟩
  refine ⟨fun i => seqProd_right_mono b (lb i), fun z hz => ?_⟩
  obtain ⟨y,hy⟩ := EffectAlgebra.le_trans (hz 0) (pair (f 0)).left
  have d : le (P b (orthocompl x)) y :=
    sup.2 y fun i => reverseWithin (pair (f i)) hy (hz i)
  exact reverseWithin (Bridge.Sum.symm hy) (pair x).symm d

lemma downToUp {f : ℕ → X} {x : X} (h : Infimum f x) :
    Bridge.Supremum (fun i => orthocompl (f i)) (orthocompl x) :=
  ⟨fun i => Bridge.flip.mpr (h.1 i), fun _ hz =>
    Bridge.swap.mpr (h.2 _ fun i => Bridge.swap.mp (hz i))⟩

lemma makeSigma
    (up : ∀ f : ℕ → X, Inc f → ∃ x, Bridge.Supremum f x)
    (mul : ∀ (b : X) (f : ℕ → X) x, Inc f → Bridge.Supremum f x →
      Bridge.Supremum (fun i => P b (f i)) (P b x))
    (closed : ∀ (b : X) (f : ℕ → X) x, Inc f → Bridge.Supremum f x →
      (∀ i, Comm P b (f i)) → Comm P b x) : Bridge.Sigma P where
  infs f hf := by
    obtain ⟨x,hx⟩ := up (fun i => orthocompl (f i)) (fun i => Bridge.flip.mpr (hf i))
    exact ⟨orthocompl x,fun i => Bridge.swap.mpr (hx.1 i),
      fun z hz => Bridge.swap'.mpr (hx.2 _ fun i => Bridge.flip.mpr (hz i))⟩
  normal f x b hf h := infLeft h.1 (mul b _ _ (fun i => Bridge.flip.mpr (hf i)) (downToUp h))
  closed f x b hf h k := by
    have g := closed b _ _ (fun i => Bridge.flip.mpr (hf i)) (downToUp h)
      (fun i => seqProd_orthocompl_comm (k i))
    simpa only [orthocompl_orthocompl] using (printedRules X).compl g

end

namespace SEA
variable (F : SEA X)

lemma upRange (f : ℕ → X) : letI := F.ea; Inc f → Up F.sum (Set.range f) := by
  let := F.ea
  intro h
  have step {n m : ℕ} (k : n ≤ m) : EffectAlgebra.le (f n) (f m) := by
    induction k with
    | refl => exact EffectAlgebra.le_refl _
    | step _ ih => exact EffectAlgebra.le_trans ih (h _)
  refine ⟨⟨_,0,rfl⟩,?_⟩
  rintro _ ⟨n,rfl⟩ _ ⟨m,rfl⟩
  exact ⟨_,⟨max n m,rfl⟩,F.order_eq.mp (step (le_max_left n m)),
    F.order_eq.mp (step (le_max_right n m))⟩

lemma supRange {f : ℕ → X} {x : X} : letI := F.ea;
    NormalSEA.Supremum F.sum (Set.range f) x ↔ Bridge.Supremum f x := by
  let := F.ea
  have ub (b : X) : (∀ d ∈ Set.range f, Below F.sum d b) ↔ ∀ i, EffectAlgebra.le (f i) b :=
    ⟨fun k i => F.order_eq.mpr (k _ ⟨i,rfl⟩),by
      rintro k _ ⟨i,rfl⟩
      exact F.order_eq.mp (k i)⟩
  exact ⟨fun ⟨h,g⟩ => ⟨(ub x).mp h,fun z k => F.order_eq.mpr (g z ((ub z).mpr k))⟩,
    fun ⟨h,g⟩ => ⟨(ub x).mpr h,fun z k => F.order_eq.mp (g z ((ub z).mp k))⟩⟩

theorem sigma : letI := F.sea; Bridge.Sigma (seqProd (E:=X)) := by
  let := F.sea
  apply makeSigma
  · intro f h
    obtain ⟨x,k⟩ := F.N1 _ (F.upRange f h)
    exact ⟨x,F.supRange.mp k⟩
  · intro b f x h s
    have k := F.N2 b _ x (F.upRange f h) (F.supRange.mpr s)
    rw [← Set.range_comp] at k
    exact F.supRange.mp k
  · intro b f x h s c
    apply F.N3 b _ x (F.upRange f h) (F.supRange.mpr s)
    rintro _ ⟨n,rfl⟩
    exact c n

end SEA
end NormalSEA
end
