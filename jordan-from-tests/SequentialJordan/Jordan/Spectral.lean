/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Tactic.Module
public import SequentialJordan.Jordan.Conditions

/-!
# Binary digits of an effect

Every effect is a norm limit of finite sums of orthogonal sharp effects that commute with it.
-/

@[expose] public section

universe uOct
set_option linter.unusedSectionVars false

open Filter Topology Sequential Sequential.Reconstruction
noncomputable section
namespace RedC
attribute [local instance] ordered scaled
variable {V : Type uOct} [OrderUnitSpace V]
local notation "U" => orderUnit V
local notation "E" => orderEffect
namespace JP
open Base
variable {S : Base V} {a b p q d x : V} {s t δ κ : ℝ} {l : List (ℝ × V)} {c c' : ℝ × V}

/-! ## Sharps -/

lemma sm (hv : 0 ≤ p) (h : t ≤ s) : t • p ≤ s • p := by
  have k := smul_nonneg (sub_nonneg.mpr h) hv
  rw [sub_smul] at k
  exact sub_nonneg.mp k

lemma commMaps (ha : E a) (hb : E b) (h : S.Comm a b) (x : V) :
    S.L a (S.L b x) = S.L b (S.L a x) := by
  rw [S.comp ha hb h,S.comp hb ha (Eq.symm h),show S.L a b = _ from h]

lemma sharpSub (hp : S.Sharp p) (hd : S.Sharp d) (dp : d ≤ p) : S.Sharp (p-d) := by
  have h : (U-p)+d ≤ U := by
    have k := add_le_add (le_refl (U-p)) dp
    rwa [sub_add_cancel] at k
  have k := S.co (S.sharpSum (S.co hp) hd h)
  rwa [show U-((U-p)+d) = p-d by abel] at k

lemma orthComm (hp : S.Sharp p) (hq : S.Sharp q) (h : p+q ≤ U) : S.Comm p q := by
  have a := S.orth hp hq.1 (le_sub_iff_add_le'.mpr h)
  have b := S.orth hq hp.1 (le_sub_iff_add_le.mpr h)
  exact a.trans b.symm

lemma compC (ha : E a) (hb : E b) (h : S.Comm a b) : S.Comm a (U-b) := by
  have k := S.rules.S6c ha hb h
  exact k

lemma TsOrth (hp : S.Sharp p) (hq : S.Sharp q) (h : p+q ≤ U) : Ts S p q = 0 := by
  have a := S.orth hp hq.1 (le_sub_iff_add_le'.mpr h)
  have b := (S.fixes (S.co hp) hq.1 (le_sub_iff_add_le'.mpr h)).1
  simp only [Ts,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.id_apply,a,b,add_zero,sub_self,smul_zero]

lemma TsSelf (hp : S.Sharp p) : Ts S p p = p := by
  have b := S.orth (S.co hp) hp.1 (by rw [sub_sub_cancel])
  simp only [Ts,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.id_apply,hp.2,b,sub_zero]
  rw [← two_smul ℝ p,smul_smul]
  norm_num

lemma TsComm (hp : S.Sharp p) (hq : S.Sharp q) (h : S.Comm p q) (x : V) :
    Ts S p (Ts S q x) = Ts S q (Ts S p x) := by
  have h1 := compC hp.1 hq.1 h
  have h2 : S.Comm (U-p) q := Eq.symm (compC hq.1 hp.1 (Eq.symm h))
  have h3 := compC (S.co hp).1 hq.1 h2
  simp only [Ts,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.id_apply,map_smul,map_add,map_sub]
  rw [commMaps hp.1 hq.1 h,commMaps hp.1 (S.co hq).1 h1,commMaps (S.co hp).1 hq.1 h2,
    commMaps (S.co hp).1 (S.co hq).1 h3]
  module

theorem b3 (S : Base V) : B3 S := fun _ _ hp hq h =>
  ⟨TsOrth hp hq h,TsComm hp hq (orthComm hp hq h)⟩

lemma pieceBound (hp : S.Sharp p) (x : V) : S.L p x ≤ ‖x‖ • p := by
  have k := S.mono hp.1 (S.le_norm x)
  rwa [map_smul,S.unit hp.1] at k

lemma coefBound (hp : S.Sharp p) (h : t • p ≤ s • p) : p = 0 ∨ t ≤ s := by
  by_cases k : t ≤ s
  · exact .inr k
  · left
    have k' : 0 < t-s := sub_pos.mpr (lt_of_not_ge k)
    have m : (t-s) • p ≤ 0 := by rw [sub_smul]; exact sub_nonpos.mpr h
    have n := smul_le_smul_of_nonneg_left m (inv_nonneg.mpr k'.le)
    rw [smul_zero,inv_smul_smul₀ k'.ne'] at n
    exact le_antisymm n hp.1.1

/-! ## Lists -/

/-- The same pieces with coefficients changed by `g`. -/
def mapc (g : ℝ → ℝ) (l : List (ℝ × V)) : List (ℝ × V) := l.map fun c => (g c.1, c.2)

@[simp] lemma mapc_nil (g : ℝ → ℝ) : mapc g ([] : List (ℝ × V)) = [] := rfl
@[simp] lemma mapc_cons (g : ℝ → ℝ) : mapc g (c :: l) = (g c.1, c.2) :: mapc g l := rfl
@[simp] lemma tot_nil : tot ([] : List (ℝ × V)) = 0 := rfl
@[simp] lemma tot_cons : tot (c :: l) = c.2 + tot l := rfl
@[simp] lemma val_nil : val ([] : List (ℝ × V)) = 0 := rfl
@[simp] lemma val_cons : val (c :: l) = c.1 • c.2 + val l := rfl
@[simp] lemma sq_nil : sq ([] : List (ℝ × V)) = 0 := rfl
@[simp] lemma sq_cons : sq (c :: l) = (c.1*c.1) • c.2 + sq l := rfl
@[simp] lemma Top_nil : Top S ([] : List (ℝ × V)) = 0 := rfl
@[simp] lemma Top_cons : Top S (c :: l) = c.1 • Ts S c.2 + Top S l := rfl
lemma orth_cons : Orth S (c :: l) ↔ S.Sharp c.2 ∧ c.2 + tot l ≤ U ∧ Orth S l := Iff.rfl

lemma sqr_eq (l : List (ℝ × V)) : sqr l = mapc (fun t => t*t) l := rfl

lemma tot_mapc (g : ℝ → ℝ) (l : List (ℝ × V)) : tot (mapc g l) = tot l := by
  induction l with
  | nil => rfl
  | cons c l ih => simp only [mapc_cons,tot_cons,ih]

lemma orth_mapc (g : ℝ → ℝ) (h : Orth S l) : Orth S (mapc g l) := by
  induction l with
  | nil => exact h
  | cons c l ih =>
    obtain ⟨a,b,k⟩ := h
    show Orth S ((g c.1, c.2) :: mapc g l)
    exact ⟨a,by show c.2 + tot (mapc g l) ≤ U; rw [tot_mapc]; exact b,ih k⟩

lemma part_mapc (g : ℝ → ℝ) (h : Part S l) : Part S (mapc g l) :=
  ⟨orth_mapc g h.1,(tot_mapc g l).trans h.2⟩

lemma mem_mapc (g : ℝ → ℝ) (h : c ∈ mapc g l) : ∃ c' ∈ l, c = (g c'.1, c'.2) := by
  obtain ⟨c',m,e⟩ := List.mem_map.mp h
  exact ⟨c',m,e.symm⟩

lemma mapc_mem (g : ℝ → ℝ) (h : c ∈ l) : (g c.1, c.2) ∈ mapc g l :=
  List.mem_map.mpr ⟨c,h,rfl⟩

lemma val_sqr (l : List (ℝ × V)) : val (sqr l) = sq l := by
  rw [sqr_eq]
  induction l with
  | nil => rfl
  | cons c l ih => simp only [mapc_cons,val_cons,sq_cons,ih]

lemma val_affine (α β : ℝ) (l : List (ℝ × V)) :
    val (mapc (fun t => α*t+β) l) = α • val l + β • tot l := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [mapc_cons,val_cons,tot_cons,ih]
    module

lemma sharp_mem (h : Orth S l) (m : c ∈ l) : S.Sharp c.2 := by
  induction l with
  | nil => cases m
  | cons c' l ih =>
    rcases List.mem_cons.mp m with e | e
    · rw [e]; exact h.1
    · exact ih h.2.2 e

lemma tot_nonneg (h : Orth S l) : 0 ≤ tot l := by
  induction l with
  | nil => exact le_rfl
  | cons c l ih => exact add_nonneg h.1.1.1 (ih h.2.2)

lemma mem_le_tot (h : Orth S l) (m : c ∈ l) : c.2 ≤ tot l := by
  induction l with
  | nil => cases m
  | cons c' l ih =>
    rcases List.mem_cons.mp m with e | e
    · rw [e]; exact le_add_of_nonneg_right (tot_nonneg h.2.2)
    · exact (ih h.2.2 e).trans (le_add_of_nonneg_left h.1.1.1)

lemma orth_mem (h : Orth S l) (hp : p + tot l ≤ U) (m : c ∈ l) : p + c.2 ≤ U :=
  (add_le_add (le_refl p) (mem_le_tot h m)).trans hp

lemma pair (h : Orth S l) (m : c ∈ l) (m' : c' ∈ l) : c.2 = c'.2 ∨ c.2 + c'.2 ≤ U := by
  induction l with
  | nil => cases m
  | cons c₀ l ih =>
    rcases List.mem_cons.mp m with e | e <;> rcases List.mem_cons.mp m' with e' | e'
    · left; rw [e,e']
    · right; rw [e]; exact orth_mem h.2.2 h.2.1 e'
    · right; rw [e',add_comm]; exact orth_mem h.2.2 h.2.1 e
    · exact ih h.2.2 e e'

lemma val_le (h : ∀ c ∈ l, c.1 • c.2 ≤ t • c.2) : val l ≤ t • tot l := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [val_cons,tot_cons,smul_add]
    exact add_le_add (h c List.mem_cons_self) (ih fun c' m => h c' (List.mem_cons_of_mem _ m))

lemma le_val (h : ∀ c ∈ l, t • c.2 ≤ c.1 • c.2) : t • tot l ≤ val l := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [val_cons,tot_cons,smul_add]
    exact add_le_add (h c List.mem_cons_self) (ih fun c' m => h c' (List.mem_cons_of_mem _ m))

lemma L_zero (hp : S.Sharp p) (h : Orth S l) (k : ∀ c ∈ l, p + c.2 ≤ U) :
    S.L p (val l) = 0 := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [val_cons,map_add,map_smul,
      S.orth hp h.1.1 (le_sub_iff_add_le'.mpr (k c List.mem_cons_self)),
      ih h.2.2 fun c' m => k c' (List.mem_cons_of_mem _ m),smul_zero,add_zero]

lemma corner (h : Orth S l) (m : c ∈ l) : S.L c.2 (val l) = c.1 • c.2 := by
  induction l with
  | nil => cases m
  | cons c₀ l ih =>
    rcases List.mem_cons.mp m with e | e
    · rw [e,val_cons,map_add,map_smul,h.1.2,
        L_zero h.1 h.2.2 fun c' m' => orth_mem h.2.2 h.2.1 m',add_zero]
    · have o := orth_mem h.2.2 h.2.1 e
      rw [val_cons,map_add,map_smul,
        S.orth (sharp_mem h.2.2 e) h.1.1 (le_sub_iff_add_le.mpr o),ih h.2.2 e,
        smul_zero,zero_add]

lemma Ts_val_zero (hp : S.Sharp p) (h : Orth S l) (k : ∀ c ∈ l, p + c.2 ≤ U) :
    Ts S p (val l) = 0 := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [val_cons,map_add,map_smul,TsOrth hp h.1 (k c List.mem_cons_self),
      ih h.2.2 fun c' m => k c' (List.mem_cons_of_mem _ m),smul_zero,add_zero]

lemma Top_zero (k : ∀ c ∈ l, Ts S c.2 x = 0) : Top S l x = 0 := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [Top_cons,LinearMap.add_apply,LinearMap.smul_apply,k c List.mem_cons_self,
      ih fun c' m => k c' (List.mem_cons_of_mem _ m),smul_zero,add_zero]

lemma Top_val (h : Orth S l) : Top S l (val l) = sq l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    have o : ∀ c' ∈ l, c.2 + c'.2 ≤ U := fun c' m => orth_mem h.2.2 h.2.1 m
    have z : Top S l c.2 = 0 := Top_zero fun c' m =>
      TsOrth (sharp_mem h.2.2 m) h.1 (by rw [add_comm]; exact o c' m)
    rw [Top_cons,val_cons,sq_cons,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_add,
      map_smul,map_smul,TsSelf h.1,Ts_val_zero h.1 h.2.2 o,z,ih h.2.2]
    simp only [smul_zero,add_zero,zero_add,smul_smul]

lemma Top_Ts {l : List (ℝ × V)}
    (k : ∀ c ∈ l, ∀ x, Ts S c.2 (Ts S q x) = Ts S q (Ts S c.2 x)) (x : V) :
    Top S l (Ts S q x) = Ts S q (Top S l x) := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [Top_cons,LinearMap.add_apply,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.smul_apply,map_add,map_smul,k c List.mem_cons_self,
      ih fun c' m => k c' (List.mem_cons_of_mem _ m)]

lemma Top_comm {l l' : List (ℝ × V)}
    (k : ∀ c ∈ l, ∀ c' ∈ l', ∀ x, Ts S c.2 (Ts S c'.2 x) = Ts S c'.2 (Ts S c.2 x)) (x : V) :
    Top S l (Top S l' x) = Top S l' (Top S l x) := by
  induction l' with
  | nil => simp
  | cons c l' ih =>
    rw [Top_cons,LinearMap.add_apply,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.smul_apply,map_add,map_smul,
      Top_Ts (fun c₁ m x => k c₁ m c List.mem_cons_self x),
      ih fun c₁ m c' m' => k c₁ m c' (List.mem_cons_of_mem _ m')]

theorem b4 (S : Base V) : B4 S := by
  intro l h
  refine ⟨Top_val h,Top_comm fun c m c' m' x => ?_⟩
  obtain ⟨c₂,m₂,e⟩ := mem_mapc (l := l) (fun t => t*t) m'
  have e' : c'.2 = c₂.2 := by rw [e]
  rw [e']
  rcases pair h m m₂ with j | j
  · rw [j]
  · exact TsComm (sharp_mem h m) (sharp_mem h m₂)
      (orthComm (sharp_mem h m) (sharp_mem h m₂) j) x

lemma sq_nonneg' (h : Orth S l) : 0 ≤ sq l := by
  induction l with
  | nil => exact le_rfl
  | cons c l ih =>
    exact add_nonneg (smul_nonneg (mul_self_nonneg _) h.1.1.1) (ih h.2.2)

theorem b5 (S : Base V) : B5 S := by
  intro l h
  obtain ⟨ho,ht⟩ := h
  have hs := orth_mapc (S := S) (fun t => t*t) ho
  refine ⟨sq_nonneg' ho,le_antisymm ?_ ?_⟩
  · have k : ∀ c ∈ sqr l, c.1 • c.2 ≤ (‖val l‖^2) • c.2 := by
      intro c m
      obtain ⟨c₂,m₂,e⟩ := mem_mapc (l := l) (fun t => t*t) m
      have hp := sharp_mem ho m₂
      have a := pieceBound hp (val l)
      rw [corner ho m₂] at a
      have b := pieceBound hp (-val l)
      rw [map_neg,corner ho m₂,norm_neg,← neg_smul] at b
      rw [e]
      rcases coefBound hp a with z | a'
      · show (c₂.1*c₂.1) • c₂.2 ≤ _
        rw [z,smul_zero,smul_zero]
      · rcases coefBound hp b with z | b'
        · show (c₂.1*c₂.1) • c₂.2 ≤ _
          rw [z,smul_zero,smul_zero]
        · exact sm hp.1.1 (by nlinarith)
    have j := val_le k
    rw [val_sqr,sqr_eq,tot_mapc,ht] at j
    exact S.norm_le (sq_nonneg' ho) (sq_nonneg _) j
  · have k : ∀ c ∈ l, c.2 = 0 ∨ |c.1| ≤ Real.sqrt ‖sq l‖ := by
      intro c m
      have hp := sharp_mem ho m
      have a := pieceBound hp (sq l)
      have a2 : S.L c.2 (val (mapc (fun t => t*t) l)) = (c.1*c.1) • c.2 :=
        corner hs (mapc_mem (fun t => t*t) m)
      have e3 : val (mapc (fun t => t*t) l) = sq l := by rw [← sqr_eq,val_sqr]
      rw [e3] at a2
      rw [a2] at a
      rcases coefBound hp a with z | a'
      · exact .inl z
      · right
        exact Real.abs_le_sqrt (by rw [pow_two]; exact a')
    have up : val l ≤ Real.sqrt ‖sq l‖ • tot l := val_le fun c m => by
      rcases k c m with z | z
      · rw [z,smul_zero,smul_zero]
      · exact sm (sharp_mem ho m).1.1 ((le_abs_self _).trans z)
    have dn : (-Real.sqrt ‖sq l‖) • tot l ≤ val l := le_val fun c m => by
      rcases k c m with z | z
      · rw [z,smul_zero,smul_zero]
      · exact sm (sharp_mem ho m).1.1 (neg_le.mp ((neg_le_abs _).trans z))
    rw [ht] at up dn
    rw [neg_smul] at dn
    have n := (S.order_norm (val l) _ (Real.sqrt_nonneg _)).mpr ⟨dn,up⟩
    have n2 := pow_le_pow_left₀ (norm_nonneg _) n 2
    rwa [Real.sq_sqrt (norm_nonneg _)] at n2

/-! ## Splitting every piece in two -/

def split (d : ℝ × V → V) (δ : ℝ) (l : List (ℝ × V)) : List (ℝ × V) :=
  l.flatMap fun c => [(c.1+δ, d c), (c.1, c.2 - d c)]

@[simp] lemma split_nil (d : ℝ × V → V) : split d δ [] = [] := rfl
@[simp] lemma split_cons (d : ℝ × V → V) :
    split d δ (c :: l) = (c.1+δ, d c) :: (c.1, c.2 - d c) :: split d δ l := rfl

lemma tot_split (d : ℝ × V → V) (l : List (ℝ × V)) : tot (split d δ l) = tot l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [split_cons,tot_cons,ih]
    abel

lemma mem_split {d : ℝ × V → V} (m : c' ∈ split d δ l) :
    ∃ c ∈ l, c' = (c.1+δ, d c) ∨ c' = (c.1, c.2 - d c) := by
  induction l with
  | nil => cases m
  | cons c l ih =>
    rw [split_cons] at m
    rcases List.mem_cons.mp m with e | e
    · exact ⟨c,List.mem_cons_self,.inl e⟩
    · rcases List.mem_cons.mp e with e | e
      · exact ⟨c,List.mem_cons_self,.inr e⟩
      · obtain ⟨c₂,m₂,k⟩ := ih e
        exact ⟨c₂,List.mem_cons_of_mem _ m₂,k⟩

lemma orth_split {d : ℝ × V → V} (h : Orth S l)
    (k : ∀ c ∈ l, S.Sharp (d c) ∧ d c ≤ c.2) : Orth S (split d δ l) := by
  induction l with
  | nil => exact h
  | cons c l ih =>
    obtain ⟨hd,dp⟩ := k c List.mem_cons_self
    rw [split_cons]
    refine ⟨hd,?_,sharpSub h.1 hd dp,?_,ih h.2.2 fun c' m => k c' (List.mem_cons_of_mem _ m)⟩
    · show d c + (c.2 - d c + tot (split d δ l)) ≤ U
      rw [tot_split,← add_assoc,add_sub_cancel]
      exact h.2.1
    · show c.2 - d c + tot (split d δ l) ≤ U
      rw [tot_split]
      exact (add_le_add (sub_le_self _ hd.1.1) le_rfl).trans h.2.1

lemma split_lo {d : ℝ × V → V} (g : ℝ → ℝ) (hd : ∀ c ∈ l, 0 ≤ d c)
    (hg : ∀ c ∈ l, g c.1 ≤ g (c.1+δ)) :
    val (mapc g l) ≤ val (mapc g (split d δ l)) := by
  induction l with
  | nil => exact le_rfl
  | cons c l ih =>
    have i := ih (fun c' m => hd c' (List.mem_cons_of_mem _ m))
      (fun c' m => hg c' (List.mem_cons_of_mem _ m))
    have j := sm (hd c List.mem_cons_self) (hg c List.mem_cons_self)
    simp only [split_cons,mapc_cons,val_cons]
    have e : g c.1 • c.2 + val (mapc g l) =
        g c.1 • d c + (g c.1 • (c.2 - d c) + val (mapc g l)) := by module
    rw [e]
    exact add_le_add j (add_le_add le_rfl i)

lemma split_hi {d : ℝ × V → V} (g : ℝ → ℝ) (hκ : 0 ≤ κ)
    (hd : ∀ c ∈ l, 0 ≤ d c ∧ d c ≤ c.2) (hg : ∀ c ∈ l, g (c.1+δ) ≤ g c.1 + κ) :
    val (mapc g (split d δ l)) ≤ val (mapc g l) + κ • tot l := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have i := ih (fun c' m => hd c' (List.mem_cons_of_mem _ m))
      (fun c' m => hg c' (List.mem_cons_of_mem _ m))
    obtain ⟨d0,dp⟩ := hd c List.mem_cons_self
    have j := sm d0 (hg c List.mem_cons_self)
    have j2 := smul_le_smul_of_nonneg_left dp hκ
    simp only [split_cons,mapc_cons,val_cons,tot_cons]
    have e : g c.1 • c.2 + val (mapc g l) + κ • (c.2 + tot l) =
        (g c.1 • d c + κ • c.2) + (g c.1 • (c.2 - d c) + (val (mapc g l) + κ • tot l)) := by
      module
    rw [e]
    refine add_le_add (j.trans ?_) (add_le_add le_rfl i)
    rw [add_smul]
    exact add_le_add le_rfl j2

lemma sandwich (_ha : E a)
    (h : ∀ c ∈ l, S.Comm a c.2 ∧ c.1 • c.2 ≤ S.L c.2 a ∧ S.L c.2 a ≤ (c.1+δ) • c.2) :
    val l ≤ S.L a (tot l) ∧ S.L a (tot l) ≤ val l + δ • tot l := by
  induction l with
  | nil => simp
  | cons c l ih =>
    obtain ⟨i,j⟩ := ih fun c' m => h c' (List.mem_cons_of_mem _ m)
    obtain ⟨cm,lo,hi⟩ := h c List.mem_cons_self
    have e : S.L a c.2 = S.L c.2 a := cm
    simp only [val_cons,tot_cons,map_add,e]
    refine ⟨add_le_add lo i,(add_le_add hi j).trans_eq ?_⟩
    module

/-! ## The tree -/

lemma cut' (sc : SupportC.SeqComplete U) (cc : S.ClosedComm)
    (ha : E a) (hb : E b) (hab : S.Comm a b) (hp : S.Sharp p) (ap : a ≤ p) :
    ∃ d, S.Sharp d ∧ d ≤ p ∧ S.L d b ≤ S.L d a ∧ S.L (U-d) a ≤ S.L (U-d) b ∧
      ∀ z, E z → S.Comm z a → S.Comm z b → S.Comm z d := by
  obtain ⟨x,y,hx,hy,xa,eq,k,m⟩ := S.signSplit sc cc ha hb hab
  obtain ⟨d,hd,xd,dy,l,n⟩ := S.supportSplit sc cc hx hy k
  refine ⟨d,hd,l p hp (xa.trans ap),?_,?_,fun z hz u v => n z hz (m z hz u v)⟩
  · rw [← sub_nonneg,← map_sub,eq,map_sub,dy,sub_zero]
    exact S.pos hd.1 hx.1
  · rw [← sub_nonpos,← map_sub,eq,map_sub,S.orth (S.co hd) hx (by rwa [sub_sub_cancel]),zero_sub]
    exact neg_nonpos.mpr (S.pos (S.co hd).1 hy.1)

lemma band' (sc : SupportC.SeqComplete U) (cc : S.ClosedComm)
    (ha : E a) (hp : S.Sharp p) (ap : a ≤ p) (ht : 0 < t) (ht' : t ≤ 1) :
    ∃ d, S.Sharp d ∧ d ≤ p ∧ t • d ≤ S.L d a ∧ S.L (U-d) a ≤ t • (U-d) ∧ S.Comm a d := by
  have hb : E (t • U) := OrderUnitSpace.isEffect_smul_unit ht.le ht'
  have k := S.realCentral cc ht ht' ha
  obtain ⟨d,hd,dp,l,h,m⟩ := cut' sc cc ha hb k hp ap
  rw [map_smul,S.unit hd.1] at l
  rw [map_smul,S.unit (S.co hd).1] at h
  exact ⟨d,hd,dp,l,h,m a ha rfl k⟩

/-- What a piece of level `n` satisfies. -/
def Good (S : Base V) (a : V) (n : ℕ) (c : ℝ × V) : Prop :=
  S.Sharp c.2 ∧ S.Comm a c.2 ∧ 0 ≤ c.1 ∧ c.1 + (2:ℝ)⁻¹^n ≤ 1 ∧
    c.1 • c.2 ≤ S.L c.2 a ∧ S.L c.2 a ≤ (c.1 + (2:ℝ)⁻¹^n) • c.2

lemma halve (sc : SupportC.SeqComplete U) (cc : S.ClosedComm) (ha : E a) {n : ℕ}
    (g : Good S a n c) :
    ∃ d, S.Sharp d ∧ d ≤ c.2 ∧ Good S a (n+1) (c.1 + (2:ℝ)⁻¹^(n+1), d) ∧
      Good S a (n+1) (c.1, c.2 - d) := by
  obtain ⟨hp,cm,c0,c1,lo,hi⟩ := g
  have hδ : (0:ℝ) < 2⁻¹^(n+1) := by positivity
  have two : (2:ℝ)⁻¹^(n+1) + 2⁻¹^(n+1) = 2⁻¹^n := by rw [pow_succ]; ring
  have ha' : E (S.L c.2 a) := S.EL hp.1 ha
  have ap : S.L c.2 a ≤ c.2 := S.left hp.1 ha
  obtain ⟨d,hd,dp,l,h,m⟩ := band' sc cc ha' hp ap (t := c.1 + 2⁻¹^(n+1))
    (by linarith) (by linarith)
  have nd : S.L d (S.L c.2 a) = S.L d a := S.nest hp hd dp a
  have hq := sharpSub hp hd dp
  have qp : c.2 - d ≤ c.2 := sub_le_self _ hd.1.1
  have nq : S.L (c.2 - d) (S.L c.2 a) = S.L (c.2 - d) a := S.nest hp hq qp a
  have fd := S.fixes hp hd.1 dp
  have fq := S.fixes hp hq.1 qp
  have qd : c.2 - d ≤ U - d := sub_le_sub_right hp.1.2 d
  have cmd : S.Comm a d := by
    have sp := (S.split_iff hp ha).mpr cm
    unfold Splits at sp
    have hb2 : E (S.L (U-c.2) a) := S.EL (S.co hp).1 ha
    have z1 : S.L d (S.L (U-c.2) a) = 0 :=
      S.orth hd hb2 ((S.left (S.co hp).1 ha).trans (sub_le_sub_left dp U))
    have z2 : S.L (S.L (U-c.2) a) d = 0 := S.rules.S4 hd.1 hb2 z1
    have k := S.addComm hd.1 ha' hb2 (by rw [← sp]; exact ha) (Eq.symm m) (z1.trans z2.symm)
    rw [← sp] at k
    exact Eq.symm k
  refine ⟨d,hd,dp,⟨hd,cmd,by linarith,by show c.1 + 2⁻¹^(n+1) + 2⁻¹^(n+1) ≤ 1; linarith,?_,?_⟩,
    ⟨hq,S.commSub ha hp.1 hd.1 dp cm cmd,c0,by show c.1 + 2⁻¹^(n+1) ≤ 1; linarith,?_,?_⟩⟩
  · show (c.1 + 2⁻¹^(n+1)) • d ≤ S.L d a
    rw [← nd]; exact l
  · show S.L d a ≤ (c.1 + 2⁻¹^(n+1) + 2⁻¹^(n+1)) • d
    have k := S.mono hd.1 hi
    rw [map_smul,fd.2,nd] at k
    rw [add_assoc,two]; exact k
  · show c.1 • (c.2 - d) ≤ S.L (c.2 - d) a
    have k := S.mono hq.1 lo
    rwa [map_smul,fq.2,nq] at k
  · show S.L (c.2 - d) a ≤ (c.1 + 2⁻¹^(n+1)) • (c.2 - d)
    have k := S.mono hq.1 h
    rwa [S.nest (S.co hd) hq qd,map_smul,(S.fixes (S.co hd) hq.1 qd).2,nq] at k

open Classical in
/-- The upper half of a piece. -/
def pick (S : Base V) (a : V) (n : ℕ) (c : ℝ × V) : V :=
  if h : ∃ d, S.Sharp d ∧ d ≤ c.2 ∧ Good S a (n+1) (c.1 + (2:ℝ)⁻¹^(n+1), d) ∧
      Good S a (n+1) (c.1, c.2 - d) then h.choose else 0

lemma pick_spec (sc : SupportC.SeqComplete U) (cc : S.ClosedComm) (ha : E a) {n : ℕ}
    (g : Good S a n c) :
    S.Sharp (pick S a n c) ∧ pick S a n c ≤ c.2 ∧
      Good S a (n+1) (c.1 + (2:ℝ)⁻¹^(n+1), pick S a n c) ∧
      Good S a (n+1) (c.1, c.2 - pick S a n c) := by
  have h := halve sc cc ha g
  unfold pick
  rw [dite_eq_left h]
  exact h.choose_spec

/-- The nested bisection tree of the effect `a`. -/
def tree (S : Base V) (a : V) : ℕ → List (ℝ × V)
  | 0 => [(0, U)]
  | n+1 => split (pick S a n) ((2:ℝ)⁻¹^(n+1)) (tree S a n)

lemma tree_good (sc : SupportC.SeqComplete U) (cc : S.ClosedComm) (ha : E a) (n : ℕ) :
    Part S (tree S a n) ∧ ∀ c ∈ tree S a n, Good S a n c := by
  induction n with
  | zero =>
    have hu : S.Sharp U := S.compression_base.one
    refine ⟨⟨⟨hu,by simp,trivial⟩,by simp [tree]⟩,?_⟩
    intro c m
    have e : c = (0, U) := by simpa [tree] using m
    have k : S.L U a = a := S.rules.S3 ha
    rw [e]
    refine ⟨hu,(S.unit ha).trans k.symm,le_rfl,by norm_num,?_,?_⟩
    · show (0:ℝ) • U ≤ S.L U a
      rw [zero_smul,k]; exact ha.1
    · show S.L U a ≤ ((0:ℝ) + 2⁻¹^0) • U
      rw [k,pow_zero,zero_add,one_smul]; exact ha.2
  | succ n ih =>
    obtain ⟨⟨ho,ht⟩,hg⟩ := ih
    have sp := fun c m => pick_spec sc cc ha (hg c m)
    refine ⟨⟨orth_split ho fun c m => ⟨(sp c m).1,(sp c m).2.1⟩,
      (tot_split _ _).trans ht⟩,?_⟩
    intro c' m
    obtain ⟨c,mc,e | e⟩ := mem_split m
    · rw [e]; exact (sp c mc).2.2.1
    · rw [e]; exact (sp c mc).2.2.2

lemma approx (sc : SupportC.SeqComplete U) (cc : S.ClosedComm) (ha : E a) (n : ℕ) :
    val (tree S a n) ≤ a ∧ a ≤ val (tree S a n) + (2:ℝ)⁻¹^n • U := by
  obtain ⟨⟨_,ht⟩,hg⟩ := tree_good sc cc ha n
  have k := sandwich (δ := (2:ℝ)⁻¹^n) ha fun c m =>
    ⟨(hg c m).2.1,(hg c m).2.2.2.2.1,(hg c m).2.2.2.2.2⟩
  rwa [ht,S.unit ha] at k

lemma approx_norm (sc : SupportC.SeqComplete U) (cc : S.ClosedComm) (ha : E a) (n : ℕ) :
    ‖a - val (tree S a n)‖ ≤ (2:ℝ)⁻¹^n := by
  obtain ⟨lo,hi⟩ := approx sc cc ha n
  exact S.norm_le (sub_nonneg.mpr lo) (by positivity) (sub_le_iff_le_add'.mpr hi)

theorem b1 (S : Base V) (sc : SupportC.SeqComplete U) (cc : S.ClosedComm) : B1 S := by
  intro a ha
  refine ⟨tree S a,fun n => ?_,fun n => ?_⟩
  · obtain ⟨hp,hg⟩ := tree_good sc cc ha n
    exact ⟨hp,fun c m => ⟨(hg c m).2.2.1,(hg c m).2.2.2.1,(hg c m).2.1,
      (hg c m).2.2.2.2.1,(hg c m).2.2.2.2.2⟩⟩
  · obtain ⟨_,hg⟩ := tree_good sc cc ha n
    exact ⟨pick S a n,fun c m =>
      ⟨(pick_spec sc cc ha (hg c m)).1,(pick_spec sc cc ha (hg c m)).2.1⟩,rfl⟩

theorem b2 (S : Base V) (sc : SupportC.SeqComplete U) (cc : S.ClosedComm) : B2 S := by
  intro x ε hε
  obtain ⟨N,hN⟩ : ∃ N : ℝ, N = ‖x‖+1 := ⟨_,rfl⟩
  have N0 : 0 < N := by rw [hN]; positivity
  have ne : 2*N ≠ 0 := by positivity
  have h1 : x ≤ N • U := (S.le_norm x).trans (sm OrderUnitSpace.ousUnit_nonneg (by linarith))
  have h2 : -x ≤ N • U := by
    have k := S.le_norm (-x)
    rw [norm_neg] at k
    exact k.trans (sm OrderUnitSpace.ousUnit_nonneg (by linarith))
  have p0 : 0 ≤ x + N • U := neg_le_iff_add_nonneg.mp (neg_le.mp h2)
  have ha : E ((2*N)⁻¹ • (x + N • U)) := by
    refine ⟨smul_nonneg (by positivity) p0,?_⟩
    have k : x + N • U ≤ (2*N) • U := by
      rw [two_mul,add_smul]; exact add_le_add h1 le_rfl
    have j := smul_le_smul_of_nonneg_left k (inv_nonneg.mpr (by positivity : (0:ℝ) ≤ 2*N))
    rwa [inv_smul_smul₀ ne] at j
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε/(2*N) by positivity)
    (show (2:ℝ)⁻¹ < 1 by norm_num)
  obtain ⟨hp,_⟩ := tree_good sc cc ha n
  have an := approx_norm sc cc ha n
  refine ⟨mapc (fun t => (2*N)*t+(-N)) (tree S _ n),part_mapc _ hp,?_⟩
  rw [val_affine,hp.2]
  have e : x - ((2*N) • val (tree S ((2*N)⁻¹ • (x + N • U)) n) + (-N) • U) =
      (2*N) • ((2*N)⁻¹ • (x + N • U) - val (tree S ((2*N)⁻¹ • (x + N • U)) n)) := by
    rw [smul_sub,smul_inv_smul₀ ne]
    module
  rw [e,norm_smul,Real.norm_of_nonneg (by positivity)]
  calc 2*N*‖(2*N)⁻¹ • (x + N • U) - val (tree S ((2*N)⁻¹ • (x + N • U)) n)‖
      ≤ 2*N*(2:ℝ)⁻¹^n := mul_le_mul_of_nonneg_left an (by positivity)
    _ ≤ 2*N*(ε/(2*N)) := mul_le_mul_of_nonneg_left hn.le (by positivity)
    _ = ε := by field_simp

lemma sq_sqrt (h : ∀ c ∈ l, 0 ≤ c.1) : sq (mapc Real.sqrt l) = val l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [mapc_cons,sq_cons,val_cons,
      ih fun c' m => h c' (List.mem_cons_of_mem _ m),
      Real.mul_self_sqrt (h c List.mem_cons_self)]

theorem c7 (S : Base V) (sc : SupportC.SeqComplete U) (cc : S.ClosedComm) : C7 S := by
  intro a ha
  have good := tree_good sc cc ha
  have step : ∀ n, ‖val (mapc Real.sqrt (tree S a (n+1))) - val (mapc Real.sqrt (tree S a n))‖
      ≤ Real.sqrt ((2:ℝ)⁻¹^(n+1)) := by
    intro n
    obtain ⟨hp,hg⟩ := good n
    have sp := fun c m => pick_spec sc cc ha (hg c m)
    have hδ : (0:ℝ) ≤ 2⁻¹^(n+1) := by positivity
    have lo := split_lo (l := tree S a n) (d := pick S a n) (δ := (2:ℝ)⁻¹^(n+1)) Real.sqrt
      (fun c m => (sp c m).1.1.1)
      (fun c m => Real.sqrt_le_sqrt (by linarith))
    have hi := split_hi (l := tree S a n) (d := pick S a n) (δ := (2:ℝ)⁻¹^(n+1)) Real.sqrt
      (Real.sqrt_nonneg ((2:ℝ)⁻¹^(n+1)))
      (fun c m => ⟨(sp c m).1.1.1,(sp c m).2.1⟩)
      (fun c m => by
        have c0 := (hg c m).2.2.1
        rw [Real.sqrt_le_iff]
        refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),?_⟩
        nlinarith [Real.sq_sqrt c0,Real.sq_sqrt hδ,Real.sqrt_nonneg c.1,
          Real.sqrt_nonneg ((2:ℝ)⁻¹^(n+1)),
          mul_nonneg (Real.sqrt_nonneg c.1) (Real.sqrt_nonneg ((2:ℝ)⁻¹^(n+1)))])
    rw [hp.2] at hi
    exact S.norm_le (sub_nonneg.mpr lo) (Real.sqrt_nonneg _) (sub_le_iff_le_add'.mpr hi)
  have geo : ∀ n, dist (val (mapc Real.sqrt (tree S a n)))
      (val (mapc Real.sqrt (tree S a (n+1)))) ≤ 1 * (3/4:ℝ)^n := by
    intro n
    rw [dist_eq_norm,norm_sub_rev,one_mul]
    refine (step n).trans ?_
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [← pow_mul,mul_comm,pow_mul]
    calc (2:ℝ)⁻¹^(n+1) ≤ 2⁻¹^n := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
      _ ≤ ((3/4:ℝ)^2)^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have cau := cauchySeq_of_le_geometric (3/4:ℝ) 1 (by norm_num) geo
  have := S.complete
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete cau
  refine ⟨fun n => mapc Real.sqrt (tree S a n),y,fun n => part_mapc _ (good n).1,hy,?_⟩
  have e : (fun n => sq (mapc Real.sqrt (tree S a n))) = fun n => val (tree S a n) :=
    funext fun n => sq_sqrt fun c m => ((good n).2 c m).2.2.1
  rw [e,tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2:ℝ)⁻¹ < 1))
  rw [norm_sub_rev]
  exact approx_norm sc cc ha n

end JP
end RedC
end
