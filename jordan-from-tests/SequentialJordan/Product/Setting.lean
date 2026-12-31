/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Tactic.Module
public import SequentialJordan.Product.SharpComplement

/-!
# The setting, and from norm symmetry to the identity

`RedC.Setting V` is a product on the effects of `V` with all laws used, together with suprema of increasing
sequences of effects and their compatibility with commutation. `Setting.ofRules` builds it.

Write `L p` for the linear extension of `p ∘ ·`. This file derives sharp effects as cuts of any element,
and shows that `‖p ∘ q‖ = ‖q ∘ p‖` for all sharp `p` and `q` (the property `N`) gives the identity
`L p q + L p′ q′ = L q p + L q′ p′` (`Identity`).
-/

@[expose] public section

universe uOct


namespace SupportC
variable {V : Type*} [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V]

def E (u x : V) : Prop := 0 ≤ x ∧ x ≤ u

def SeqComplete (u : V) : Prop :=
  ∀ f : ℕ → V, (∀ n, E u (f n)) → (∀ n, f n ≤ f (n+1)) →
  ∃ s, E u s ∧ (∀ n, f n ≤ s) ∧ (∀ z, E u z → (∀ n, f n ≤ z) → s ≤ z)

structure Rules (u : V) (L : V → V → V) : Prop where
  closed : ∀ {a b}, E u a → E u b → E u (L a b)
  S1 : ∀ {a b c}, E u a → E u b → E u c → E u (b+c) → L a (b+c) = L a b + L a c
  S3 : ∀ {a}, E u a → L u a = a
  S4 : ∀ {a b}, E u a → E u b → L a b = 0 → L b a = 0
  S5 : ∀ {a b c}, E u a → E u b → E u c → L a b = L b a → L a (L b c) = L (L a b) c
  S6c : ∀ {a b}, E u a → E u b → L a b = L b a → L a (u-b) = L (u-b) a

variable {u a b x y : V} {L : V → V → V}

lemma compl (ha : E u a) : E u (u-a) :=
  ⟨sub_nonneg.mpr ha.2, sub_le_self _ ha.1⟩

lemma infs (sc : SeqComplete u) (f : ℕ → V) (hf : ∀ n, E u (f n))
    (hd : ∀ n, f (n+1) ≤ f n) :
    ∃ p, E u p ∧ (∀ n, p ≤ f n) ∧ (∀ z, E u z → (∀ n, z ≤ f n) → z ≤ p) := by
  obtain ⟨s,hs,hub,least⟩ := sc (fun n => u - f n) (fun n => compl (hf n))
    (fun n => sub_le_sub_left (hd n) u)
  refine ⟨u-s, compl hs, fun n => ?_, fun z hz h => ?_⟩
  · simpa only [sub_sub_cancel] using sub_le_sub_left (hub n) u
  · have k := least (u-z) (compl hz) (fun n => sub_le_sub_left (h n) u)
    simpa only [sub_sub_cancel] using sub_le_sub_left k u

namespace Rules
variable (R : Rules u L)
include R

lemma unit (ha : E u a) : L a u = a := by
  have hz : E u 0 := ⟨le_rfl, ha.1.trans ha.2⟩
  have h := R.S1 ha hz hz (by rwa [add_zero])
  rw [add_zero] at h
  have h0 : L a 0 = 0 := add_eq_left.mp h.symm
  simpa only [sub_zero, R.S3 ha] using R.S6c ha hz (h0.trans (R.S4 ha hz h0).symm)

lemma mono (ha : E u a) (hx : E u x) (hy : E u y) (h : x ≤ y) : L a x ≤ L a y := by
  have hd : E u (y-x) := ⟨sub_nonneg.mpr h, (sub_le_self _ hx.1).trans hy.2⟩
  have he := R.S1 ha hx hd (by rwa [add_sub_cancel])
  rw [add_sub_cancel] at he
  exact he.symm ▸ (le_add_of_nonneg_right (R.closed ha hd).1 : L a x ≤ L a x + L a (y-x))

lemma split (ha : E u a) (hb : E u b) : L a b + L a (u-b) = a := by
  have h := R.S1 ha hb (compl hb) (by rw [add_sub_cancel]; exact ⟨ha.1.trans ha.2, le_rfl⟩)
  rw [add_sub_cancel, R.unit ha] at h
  exact h.symm

lemma sharpCompl (ha : E u a) (h : L a a = a) : L (u-a) (u-a) = u-a := by
  have hs := R.split ha ha
  rw [h] at hs
  have k := R.split (compl ha) ha
  rw [R.S4 ha (compl ha) (add_eq_left.mp hs), zero_add] at k
  exact k

omit [IsOrderedAddMonoid V] in
lemma commuteMul (ha : E u a) (hb : E u b) (hx : E u x)
    (hab : L a b = L b a) (hax : L a x = L x a) (hbx : L b x = L x b) :
    L a (L b x) = L (L b x) a := by
  rw [R.S5 ha hb hx hab, hab, ← R.S5 hb ha hx hab.symm, hax, R.S5 hb hx ha hbx]

omit R in
def powers (op : V → V → V) (v : V) : ℕ → V
  | 0 => v
  | n+1 => op v (powers op v n)

omit [IsOrderedAddMonoid V] in
lemma powEff (hb : E u b) (n : ℕ) : E u (powers L b n) := by
  induction n with
  | zero => exact hb
  | succ n ih => exact R.closed hb ih

omit [IsOrderedAddMonoid V] in
lemma commutePow (ha : E u a) (hb : E u b) (h : L a b = L b a) (n : ℕ) :
    L a (powers L b n) = L (powers L b n) a := by
  suffices L a (powers L b n) = L (powers L b n) a ∧
      L b (powers L b n) = L (powers L b n) b from this.1
  induction n with
  | zero => exact ⟨h,rfl⟩
  | succ n ih =>
    exact ⟨R.commuteMul ha hb (R.powEff hb n) h ih.1 ih.2,
           R.commuteMul hb hb (R.powEff hb n) rfl ih.2 ih.2⟩

lemma dropEq (hb : E u b) (n : ℕ) :
    powers L b (n+1) + L (u-b) (powers L b n) = powers L b n := by
  have hc := (R.commutePow hb hb rfl n).symm
  have hs := R.split (R.powEff hb n) hb
  rw [R.S6c (R.powEff hb n) hb hc, hc] at hs
  exact hs

omit [IsOrderedAddMonoid V] in
lemma fixedPow (ha : E u a) (hb : E u b) (h : L a b = L b a) (hf : L a b = a)
    (n : ℕ) : L a (powers L b n) = a := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [powers, R.S5 ha hb (R.powEff hb n) h, hf, ih]

lemma sharpInf (hb : E u b) {p : V} (hp : E u p)
    (lower : ∀ n, p ≤ powers L b n)
    (greatest : ∀ z, E u z → (∀ n, z ≤ powers L b n) → z ≤ p) : L p p = p := by
  have hpw := R.powEff hb
  have vanish (d : V) (h0 : 0 ≤ d) (hle : ∀ n, p+d ≤ powers L b n) : d = 0 := by
    have he : E u (p+d) := ⟨add_nonneg hp.1 h0, (hle 0).trans hb.2⟩
    exact le_antisymm (le_of_add_le_add_left ((greatest _ he hle).trans_eq (add_zero p).symm)) h0
  have hz : L (u-b) p = 0 := by
    apply vanish _ (R.closed (compl hb) hp).1
    intro n
    exact (add_le_add (lower (n+1)) (R.mono (compl hb) hp (hpw n) (lower n))).trans_eq
      (R.dropEq hb n)
  have hr := R.S4 (compl hb) hp hz
  have hc := R.S6c hp (compl hb) (hr.trans hz.symm)
  rw [sub_sub_cancel] at hc
  have hf := R.split hp hb
  rw [hr, add_zero] at hf
  have hk : L (u-p) p = 0 := by
    apply vanish _ (R.closed (compl hp) hp).1
    intro n
    have hcp := (R.commutePow hp hb hc n).symm
    have hs := R.split (hpw n) hp
    rw [R.S6c (hpw n) hp hcp, hcp, R.fixedPow hp hb hc hf n] at hs
    exact (add_le_add le_rfl (R.mono (compl hp) hp (hpw n) (lower n))).trans_eq hs
  have hs := R.split hp hp
  rw [R.S4 (compl hp) hp hk, add_zero] at hs
  exact hs
end Rules
end SupportC

noncomputable section
open Filter Topology Sequential Sequential.Reconstruction
namespace RedC

variable {V : Type uOct} [OrderUnitSpace V]
local notation "U" => orderUnit V
local notation "E" => orderEffect
local instance ordered : IsOrderedAddMonoid V where
  add_le_add_left a b h c := by
    rw [add_comm a, add_comm b]
    exact OrderUnitSpace.add_le_add_left _ _ h _
local instance scaled : PosSMulMono ℝ V where
  smul_le_smul_of_nonneg_left _ h _ _ k := OrderUnitSpace.smul_nonneg_mono _ h k

/- The ambient class supplies the real normed space, partial order (hence
   pointedness), order compatibility, positive unit and order bounds.
   FiveProduct supplies only sp, closed, S1, S3, S4, S5, S6_compl and S6_sum. -/
structure Base (V : Type uOct) [OrderUnitSpace V] extends FiveProduct V where
  complete : CompleteSpace V
  cone_closed : IsClosed {x : V | 0 ≤ x}
  order_norm : OrderNorm V

def IntervalSup (f : ℕ → V) (x : V) : Prop :=
  E x ∧ (∀ i, f i ≤ x) ∧ ∀ y, E y → (∀ i, f i ≤ y) → x ≤ y

structure Setting (V : Type uOct) [OrderUnitSpace V] extends Base V where
  SC : SupportC.SeqComplete (orderUnit V)
  CC : ∀ (f : ℕ → V) (x a : V), (∀ i, orderEffect (f i)) →
    (∀ i, f i ≤ f (i+1)) → IntervalSup f x → orderEffect a →
    (∀ i, sp a (f i) = sp (f i) a) → sp a x = sp x a

namespace Base
variable (S : Base V) {a b c p q x y z d : V} {s t : ℝ}

def L (a : V) : V →ₗ[ℝ] V := by
  classical
  exact if h : E a then (left_map S.order_norm S.toBareProduct a h).choose else 0

lemma spec (ha : E a) : IsLeftMap S.toBareProduct a (S.L a) := by
  unfold L
  rw [dite_eq_left ha]
  exact (left_map S.order_norm S.toBareProduct a ha).choose_spec

lemma onE (ha : E a) (hb : E b) : S.L a b = S.sp a b := (S.spec ha).1 _ hb
lemma unit (ha : E a) : S.L a U = a := (S.spec ha).2.2
lemma pos (ha : E a) (hx : 0 ≤ x) : 0 ≤ S.L a x := (S.spec ha).2.1 _ hx
lemma mono (ha : E a) : Monotone (S.L a) := by
  intro x y h
  have k := S.pos ha (sub_nonneg.mpr h)
  rwa [map_sub, sub_nonneg] at k
lemma EL (ha : E a) (hb : E b) : E (S.L a b) :=
  (S.onE ha hb).symm ▸ S.closed _ _ ha hb
lemma left (ha : E a) (hb : E b) : S.L a b ≤ a := (S.mono ha hb.2).trans_eq (S.unit ha)

lemma rules : SupportC.Rules U (fun x y => S.L x y) where
  closed := fun ha hb => S.EL ha hb
  S1 := fun _ _ _ _ => map_add _ _ _
  S3 := by intro a ha; exact (S.onE OrderUnitSpace.isEffect_unit ha).trans (S.S3 _ ha)
  S4 := by
    intro a b ha hb h
    exact (S.onE hb ha).trans (S.S4 _ _ ha hb ((S.onE ha hb).symm.trans h))
  S5 := by
    intro a b c ha hb hc h
    change S.L a b = S.L b a at h
    rw [S.onE ha hb, S.onE hb ha] at h
    rw [S.onE ha (S.EL hb hc), S.onE (S.EL ha hb) hc, S.onE hb hc, S.onE ha hb,
      S.S5 _ _ _ ha hb hc h]
  S6c := by
    intro a b ha hb h
    have he : E (U-b) := SupportC.compl hb
    exact (S.onE ha he).trans ((S.S6_compl _ _ ha hb
      ((S.onE ha hb).symm.trans (h.trans (S.onE hb ha)))).trans (S.onE he ha).symm)

def Sharp (p : V) := E p ∧ S.L p p = p
def N := ∀ ⦃p q : V⦄, S.Sharp p → S.Sharp q → ‖S.L p q‖ = ‖S.L q p‖
def Comm (a b : V) := S.L a b = S.L b a

lemma alt (hp : S.Sharp p) : S.toBareProduct.IsSharp p :=
  ⟨hp.1,(S.onE hp.1 hp.1).symm.trans hp.2⟩
lemma co (hp : S.Sharp p) : S.Sharp (U-p) :=
  ⟨SupportC.compl hp.1,S.rules.sharpCompl hp.1 hp.2⟩
lemma face (hp : S.Sharp p) (hx : E x) (h : Below x p) :
    S.L p x = x ∧ S.L x p = x ∧ x ≤ p := by
  obtain ⟨h₁,h₂,h₃,_⟩ := sharp_fixes_face S.order_norm _ (S.alt hp) hx h
  exact ⟨(S.onE hp.1 hx).trans h₁,(S.onE hx hp.1).trans h₂,h₃⟩
lemma fixes (hp : S.Sharp p) (hx : E x) (h : x ≤ p) :
    S.L p x = x ∧ S.L x p = x :=
  let k := S.face hp hx ⟨1,zero_le_one,by rwa [one_smul]⟩
  ⟨k.1,k.2.1⟩
lemma addComm (ha : E a) (hb : E b) (hc : E c) (hs : E (b+c))
    (h : S.Comm a b) (k : S.Comm a c) : S.Comm a (b+c) := by
  unfold Comm at *
  rw [S.onE ha hb, S.onE hb ha] at h
  rw [S.onE ha hc, S.onE hc ha] at k
  rw [S.onE ha hs, S.onE hs ha, S.S6_sum _ _ _ ha hb hc hs h k]
include S
lemma le_norm (x : V) : x ≤ ‖x‖ • U := ((S.order_norm x _ (norm_nonneg x)).mp le_rfl).2
lemma norm_le (hx : 0 ≤ x) (ht : 0 ≤ t) (h : x ≤ t • U) : ‖x‖ ≤ t :=
  (S.order_norm x t ht).mpr ⟨(neg_nonpos.mpr (smul_nonneg ht OrderUnitSpace.ousUnit_nonneg)).trans hx,h⟩
lemma nmono (hx : 0 ≤ x) (h : x ≤ y) : ‖x‖ ≤ ‖y‖ :=
  S.norm_le hx (norm_nonneg y) (h.trans (S.le_norm y))
lemma nle (hx : E x) : ‖x‖ ≤ 1 := S.norm_le hx.1 zero_le_one (by rw [one_smul]; exact hx.2)
lemma nsharp (hp : S.Sharp p) (hn : p ≠ 0) : ‖p‖ = 1 := by
  have h := norm_pos_iff.mpr hn
  have he : E (‖p‖⁻¹ • p) := by
    refine ⟨smul_nonneg (by positivity) hp.1.1, ?_⟩
    simpa only [inv_smul_smul₀ h.ne'] using
      smul_le_smul_of_nonneg_left (S.le_norm p) (inv_pos.mpr h).le
  have k := S.nmono he.1 (S.face hp he ⟨_, (inv_pos.mpr h).le,le_rfl⟩).2.2
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr h).le,inv_mul_cancel₀ h.ne'] at k
  exact le_antisymm (S.nle hp.1) k
lemma contract (ha : E a) (hx : 0 ≤ x) : ‖S.L a x‖ ≤ ‖x‖ := by
  have k := S.mono ha (S.le_norm x)
  rw [map_smul, S.unit ha] at k
  exact S.norm_le (S.pos ha hx) (norm_nonneg _) (k.trans (smul_le_smul_of_nonneg_left ha.2 (norm_nonneg _)))

omit S in
lemma extE {A B : V →ₗ[ℝ] V} (h : ∀ x, E x → A x = B x) (v : V) : A v = B v := by
  have k (x : V) (hx : 0 ≤ x) : A x = B x := by
    obtain ⟨r,hr,hu⟩ := OrderUnitSpace.archimedean x
    have ht : 0 < r+1 := by linarith
    have hh : x ≤ (r+1) • U := hu.trans
      (OrderUnitSpace.smul_le_smul_of_le_of_nonneg (by linarith) OrderUnitSpace.ousUnit_nonneg)
    have he : E ((r+1)⁻¹ • x) := ⟨smul_nonneg (by positivity) hx, by
      simpa only [inv_smul_smul₀ ht.ne'] using smul_le_smul_of_nonneg_left hh (inv_pos.mpr ht).le⟩
    simpa only [map_smul, smul_inv_smul₀ ht.ne'] using congrArg ((r+1) • ·) (h _ he)
  obtain ⟨r,hr,hu⟩ := OrderUnitSpace.archimedean (-v)
  have he := k (v + r • U) (by simpa [add_comm] using neg_le_iff_add_nonneg.mp hu)
  rwa [map_add, map_add, k _ (smul_nonneg hr OrderUnitSpace.ousUnit_nonneg),add_left_inj] at he

lemma comp (ha : E a) (hb : E b) (hc : S.Comm a b) (x : V) :
    S.L a (S.L b x) = S.L (S.L a b) x :=
  extE (A := (S.L a).comp (S.L b)) (B := S.L (S.L a b))
    (fun _ hx => S.rules.S5 ha hb hx hc) x

lemma nest (hp : S.Sharp p) (hq : S.Sharp q) (h : q ≤ p) (x : V) :
    S.L q (S.L p x) = S.L q x := by
  obtain ⟨a,b⟩ := S.fixes hp hq.1 h
  rw [S.comp hq.1 hp.1 (b.trans a.symm), b]


lemma rightLimit {f : ℕ → V} (h : Tendsto f atTop (𝓝 x)) (k : ∀ᶠ n in atTop, f n ≤ y) :
    x ≤ y := by
  apply sub_nonneg.mp
  apply S.cone_closed.mem_of_tendsto (tendsto_const_nhds.sub h)
  exact k.mono fun _ he => sub_nonneg.mpr he

lemma leftLimit {f : ℕ → V} (h : Tendsto f atTop (𝓝 x)) (k : ∀ᶠ n in atTop, y ≤ f n) :
    y ≤ x := by
  apply sub_nonneg.mp
  apply S.cone_closed.mem_of_tendsto (h.sub tendsto_const_nhds)
  exact k.mono fun _ he => sub_nonneg.mpr he

lemma copies (ha : E a) (hb : E b) (h : S.Comm a b) (n : ℕ) (hn : E (n • b)) :
    S.Comm a (n • b) := by
  induction n with
  | zero =>
    rw [zero_smul]
    exact (map_zero (S.L a)).trans (S.rules.S4 ha OrderUnitSpace.isEffect_zero (map_zero _)).symm
  | succ n ih =>
    rw [succ_nsmul] at *
    have he : E (n • b) :=
      ⟨nsmul_nonneg hb.1 _, (le_add_of_nonneg_right hb.1).trans hn.2⟩
    exact S.addComm ha he hb hn (ih he) h

def Central (r : ℝ) := ∀ ⦃x : V⦄, E x → S.Comm x (r • U)

lemma fraction (m n : ℕ) (hn : 0 < (n : ℝ)) (hm : (m:ℝ)/n ≤ 1) :
    S.Central ((m:ℝ)/n) := by
  have hi : (n:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ n by exact_mod_cast hn))
  have he {a : V} (ha : E a) : E ((n:ℝ)⁻¹ • a) := OrderUnitSpace.isEffect_smul (by positivity) hi ha
  have self {a : V} (ha : E a) : S.Comm ((n:ℝ)⁻¹ • a) a := by
    have h : n • ((n:ℝ)⁻¹ • a) = a := by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hn.ne']
    simpa only [h] using S.copies (he ha) (he ha) rfl n (h.symm ▸ ha)
  intro x hx
  have hc := S.rules.S6c (he (SupportC.compl hx)) (SupportC.compl hx) (self (SupportC.compl hx))
  rw [sub_sub_cancel] at hc
  have e : (n:ℝ)⁻¹ • x + (n:ℝ)⁻¹ • (U-x) = (n:ℝ)⁻¹ • U := by rw [← smul_add,add_sub_cancel]
  have k := S.addComm hx (he hx) (he (SupportC.compl hx)) (e.symm ▸ he OrderUnitSpace.isEffect_unit)
    (Eq.symm (self hx)) hc.symm
  rw [e] at k
  have r : m • ((n:ℝ)⁻¹ • U) = ((m:ℝ)/n) • U := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, div_eq_mul_inv]
  simpa only [r] using S.copies hx (he OrderUnitSpace.isEffect_unit) k m
    (r.symm ▸ (show E (((m:ℝ)/n) • U) from OrderUnitSpace.isEffect_smul_unit (by positivity) hm))

lemma realCentral (cc : ∀ (f : ℕ → V) (x a : V), (∀ i, E (f i)) →
    (∀ i, f i ≤ f (i+1)) → IntervalSup f x → E a →
    (∀ i, S.sp a (f i) = S.sp (f i) a) → S.sp a x = S.sp x a)
    (ht : 0 < t) (ht' : t ≤ 1) : S.Central t := by
  obtain ⟨f,hf,hr,hl⟩ := Rat.denseRange_cast.exists_seq_strictMono_tendsto_of_lt
    Rat.cast_strictMono.monotone ht
  let g (i : ℕ) := (f i : ℝ) • U
  have he (i) : E (g i) := OrderUnitSpace.isEffect_smul_unit (hr i).1.le ((hr i).2.le.trans ht')
  have htu : E (t • U) := OrderUnitSpace.isEffect_smul_unit ht.le ht'
  have hg : Tendsto g atTop (𝓝 (t • U)) := hl.smul_const _
  have mono : Monotone g := fun i j h => OrderUnitSpace.smul_le_smul_of_le_of_nonneg
    (Rat.cast_strictMono.monotone (hf.monotone h)) OrderUnitSpace.ousUnit_nonneg
  have sup : IntervalSup g (t • U) :=
    ⟨htu, fun i => OrderUnitSpace.smul_le_smul_of_le_of_nonneg (hr i).2.le OrderUnitSpace.ousUnit_nonneg,
      fun _ _ h => S.rightLimit hg (Eventually.of_forall h)⟩
  intro a ha
  unfold Comm
  rw [S.onE ha htu,S.onE htu ha]
  apply cc g _ _ he (fun i => mono (Nat.le_succ i)) sup ha
  intro i
  rw [← S.onE ha (he i),← S.onE (he i) ha]
  have hn : 0 ≤ (f i).num := Rat.num_nonneg.mpr (by exact_mod_cast (hr i).1.le)
  have eq : ((f i).num.toNat : ℝ) / (f i).den = (f i : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn, Rat.cast_def]
  have k := S.fraction (f i).num.toNat (f i).den (by exact_mod_cast (f i).den_pos)
    (eq.trans_le ((hr i).2.le.trans ht'))
  rw [eq] at k
  exact k ha

lemma scalar (hc : S.Central t) (x : V) : S.L (t • U) x = t • x := by
  refine extE (A := S.L _) (B := t • LinearMap.id) (fun y hy => ?_) x
  change S.L (t • U) y = t • y
  rw [← show S.L y (t • U) = _ from hc hy,map_smul,S.unit hy]

def axis (p : V) (a : ℝ) := p + a • (U-p)
def T (p : V) (s : ℝ) := s • S.L (axis p s⁻¹)
def R (p : V) (s : ℝ) := S.L (axis (U-p) s⁻¹)

omit S in
lemma axisE (hp : E p) (hs : 1 ≤ s) : E (axis p s⁻¹) := by
  have hi : 0 ≤ s⁻¹ := by positivity
  exact ⟨add_nonneg hp.1 (smul_nonneg hi (SupportC.compl hp).1),
    (add_le_add_right (OrderUnitSpace.smul_le_smul_of_le_of_nonneg (inv_le_one_of_one_le₀ hs)
      (SupportC.compl hp).1) p).trans_eq (by rw [one_smul,add_sub_cancel])⟩

lemma axisP (hp : S.Sharp p) (hs : 1 ≤ s) :
    S.L p (axis p s⁻¹) = p ∧ S.L (axis p s⁻¹) p = p := by
  have h : S.L p (axis p s⁻¹) = p := by
    rw [axis,map_add,map_smul,map_sub,hp.2,S.unit hp.1,sub_self,smul_zero,add_zero]
  have he := axisE hp.1 hs
  have h0 : S.L p (U-axis p s⁻¹) = 0 := by rw [map_sub,h,S.unit hp.1,sub_self]
  have k := S.rules.S6c hp.1 (SupportC.compl he) (h0.trans (S.rules.S4 hp.1 (SupportC.compl he) h0).symm)
  rw [sub_sub_cancel] at k
  exact ⟨h,k.symm.trans h⟩

lemma axes (hp : S.Sharp p) (hs : 1 ≤ s) :
    S.L (axis p s⁻¹) (axis (U-p) s⁻¹) = s⁻¹ • U := by
  rw [(show axis (U-p) s⁻¹ = U-p + s⁻¹ • (U-(U-p)) from rfl),sub_sub_cancel,map_add,map_sub,map_smul,S.unit (axisE hp.1 hs),(S.axisP hp hs).2]
  unfold axis
  module

lemma invert (hp : S.Sharp p) (hs : 1 ≤ s) (hc : S.Central s⁻¹) (x : V) :
    S.T p s (S.R p s x) = x ∧ S.R p s (S.T p s x) = x := by
  have h := S.axes hp hs
  have k := S.axes (S.co hp) hs
  rw [sub_sub_cancel] at k
  have hn : s ≠ 0 := by linarith
  have ha := axisE hp.1 hs
  have hb := axisE (S.co hp).1 hs
  change s • S.L _ (S.L _ x) = x ∧ S.L _ (s • S.L _ x) = x
  rw [map_smul,S.comp ha hb (h.trans k.symm),S.comp hb ha (k.trans h.symm),h,k,
    S.scalar hc,smul_inv_smul₀ hn]
  exact ⟨rfl,rfl⟩

lemma Tmono (hp : S.Sharp p) (hs : 1 ≤ s) : Monotone (S.T p s) :=
  fun _ _ h => smul_le_smul_of_nonneg_left (S.mono (axisE hp.1 hs) h) (by linarith : 0 ≤ s)
lemma Rmono (hp : S.Sharp p) (hs : 1 ≤ s) : Monotone (S.R p s) :=
  S.mono (axisE (S.co hp).1 hs)
lemma Tunit (hp : S.Sharp p) (hs : 1 ≤ s) : S.T p s U = U + (s-1) • p := by
  change s • S.L (axis p s⁻¹) U = _
  rw [S.unit (axisE hp.1 hs),axis,smul_add,smul_inv_smul₀ (by linarith : s ≠ 0)]
  module
lemma PT (hp : S.Sharp p) (hs : 1 ≤ s) (x : V) :
    S.L p (S.T p s x) = s • S.L p x := by
  obtain ⟨a,b⟩ := S.axisP hp hs
  change S.L p (s • S.L (axis p s⁻¹) x) = _
  rw [map_smul,S.comp hp.1 (axisE hp.1 hs) (a.trans b.symm),a]
lemma TT (hp : S.Sharp p) (hs : 1 ≤ s) (ht : 1 ≤ t) (x : V) :
    S.T p t (S.T p s x) = S.T p (t*s) x := by
  have m {v w : ℝ} (hv : 1 ≤ v) :
      S.L (axis p v⁻¹) (axis p w⁻¹) = axis p (v*w)⁻¹ := by
    rw [(show axis p w⁻¹ = p+w⁻¹ • (U-p) from rfl),map_add,map_smul,map_sub,S.unit (axisE hp.1 hv),(S.axisP hp hv).2,
      axis,axis,mul_inv_rev]
    module
  have h : S.Comm (axis p t⁻¹) (axis p s⁻¹) := by unfold Comm; rw [m ht,m hs,mul_comm]
  simp only [T,LinearMap.smul_apply,map_smul,S.comp (axisE hp.1 ht) (axisE hp.1 hs) h,m ht,smul_smul]
  rw [mul_comm s t]


/- A bounded face needs no general sequence hypothesis. -/
open SupportC.Rules in
lemma uniformSupport (hz : E z) (ht : 1 ≤ t)
    (hu : ∀ v, E v → Below v z → v ≤ t • z) :
    ∃ f, S.Sharp f ∧ z ≤ f ∧ f ≤ t • z := by
  let := S.complete
  let b := U-z
  let g := powers (fun a x => S.L a x) b
  let f (n : ℕ) := U - g n
  let d (n : ℕ) := S.L z (g n)
  have hb : E b := SupportC.compl hz
  have hg (n) : E (g n) := S.rules.powEff hb n
  have he (n) : E (f n) := SupportC.compl (hg n)
  have f0 : f 0 = z := sub_sub_cancel _ _
  have dr (n) : g (n+1) + d n = g n := by
    have h := S.rules.dropEq hb n
    unfold b at h
    rwa [sub_sub_cancel] at h
  have step (n) : f (n+1) = f n + d n := by
    unfold f
    rw [← dr n]
    abel
  have dp (n) : 0 ≤ d n := S.pos hz (hg n).1
  have inc : Monotone f :=
    monotone_nat_of_le_succ fun n => by rw [step]; exact le_add_of_nonneg_right (dp n)
  have dec (n) : d (n+1) ≤ d n :=
    S.mono hz ((le_add_of_nonneg_right (dp n)).trans_eq (dr n))
  have rb (n) : f (n+1) = z + S.L b (f n) := by
    change U - S.L b (g n) = z + S.L b (U - g n)
    rw [map_sub,S.unit hb]
    unfold b
    abel
  have rd (n) : S.L b (d n) = d (n+1) := by
    have h := rb (n+1)
    rw [step (n+1),step n,map_add,← add_assoc,← rb n, step n] at h
    exact (add_left_cancel h).symm
  have bound (n) : f n ≤ t • z := by
    apply hu _ (he n)
    induction n with
    | zero => exact ⟨1,zero_le_one,by rw [one_smul,f0]⟩
    | succ n ih =>
      obtain ⟨r,hr,hle⟩ := ih
      refine ⟨r+1,by positivity,?_⟩
      rw [add_smul,one_smul,step]
      exact add_le_add hle (S.left hz (hg n))
  have tail (n m : ℕ) : f (m+n+1) ≤ f n + t • d n := by
    induction n with
    | zero =>
      rw [Nat.add_zero,rb,f0]
      have h := S.mono hb (bound m)
      rw [map_smul] at h
      have k : S.L b z = d 0 := (S.rules.S6c hz hz rfl).symm
      rw [k] at h
      exact add_le_add le_rfl h
    | succ n ih =>
      rw [← Nat.add_assoc,rb (m+n+1),rb n,← rd,add_assoc z]
      have h := S.mono hb ih
      rw [map_add,map_smul] at h
      exact add_le_add le_rfl h
  have small (n : ℕ) : (n:ℝ) • d n ≤ f n := by
    induction n with
    | zero => simpa using (he 0).1
    | succ n ih =>
      rw [Nat.cast_succ,add_smul,one_smul,step]
      exact add_le_add ((smul_le_smul_of_nonneg_left (dec n) (Nat.cast_nonneg n)).trans ih) (dec n)
  have ht0 : 0 < t := by linarith
  have cauchy : CauchySeq f := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨n,hn⟩ := exists_nat_gt (t/ε)
    have hn0 : (0:ℝ) < n := (div_pos ht0 hε).trans hn
    refine ⟨n,fun m hm => ?_⟩
    have h : f m - f n ≤ t • d n := by
      rw [sub_le_iff_le_add,add_comm]
      exact (inc (show m ≤ m+n+1 by omega)).trans (tail n m)
    have k := S.nmono (smul_nonneg (Nat.cast_nonneg n) (dp n)) (small n)
    rw [norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg n)] at k
    have j := S.nmono (sub_nonneg.mpr (inc hm)) h
    rw [norm_smul,Real.norm_of_nonneg ht0.le] at j
    rw [dist_eq_norm]
    apply j.trans_lt
    have hd : ‖d n‖ ≤ 1/(n:ℝ) := (le_div_iff₀ hn0).mpr (by rw [mul_comm]; exact k.trans (S.nle (he n)))
    apply (mul_le_mul_of_nonneg_left hd ht0.le).trans_lt
    rw [← mul_div_assoc,mul_one,div_lt_iff₀ hn0,mul_comm]
    exact (div_lt_iff₀ hε).mp hn
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete cauchy
  have lower (n) : f n ≤ w := S.leftLimit hw ((eventually_ge_atTop n).mono fun _ h => inc h)
  have ew : E w := ⟨(he 0).1.trans (lower 0),S.rightLimit hw (Eventually.of_forall fun i => (he i).2)⟩
  have hk : S.Sharp (U-w) := by
    refine ⟨SupportC.compl ew,S.rules.sharpInf hb (SupportC.compl ew) (fun n => ?_) (fun v _ h => ?_)⟩
    · simpa only [f,sub_sub_cancel] using sub_le_sub_left (lower n) U
    · exact le_sub_comm.mp (S.rightLimit hw (Eventually.of_forall fun n => sub_le_sub_left (h n) U))
  have h := S.co hk
  rw [sub_sub_cancel] at h
  exact ⟨w,h,f0 ▸ lower 0,S.rightLimit hw (Eventually.of_forall bound)⟩

lemma back (hp : S.Sharp p) (hq : S.Sharp q) (hs : 1 ≤ s) (hc : S.Central s⁻¹) :
    ∃ f, S.Sharp f ∧ S.R p s q ≤ f ∧ f ≤ s • S.R p s q := by
  have hs0 : 0 < s := by linarith
  apply S.uniformSupport (S.EL (axisE (S.co hp).1 hs) hq.1) hs
  rintro v hv ⟨a,ha,h⟩
  change v ≤ a • S.R p s q at h
  change v ≤ s • S.R p s q
  have k := S.Tmono hp hs h
  rw [map_smul,(S.invert hp hs hc q).1] at k
  have g := smul_le_smul_of_nonneg_left k (inv_pos.mpr hs0).le
  have e : s⁻¹ • S.T p s v = S.L (axis p s⁻¹) v := inv_smul_smul₀ hs0.ne' _
  rw [e,smul_smul] at g
  have l := (S.face hq (S.EL (axisE hp.1 hs) hv) ⟨_, by positivity, g⟩).2.2
  rw [← e] at l
  have m := S.Rmono hp hs (smul_le_smul_of_nonneg_left l hs0.le)
  rwa [smul_inv_smul₀ hs0.ne',(S.invert hp hs hc v).2,map_smul] at m

lemma forward (hp : S.Sharp p) (hq : S.Sharp q) (hs : 1 ≤ s) (hc : S.Central s⁻¹) :
    ∃ r, S.Sharp r ∧ r ≤ S.T p s q ∧ S.T p s q ≤ s • r := by
  obtain ⟨r,hr,h,k⟩ := S.back (S.co hp) hq hs hc
  unfold R at h k
  rw [sub_sub_cancel] at h k
  exact ⟨r,hr,k,smul_le_smul_of_nonneg_left h (by linarith : 0 ≤ s)⟩

lemma fixed (hp : S.Sharp p) (hx : 0 ≤ x) (h : x ≤ s • p) (hs : 0 < s) : S.L p x = x := by
  have hh := smul_le_smul_of_nonneg_left h (inv_pos.mpr hs).le
  rw [inv_smul_smul₀ hs.ne'] at hh
  have k := (S.fixes hp ⟨smul_nonneg (inv_pos.mpr hs).le hx,hh.trans hp.1.2⟩ hh).1
  simpa only [map_smul, smul_inv_smul₀ hs.ne'] using congrArg (s • ·) k

lemma Tpos (hp : S.Sharp p) (hs : 1 ≤ s) (hx : 0 ≤ x) : 0 ≤ S.T p s x := by
  simpa only [map_zero] using S.Tmono hp hs hx
lemma Rpos (hp : S.Sharp p) (hs : 1 ≤ s) (hx : 0 ≤ x) : 0 ≤ S.R p s x := by
  simpa only [map_zero] using S.Rmono hp hs hx


/-- The normalized two-outcome comparison, just for rational coefficients. -/
def Binary : Prop :=
  ∀ ⦃p f : V⦄, S.Sharp p → p ≠ 0 → p ≠ U → S.Sharp f → f ≠ 0 → f ≠ U →
    ∀ a b : ℚ, 0 < a → a < 1 → 0 < b → b < 1 →
    (a:ℝ) • p + (b:ℝ) • f ≤ U →
    (2*(a:ℝ)/(1+(a:ℝ))) • p + ((b:ℝ)/(2-(b:ℝ))) • f ≤ U

omit S in
lemma normalize {h k : ℝ} (hh : 0 < h) (hk : 0 < k) :
    (h/(1+h)) • p + (1/(1+k)) • x ≤ U ↔ x ≤ (1+k) • axis (U-p) (1+h)⁻¹ := by
  have e : U - (h/(1+h)) • p = axis (U-p) (1+h)⁻¹ := by
    rw [axis,sub_sub_cancel,show h/(1+h) = 1-(1+h)⁻¹ by field_simp; ring]
    module
  have hn : 0 < 1+k := by positivity
  rw [← le_sub_iff_add_le',e,one_div]
  constructor
  · intro h
    simpa only [smul_inv_smul₀ hn.ne'] using smul_le_smul_of_nonneg_left h hn.le
  · intro h
    simpa only [inv_smul_smul₀ hn.ne'] using smul_le_smul_of_nonneg_left h (inv_pos.mpr hn).le

lemma amplify (B : S.Binary) (hp : S.Sharp p) (hp0 : p ≠ 0) (hp1 : p ≠ U)
    (hf : S.Sharp x) (hf0 : x ≠ 0) (hf1 : x ≠ U)
    (h k : ℚ) (hh : 0 < h) (hk : 0 < k)
    (he : x ≤ (1+(k:ℝ)) • axis (U-p) (1+(h:ℝ))⁻¹) :
    (h:ℝ)*‖S.L p x‖ ≤ (k:ℝ) := by
  have h0 : (0:ℝ) < h := by exact_mod_cast hh
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have step (a b : ℚ) (ha : 0 < a) (hb : 0 < b)
      (u : x ≤ (1+(b:ℝ)) • axis (U-p) (1+(a:ℝ))⁻¹) :
      x ≤ (1+((2*b:ℚ):ℝ)) • axis (U-p) (1+((2*a:ℚ):ℝ))⁻¹ := by
    have aa : (0:ℝ) < a := by exact_mod_cast ha
    have bb : (0:ℝ) < b := by exact_mod_cast hb
    have m := B hp hp0 hp1 hf hf0 hf1 (a/(1+a)) (1/(1+b)) (by positivity)
      ((div_lt_one (by positivity)).mpr (by linarith)) (by positivity)
      ((div_lt_one (by positivity)).mpr (by linarith))
    push_cast at m ⊢
    have z := m ((normalize aa bb).mpr u)
    rw [show 2*((a:ℝ)/(1+a))/(1+(a:ℝ)/(1+a)) = 2*a/(1+2*a) by field_simp; ring,
        show 1/(1+(b:ℝ))/(2-1/(1+(b:ℝ))) = 1/(1+2*b) by
          have : 0 < 2-1/(1+(b:ℝ)) := by
            have : 1/(1+(b:ℝ)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
            linarith
          rw [div_eq_div_iff (by linarith) (by positivity)]
          field_simp
          ring] at z
    exact (normalize (by positivity : 0 < 2*(a:ℝ)) (by positivity : 0 < 2*(b:ℝ))).mp z
  have it (n : ℕ) : x ≤ (1+((2^n*k:ℚ):ℝ)) • axis (U-p) (1+((2^n*h:ℚ):ℝ))⁻¹ := by
    induction n with
    | zero => simpa using he
    | succ n ih =>
      rw [pow_succ',mul_assoc,mul_assoc]
      exact step _ _ (by positivity) (by positivity) ih
  by_contra! bad
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/((h:ℝ)*‖S.L p x‖-k)) (by norm_num : (1:ℝ) < 2)
  have g := S.mono hp.1 (it n)
  push_cast at g
  rw [map_smul,axis,sub_sub_cancel,map_add,map_sub,map_smul,S.unit hp.1,hp.2,
    sub_self,zero_add,smul_smul] at g
  have j := S.norm_le (S.pos hp.1 hf.1.1) (by positivity : 0 ≤ (1+2^n*(k:ℝ)) * (1+2^n*(h:ℝ))⁻¹)
    (g.trans (smul_le_smul_of_nonneg_left hp.1.2 (by positivity)))
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)] at j
  linarith [(div_lt_iff₀ (by linarith : 0 < (h:ℝ)*‖S.L p x‖-k)).mp hn,norm_nonneg (S.L p x)]

lemma directional (B : S.Binary) (hp : S.Sharp p) (hp0 : p ≠ 0) (hp1 : p ≠ U)
    (hq : S.Sharp q) (hq0 : q ≠ 0) (hq1 : q ≠ U) :
    ‖S.L p q‖ ≤ ‖S.L q p‖ := by
  by_contra! bad
  obtain ⟨d,hd,hd'⟩ := exists_rat_btwn bad
  have hd0 : (0:ℝ) < d := (norm_nonneg _).trans_lt hd
  obtain ⟨n,hn⟩ := exists_nat_gt ((d:ℝ)/(‖S.L p q‖-d))
  have n0 : (0:ℝ) < n := (div_pos hd0 (sub_pos.mpr hd')).trans hn
  let s := 1+(n:ℝ)⁻¹
  have hs : 1 ≤ s := le_add_of_nonneg_right (by positivity)
  have hs0 : 0 < s := by linarith
  have hc : S.Central s⁻¹ := by
    have e : s⁻¹ = (n:ℝ)/((n+1:ℕ):ℝ) := by unfold s; push_cast; field_simp
    rw [e]
    apply S.fraction _ _ (by positivity)
    push_cast
    exact (div_le_one (by positivity)).mpr (by linarith)
  obtain ⟨f,hf,lower,upper⟩ := S.back hp hq hs hc
  have l := S.Tmono hp hs lower
  have r := S.Tmono hp hs upper
  rw [(S.invert hp hs hc q).1] at l
  rw [map_smul,(S.invert hp hs hc q).1] at r
  have hf0 : f ≠ 0 := by
    intro e
    rw [e,map_zero] at l
    exact hq0 (le_antisymm l hq.1.1)
  have hf1 : f ≠ U := by
    intro e
    rw [e,S.Tunit hp hs] at r
    have m := (le_add_of_nonneg_right (smul_nonneg (sub_nonneg.mpr hs) hp.1.1)).trans r
    exact hq1 (le_antisymm hq.1.2 (S.face hq OrderUnitSpace.isEffect_unit ⟨s,hs0.le,m⟩).2.2)
  have u : S.T p s f ≤ (1+(n:ℝ)⁻¹ * d) • U := by
    have m := S.mono hq.1 (S.Tmono hp hs hf.1.2)
    rw [S.fixed hq (S.Tpos hp hs hf.1.1) r hs0,S.Tunit hp hs,map_add,map_smul,S.unit hq.1] at m
    have j : S.L q p ≤ (d:ℝ) • U := (S.le_norm _).trans
      (OrderUnitSpace.smul_le_smul_of_le_of_nonneg hd.le OrderUnitSpace.ousUnit_nonneg)
    rw [add_smul,one_smul,mul_smul]
    rw [show s-1 = (n:ℝ)⁻¹ by unfold s; ring] at m
    exact m.trans (add_le_add hq.1.2 (smul_le_smul_of_nonneg_left j (by positivity)))
  have m := S.Rmono hp hs u
  rw [(S.invert hp hs hc f).2,map_smul,R,S.unit (axisE (S.co hp).1 hs)] at m
  have hnq : (0:ℚ) < n := by exact_mod_cast n0
  have hdq : 0 < d := by exact_mod_cast hd0
  have k := S.amplify B hp hp0 hp1 hf hf0 hf1 (n:ℚ)⁻¹ ((n:ℚ)⁻¹*d)
    (by positivity) (by positivity) (by push_cast; exact m)
  push_cast at k
  have j := le_of_mul_le_mul_left k (inv_pos.mpr n0)
  have y := S.nmono (S.pos hp.1 hq.1.1) (S.mono hp.1 l)
  rw [S.PT hp hs,norm_smul,Real.norm_of_nonneg hs0.le] at y
  have lt : s * (d:ℝ) < ‖S.L p q‖ := by
    have hn' := (div_lt_iff₀ (sub_pos.mpr hd')).mp hn
    unfold s
    field_simp
    linarith
  exact (not_lt.mpr (y.trans (mul_le_mul_of_nonneg_left j hs0.le))) lt

theorem binary_implies_N (B : S.Binary) : S.N := by
  intro p q hp hq
  by_cases p0 : p = 0
  · subst p
    rw [map_zero,S.rules.S4 hq.1 hp.1 (map_zero _)]
  by_cases q0 : q = 0
  · subst q
    rw [map_zero,S.rules.S4 hp.1 hq.1 (map_zero _)]
  by_cases p1 : p = U
  · subst p
    rw [S.rules.S3 hq.1,S.unit hq.1]
  by_cases q1 : q = U
  · subst q
    rw [S.rules.S3 hp.1,S.unit hp.1]
  exact le_antisymm (S.directional B hp p0 p1 hq q0 q1) (S.directional B hq q0 q1 hp p0 p1)



/- Sequential part. The construction is a monotone iteration of common
   subeffects. No product is passed through a limit. -/
def ClosedComm : Prop := ∀ (f : ℕ → V) (x a : V), (∀ i, E (f i)) →
    (∀ i, f i ≤ f (i+1)) → IntervalSup f x → E a →
    (∀ i, S.sp a (f i) = S.sp (f i) a) → S.sp a x = S.sp x a

lemma commSup (cc : S.ClosedComm) {f : ℕ → V} (he : ∀ i, E (f i)) (hi : ∀ i, f i ≤ f (i+1))
    (hs : IntervalSup f x) (ha : E a) (h : ∀ i, S.Comm a (f i)) : S.Comm a x := by
  unfold Comm at *
  rw [S.onE ha hs.1,S.onE hs.1 ha]
  exact cc f x a he hi hs ha (fun i => by rw [← S.onE ha (he i),← S.onE (he i) ha,h i])

omit S in
lemma diff (ha : E a) (hb : E b) (h : b ≤ a) : E (a-b) :=
  ⟨sub_nonneg.mpr h,(sub_le_self _ hb.1).trans ha.2⟩

lemma commSub (hx : E x) (ha : E a) (hb : E b) (h : b ≤ a)
    (h₁ : S.Comm x a) (h₂ : S.Comm x b) : S.Comm x (a-b) := by
  have e : E (U-a+b) := ⟨add_nonneg (SupportC.compl ha).1 hb.1,
    (add_le_add_right h (U-a)).trans_eq (sub_add_cancel _ _)⟩
  have k := S.rules.S6c hx e (S.addComm hx (SupportC.compl ha) hb e (S.rules.S6c hx ha h₁) h₂)
  rwa [show U-(U-a+b) = a-b by abel] at k

def matchPart (a b : V) : ℕ → V
  | 0 => 0
  | n+1 => let w := matchPart a b n
           w + S.L (a-w) (b-w)

lemma signSplit (sc : SupportC.SeqComplete U) (cc : S.ClosedComm)
    (ha : E a) (hb : E b) (hab : S.Comm a b) :
    ∃ x y, E x ∧ E y ∧ x ≤ a ∧ a-b = x-y ∧ S.L x y = 0 ∧
      ∀ z, E z → S.Comm z a → S.Comm z b → S.Comm z x := by
  let f := S.matchPart a b
  have step (n) : f (n+1) = f n + S.L (a-f n) (b-f n) := rfl
  have inv (n) : E (f n) ∧ f n ≤ a ∧ f n ≤ b ∧
      ∀ z, E z → S.Comm z a → S.Comm z b → S.Comm z (f n) := by
    induction n with
    | zero =>
      refine ⟨OrderUnitSpace.isEffect_zero,ha.1,hb.1,fun z hz _ _ => ?_⟩
      exact (map_zero (S.L z)).trans (S.rules.S4 hz OrderUnitSpace.isEffect_zero (map_zero _)).symm
    | succ n ih =>
      obtain ⟨he,hfa,hfb,hc⟩ := ih
      have hx := diff ha he hfa
      have hy := diff hb he hfb
      have k : S.Comm (a-f n) (b-f n) := by
        have l := S.commSub hb ha he hfa (Eq.symm hab) (hc b hb (Eq.symm hab) rfl)
        have m := S.commSub he ha he hfa (Eq.symm (hc a ha rfl hab)) rfl
        exact S.commSub hx hb he hfb (Eq.symm l) (Eq.symm m)
      have hl := S.EL hx hy
      have pa : f (n+1) ≤ a := by rw [step]; exact le_sub_iff_add_le'.mp (S.left hx hy)
      have pb : f (n+1) ≤ b := by rw [step,show S.L (a-f n) (b-f n) = _ from k]; exact le_sub_iff_add_le'.mp (S.left hy hx)
      have e : E (f (n+1)) := ⟨add_nonneg he.1 hl.1,pa.trans ha.2⟩
      exact ⟨e,pa,pb,fun z hz za zb => S.addComm hz he hl e (hc z hz za zb)
        (S.rules.commuteMul hz hx hy (S.commSub hz ha he hfa za (hc z hz za zb))
          (S.commSub hz hb he hfb zb (hc z hz za zb)) k)⟩
  have he (i) := (inv i).1
  have hi (i) : f i ≤ f (i+1) := by
    rw [step]
    exact le_add_of_nonneg_right (S.pos (diff ha (he i) (inv i).2.1) (sub_nonneg.mpr (inv i).2.2.1))
  obtain ⟨w,hw⟩ : ∃ w, IntervalSup f w := sc f he hi
  have wa := hw.2.2 _ ha (fun i => (inv i).2.1)
  have wb := hw.2.2 _ hb (fun i => (inv i).2.2.1)
  have hx := diff ha hw.1 wa
  have hy := diff hb hw.1 wb
  have cx (z) (hz : E z) (za : S.Comm z a) (zb : S.Comm z b) :=
    S.commSub hz ha hw.1 wa za (S.commSup cc he hi hw hz (fun i => (inv i).2.2.2 z hz za zb))
  refine ⟨a-w,b-w,hx,hy,sub_le_self _ hw.1.1,by abel,?_,cx⟩
  let d := S.L (a-w) (b-w)
  have hd := S.pos hx hy.1
  have hl (i) : d ≤ S.L (a-f i) (b-f i) := by
    have ba := cx b hb (Eq.symm hab) rfl
    have fw (n) := cx (f n) (he n) (Eq.symm ((inv n).2.2.2 a ha rfl hab))
      (Eq.symm ((inv n).2.2.2 b hb (Eq.symm hab) rfl))
    have h := S.commSub hx hb (he i) (inv i).2.2.1 (Eq.symm ba) (Eq.symm (fw i))
    exact (S.mono hx (sub_le_sub_left (hw.2.1 i) b)).trans
      ((show S.L (a-w) (b-f i) = _ from h).trans_le
        ((S.mono (diff hb (he i) (inv i).2.2.1) (sub_le_sub_left (hw.2.1 i) a)).trans_eq
          (show S.L (b-f i) (a-f i) = _ from S.commSub (diff hb (he i) (inv i).2.2.1) ha
            (he i) (inv i).2.1
            (Eq.symm (S.commSub ha hb (he i) (inv i).2.2.1 hab ((inv i).2.2.2 a ha rfl hab)))
            (Eq.symm (S.commSub (he i) hb (he i) (inv i).2.2.1
              (Eq.symm ((inv i).2.2.2 b hb (Eq.symm hab) rfl)) rfl)))))
  have upper (i) : f i ≤ w-d := by
    rw [le_sub_iff_add_le]
    exact (add_le_add le_rfl (hl i)).trans ((step i).symm.trans_le (hw.2.1 _))
  have hw' := hw.2.2 (w-d) ⟨(he 0).1.trans (upper 0),(sub_le_self _ hd).trans hw.1.2⟩ upper
  exact le_antisymm (sub_nonneg.mp (by simpa using sub_nonneg.mpr hw' : 0 ≤ 0 - d)) hd

open SupportC.Rules in
lemma supportSplit (sc : SupportC.SeqComplete U) (cc : S.ClosedComm)
    (hx : E x) (hy : E y) (h : S.L x y = 0) :
    ∃ d, S.Sharp d ∧ x ≤ d ∧ S.L d y = 0 ∧ (∀ r, S.Sharp r → x ≤ r → d ≤ r) ∧
      ∀ z, E z → S.Comm z x → S.Comm z d := by
  let b := U-x
  let g := powers (fun a v => S.L a v) b
  have hb : E b := SupportC.compl hx
  have hg (i) : E (g i) := S.rules.powEff hb i
  have hd (i) : g (i+1) ≤ g i :=
    (le_add_of_nonneg_right (S.EL (SupportC.compl hb) (hg i)).1).trans_eq (S.rules.dropEq hb i)
  obtain ⟨p,hp,lo,gl⟩ := SupportC.infs sc g hg hd
  have sp : S.Sharp p := ⟨hp,S.rules.sharpInf hb hp lo gl⟩
  have kill (a : V) (ha : E a) (k : S.L x a = 0) : a ≤ p := by
    have r := S.rules.S4 hx ha k
    have c := S.rules.S6c ha hx (r.trans k.symm)
    have e : S.L a b = a := by rw [show b = U-x from rfl,map_sub,r,S.unit ha,sub_zero]
    apply gl a ha
    intro i
    have j : S.L (g i) a = a := (S.rules.commutePow ha hb c i).symm.trans (S.rules.fixedPow ha hb c e i)
    exact j.symm.trans_le (S.left (hg i) ha)
  have l : p ≤ U-x := lo 0
  refine ⟨U-p,S.co sp,le_sub_comm.mp l,?_,?_,?_⟩
  · have k := (S.fixes sp hy (kill y hy h)).2
    exact S.rules.S4 hy (S.co sp).1 (by rw [map_sub,S.unit hy,k,sub_self])
  · intro r hr xr
    have k : S.L x (U-r) = 0 := by rw [map_sub,S.unit hx,(S.fixes hr hx xr).2,sub_self]
    simpa only [sub_sub_cancel] using sub_le_sub_left (kill _ (S.co hr).1 k) U
  · intro z hz k
    have hs : IntervalSup (fun i => U-g i) (U-p) :=
      ⟨(S.co sp).1, fun i => sub_le_sub_left (lo i) U, fun v hv h => by
        have m := gl (U-v) (SupportC.compl hv) (fun i => sub_le_comm.mp (h i))
        simpa only [sub_sub_cancel] using sub_le_sub_left m U⟩
    exact S.commSup cc (fun i => SupportC.compl (hg i)) (fun i => sub_le_sub_left (hd i) U) hs hz
      (fun i => S.rules.S6c hz (hg i) (S.rules.commutePow hz hb (S.rules.S6c hz hx k) i))

lemma topBand (sc : SupportC.SeqComplete U) (cc : S.ClosedComm) (hp : S.Sharp p) (hq : S.Sharp q)
    (ht : 0 < t) (hlt : t < ‖S.L q p‖) :
    ∃ d, S.Sharp d ∧ d ≤ q ∧ t ≤ ‖S.L d p‖ ∧ ‖S.L d (U-p)‖ ≤ 1-t := by
  have he := S.EL hq.1 hp.1
  have ht' := hlt.le.trans (S.nle he)
  have hb : E (t • U) := OrderUnitSpace.isEffect_smul_unit ht.le ht'
  obtain ⟨x,y,hx,hy,xa,e,h,_⟩ := S.signSplit sc cc he hb (S.realCentral cc ht ht' he)
  obtain ⟨d,hd,xd,k,m,_⟩ := S.supportSplit sc cc hx hy h
  have dq := m q hq (xa.trans (S.left hq.1 hp.1))
  have dn : d ≠ 0 := by
    intro f
    have x0 := le_antisymm (xd.trans_eq f) hx.1
    rw [x0,zero_sub] at e
    exact hlt.not_ge (S.norm_le he.1 ht.le (sub_nonpos.mp (e.trans_le (neg_nonpos.mpr hy.1))))
  have j := congrArg (S.L d) e
  rw [map_sub,map_sub,S.nest hq hd dq,map_smul,S.unit hd.1,k,sub_zero] at j
  have l := sub_nonneg.mp (j.symm ▸ S.pos hd.1 hx.1 : 0 ≤ S.L d p - t • d)
  have n := S.nmono (smul_nonneg ht.le hd.1.1) l
  rw [norm_smul,Real.norm_of_nonneg ht.le,S.nsharp hd dn,mul_one] at n
  refine ⟨d,hd,dq,n,S.norm_le (S.pos hd.1 (S.co hp).1.1) (sub_nonneg.mpr ht') ?_⟩
  rw [map_sub,S.unit hd.1]
  apply (sub_le_sub_left l d).trans
  exact (show d - t • d = (1-t) • d by module).trans_le
    (smul_le_smul_of_nonneg_left hd.1.2 (sub_nonneg.mpr ht'))


/- Transport from s to t*s. Both comparisons are with the same chosen
   sharps, so no regularity in the choice of supports is needed. -/
lemma pushBand (cc : S.ClosedComm) (N₀ : S.N) (hp : S.Sharp p)
    (hr : S.Sharp x) (hd : S.Sharp d) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (h : d ≤ S.T p t (S.T p s q)) (m : S.T p s q ≤ s • x)
    {b : ℝ} (_hb : 0 < b) (h₁ : b ≤ ‖S.L d p‖) (h₂ : ‖S.L d (U-p)‖ ≤ 1-b) :
    b ≤ (1+t*(t-1)*(1-b))*‖S.L x p‖ := by
  have t0 : 0 < t := by linarith
  have hc := S.realCentral cc (inv_pos.mpr t0) (inv_le_one_of_one_le₀ ht)
  obtain ⟨k,hk,zk,kz⟩ := S.back hp hd ht hc
  have lo := S.Rmono hp ht h
  rw [(S.invert hp ht hc _).2] at lo
  have kx := (S.face hr hk.1 (Below.trans ⟨t,t0.le,kz⟩ ⟨s,by linarith,lo.trans m⟩)).2.2
  have he := S.co hp
  have rp (a : V) : S.L (U-p) (S.R p t a) = S.L (U-p) a := by
    obtain ⟨i,j⟩ := S.axisP he ht
    unfold R
    rw [S.comp he.1 (axisE he.1 ht) (i.trans j.symm),i]
  have ky := S.mono he.1 kz
  rw [map_smul,rp] at ky
  have kn := S.nmono (S.pos he.1 hk.1.1) ky
  rw [norm_smul,Real.norm_of_nonneg t0.le,← N₀ hk he,← N₀ hd he] at kn
  have ku : S.L k (U-p) ≤ (t*(1-b)) • k := by
    have a := S.mono hk.1 (S.le_norm (S.L k (U-p)))
    rw [S.nest hk hk le_rfl,map_smul,S.unit hk.1] at a
    exact a.trans (OrderUnitSpace.smul_le_smul_of_le_of_nonneg
      (kn.trans (mul_le_mul_of_nonneg_left h₂ t0.le)) hk.1.1)
  have zz := S.Rpos hp ht hd.1.1
  have j := S.mono hk.1 (S.Rmono hp ht hd.1.2)
  have zf : S.L k (S.R p t d) = S.R p t d :=
    (S.fixes hk ⟨zz,zk.trans hk.1.2⟩ zk).1
  have eu : S.R p t U = t⁻¹ • U + (1-t⁻¹) • (U-p) := by
    rw [R,S.unit (axisE he.1 ht),axis,sub_sub_cancel]
    module
  rw [zf,eu,map_add,map_smul,map_smul,S.unit hk.1] at j
  have hi := sub_nonneg.mpr (inv_le_one_of_one_le₀ ht)
  have b1 : 0 ≤ 1-b := (norm_nonneg _).trans h₂
  have upper : t • S.R p t d ≤ (1+t*(t-1)*(1-b)) • x := by
    have l := j.trans (add_le_add le_rfl (smul_le_smul_of_nonneg_left ku hi))
    have l' := smul_le_smul_of_nonneg_left l t0.le
    rw [smul_add,smul_inv_smul₀ t0.ne',smul_smul,smul_smul,
      show t*(1-t⁻¹)*(t*(1-b)) = t*(t-1)*(1-b) by field_simp] at l'
    apply l'.trans
    rw [add_smul,one_smul]
    exact add_le_add kx (smul_le_smul_of_nonneg_left kx
      (mul_nonneg (mul_nonneg t0.le (sub_nonneg.mpr ht)) b1))
  have g := S.mono hp.1 upper
  have w := S.PT hp ht (S.R p t d)
  rw [(S.invert hp ht hc d).1] at w
  rw [map_smul,map_smul,← w] at g
  have n := S.nmono (S.pos hp.1 hd.1.1) g
  rw [norm_smul,Real.norm_of_nonneg (add_nonneg zero_le_one
    (mul_nonneg (mul_nonneg t0.le (sub_nonneg.mpr ht)) b1)),N₀ hp hd,N₀ hp hr] at n
  exact h₁.trans n

lemma estimates (sc : SupportC.SeqComplete U) (cc : S.ClosedComm) (N₀ : S.N)
    (hp : S.Sharp p) (hq : S.Sharp q) (hx : S.Sharp x) (hy : S.Sharp y)
    (hs : 1 ≤ s) (ht : 1 ≤ t) (xl : x ≤ S.T p s q) (xu : S.T p s q ≤ s • x)
    (yl : y ≤ S.T p (t*s) q) (yu : S.T p (t*s) q ≤ (t*s) • y) :
    ‖S.L y p‖ ≤ (1+t*(t-1)*(1-‖S.L y p‖))*‖S.L x p‖ ∧
    ‖S.T p (t*s) q‖ ≤ ‖S.T p s q‖*(1+(t-1)*‖S.L y p‖) := by
  rw [← S.TT hp hs ht] at yl yu ⊢
  have t0 : 0 < t := by linarith
  have s0 : 0 < s := by linarith
  constructor
  · let a := ‖S.L x p‖
    let b := ‖S.L y p‖
    let w := t*(t-1)
    have an : 0 ≤ a := norm_nonneg _
    have wn : 0 ≤ w := mul_nonneg t0.le (sub_nonneg.mpr ht)
    have dn : 0 < 1+w*a := by positivity
    suffices b ≤ (1+w)*a/(1+w*a) by
      change b ≤ (1+w*(1-b))*a
      linarith only [(le_div_iff₀ dn).mp this]
    by_contra! bad
    obtain ⟨r,l,u⟩ := exists_between bad
    have r0 : 0 < r := lt_of_le_of_lt (by positivity) l
    obtain ⟨d,hd,h,h₁,h₂⟩ := S.topBand sc cc hp hy r0 u
    have j : r ≤ (1+w*(1-r))*a := S.pushBand cc N₀ hp hx hd hs ht (h.trans yl) xu r0 h₁ h₂
    linarith only [(div_lt_iff₀ dn).mp l,j]
  · have k := S.mono hy.1 (S.Tmono hp ht hx.1.2)
    rw [S.fixed hy (S.Tpos hp ht hx.1.1) ((S.Tmono hp ht xl).trans yu) (mul_pos t0 s0),
      S.Tunit hp ht,map_add,map_smul,S.unit hy.1] at k
    have z := S.nmono (S.Tpos hp ht hx.1.1) k
    have j := norm_add_le y ((t-1) • S.L y p)
    rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht)] at j
    have l := S.mono hx.1 (S.le_norm (S.T p s q))
    rw [S.fixed hx (S.Tpos hp hs hq.1.1) xu s0,map_smul,S.unit hx.1] at l
    have g := S.nmono (S.Tpos hp ht (S.Tpos hp hs hq.1.1)) (S.Tmono hp ht l)
    rw [map_smul,norm_smul,Real.norm_of_nonneg (norm_nonneg _)] at g
    exact g.trans (mul_le_mul_of_nonneg_left
      (z.trans (j.trans (add_le_add_left (S.nle hy.1) _))) (norm_nonneg _))

end Base

/- Quadratic errors disappear under bisection, even for a discontinuous F. -/
lemma bisect (F : ℝ → ℝ) (step : ∀ s v : ℝ, 1 ≤ s → s ≤ v →
    F v ≤ F s + (v-s)^2) (s : ℝ) (hs : 1 ≤ s) : F s ≤ F 1 := by
  have bound (n : ℕ) : ∀ a b : ℝ, 1 ≤ a → a ≤ b →
      F b ≤ F a + (1/2:ℝ)^n * (b-a)^2 := by
    induction n with
    | zero => simpa using step
    | succ n ih =>
      intro a b ha hb
      have h : a ≤ (a+b)/2 := by linarith
      have k : (a+b)/2 ≤ b := by linarith
      rw [pow_succ]
      linarith only [ih a _ ha h, ih _ b (ha.trans h) k]
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const ((s-1)^2)
  simpa using ge_of_tendsto (lim.const_add (F 1)) (Eventually.of_forall (fun n => bound n 1 s le_rfl hs))

def potential (s c : ℝ) := s-(s-1)*c

lemma controlC (C : ℝ → ℝ) (rangeC : ∀ s, 1 ≤ s → C s ∈ Set.Icc (0:ℝ) 1)
    (step : ∀ s t, 1 ≤ s → 1 ≤ t → C (t*s) ≤ (1+t*(t-1)*(1-C (t*s)))*C s)
    (s : ℝ) (hs : 1 ≤ s) : C s * (1+(s-1)*C 1) ≤ s*C 1 := by
  have lo (a) (ha : 1 ≤ a) : 1 ≤ potential a (C a) := by
    unfold potential
    nlinarith [(rangeC a ha).2]
  suffices C s / potential s (C s) ≤ C 1 / potential 1 (C 1) by
    rw [show potential 1 (C 1) = 1 by simp [potential],div_one,div_le_iff₀ (by linarith [lo s hs])] at this
    unfold potential at this
    linarith
  apply bisect (fun a => C a / potential a (C a)) _ s hs
  intro a b ha hb
  have a0 : 0 < a := by linarith
  have b1 := ha.trans hb
  have k := step a (b/a) ha ((one_le_div a0).mpr hb)
  rw [div_mul_cancel₀ _ a0.ne'] at k
  have m : a*C b - b*C a + (b-a)*C a*C b ≤ (b-a)^2 := by
    have h : a*(a*C b - b*C a + (b-a)*C a*C b) ≤ (b-a)^2*(1-C b)*C a := by
      field_simp at k
      linarith only [k]
    have g : (1-C b)*C a ≤ 1 := mul_le_one₀
      (sub_le_self _ (rangeC b b1).1) (rangeC a ha).1 (rangeC a ha).2
    have u := mul_le_mul_of_nonneg_left g (sq_nonneg (b-a))
    have v := mul_le_mul_of_nonneg_right ha (sq_nonneg (b-a))
    apply le_of_mul_le_mul_left _ a0
    linarith only [h,u,v]
  change C b / potential b (C b) ≤ C a / potential a (C a) + _
  rw [← sub_le_iff_le_add',div_sub_div _ _ (by linarith [lo b b1] : potential b (C b) ≠ 0)
    (by linarith [lo a ha] : potential a (C a) ≠ 0),div_le_iff₀
      (mul_pos (by linarith [lo b b1]) (by linarith [lo a ha]))]
  apply le_trans _ (le_mul_of_one_le_right (sq_nonneg _) (one_le_mul_of_one_le_of_one_le (lo b b1) (lo a ha)))
  unfold potential
  linarith only [m]


lemma controlM (M C : ℝ → ℝ) (m1 : M 1 = 1) (rangeM : ∀ s, 1 ≤ s → M s ∈ Set.Icc (0:ℝ) s)
    (hc : C 1 ∈ Set.Icc (0:ℝ) 1)
    (control : ∀ s, 1 ≤ s → C s * (1+(s-1)*C 1) ≤ s*C 1)
    (step : ∀ s t, 1 ≤ s → 1 ≤ t → M (t*s) ≤ M s*(1+(t-1)*C (t*s)))
    (s : ℝ) (hs : 1 ≤ s) : M s ≤ 1+(s-1)*C 1 := by
  let D (v : ℝ) := 1+(v-1)*C 1
  have lo (v) (hv : 1 ≤ v) : 1 ≤ D v := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hv) hc.1)
  suffices M s / D s ≤ M 1 / D 1 by
    rw [m1,show D 1 = 1 by simp [D],div_one,div_le_iff₀ (by linarith [lo s hs]),one_mul] at this
    exact this
  apply bisect (fun a => M a / D a) _ s hs
  intro a b ha hab
  have hb := ha.trans hab
  have a0 : 0 < a := by linarith
  have da : 0 < D a := by linarith [lo a ha]
  have db : 0 < D b := by linarith [lo b hb]
  have h := (one_le_div a0).mpr hab
  have k := step a (b/a) ha h
  rw [div_mul_cancel₀ _ a0.ne'] at k
  have u : M b ≤ M a*(1+(b/a-1)*(b*C 1/D b)) := k.trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((le_div_iff₀ db).mpr (control b hb)) (sub_nonneg.mpr h))) (rangeM a ha).1)
  have r : a * D b * (M b * D a - M a * D b) ≤ (b-a)^2*(M a*(C 1*(1-C 1))) := by
    have k' : a*D b*M b ≤ M a*(a*D b+(b-a)*(b*C 1)) := by
      field_simp at u
      linarith only [u]
    have w := mul_le_mul_of_nonneg_right k' da.le
    unfold D at w ⊢
    linarith only [w]
  have hca : C 1*(1-C 1) ≤ 1 :=
    mul_le_one₀ hc.2 (sub_nonneg.mpr hc.2) (sub_le_self _ hc.1)
  have w := (mul_le_of_le_one_right (rangeM a ha).1 hca).trans
    ((rangeM a ha).2.trans (le_mul_of_one_le_right a0.le (lo b hb)))
  have mm : M b * D a - M a * D b ≤ (b-a)^2 := by
    apply le_of_mul_le_mul_left _ (mul_pos a0 db)
    linarith only [r,mul_le_mul_of_nonneg_left w (sq_nonneg (b-a))]
  change M b / D b ≤ M a / D a + _
  rw [← sub_le_iff_le_add',div_sub_div _ _ db.ne' da.ne',div_le_iff₀ (mul_pos db da)]
  rw [mul_comm (D b) (M a)]
  exact mm.trans (le_mul_of_one_le_right (sq_nonneg _) (one_le_mul_of_one_le_of_one_le (lo b hb) (lo a ha)))

namespace Base
variable {S : Base V} {p q : V}

lemma formula (sc : SupportC.SeqComplete U) (cc : S.ClosedComm) (N₀ : S.N)
    (hp : S.Sharp p) (hq : S.Sharp q) (hn : q ≠ 0) (s : ℝ) (hs : 1 ≤ s) :
    ‖S.T p s q‖ = 1+(s-1)*‖S.L q p‖ := by
  have fam (a : ℝ) (ha : 1 ≤ a) : ∃ r, S.Sharp r ∧ r ≤ S.T p a q ∧ S.T p a q ≤ a • r :=
    S.forward hp hq ha (S.realCentral cc (by positivity) (inv_le_one_of_one_le₀ ha))
  choose! r hr hl hu using fam
  let C (a : ℝ) := ‖S.L (r a) p‖
  let M (a : ℝ) := ‖S.T p a q‖
  have t1 : S.T p 1 q = q := by
    simp only [T,axis,inv_one,one_smul,add_sub_cancel]
    exact S.rules.S3 hq.1
  have r1 : r 1 = q := le_antisymm ((hl _ le_rfl).trans_eq t1)
    (by simpa only [t1,one_smul] using hu 1 le_rfl)
  have c1 : C 1 = ‖S.L q p‖ := by simp [C,r1]
  have rangeC (a) (ha : 1 ≤ a) : C a ∈ Set.Icc (0:ℝ) 1 :=
    ⟨norm_nonneg _,S.nle (S.EL (hr a ha).1 hp.1)⟩
  have rangeM (a) (ha : 1 ≤ a) : M a ∈ Set.Icc (0:ℝ) a := by
    have j := S.nmono (S.Tpos hp ha hq.1.1) (hu a ha)
    rw [norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ a)] at j
    exact ⟨norm_nonneg _,j.trans (mul_le_of_le_one_right (by linarith) (S.nle (hr a ha).1))⟩
  have step (a t : ℝ) (ha : 1 ≤ a) (ht : 1 ≤ t) :=
    let k := one_le_mul_of_one_le_of_one_le ht ha
    S.estimates sc cc N₀ hp hq (hr a ha) (hr _ k) ha ht (hl _ ha) (hu _ ha) (hl _ k) (hu _ k)
  have ctl := controlC C rangeC (fun a t ha ht => (step a t ha ht).1)
  rw [← c1]
  apply le_antisymm (controlM M C (by simp [M,t1,S.nsharp hq hn]) rangeM
    (rangeC 1 le_rfl) ctl (fun a t ha ht => (step a t ha ht).2) s hs)
  have s0 : 0 < s := by linarith
  have j := S.contract (axisE (S.co hp).1 hs) (S.Tpos hp hs hq.1.1)
  have h : S.R p s (S.T p s q) = q :=
    (S.invert hp hs (S.realCentral cc (inv_pos.mpr s0) (inv_le_one_of_one_le₀ hs)) q).2
  unfold R at h
  rw [h,S.nsharp hq hn] at j
  rcases (rangeC 1 le_rfl).1.eq_or_lt with e|e
  · rw [← e,mul_zero,add_zero]; exact j
  have l := S.mono (hr s hs).1 (S.le_norm (S.T p s q))
  rw [S.fixed (hr s hs) (S.Tpos hp hs hq.1.1) (hu s hs) s0,map_smul,S.unit (hr s hs).1] at l
  have g := S.nmono (S.pos hp.1 (S.Tpos hp hs hq.1.1)) (S.mono hp.1 l)
  rw [S.PT hp hs,map_smul,norm_smul,norm_smul,Real.norm_of_nonneg s0.le,
    Real.norm_of_nonneg (norm_nonneg _),N₀ hp hq,N₀ hp (hr s hs),← c1] at g
  change s*C 1 ≤ M s * C s at g
  change 1+(s-1)*C 1 ≤ M s
  apply le_of_mul_le_mul_right _ (mul_pos s0 e)
  have a := mul_le_mul_of_nonneg_left g
    (add_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr hs) e.le))
  linarith only [a,mul_le_mul_of_nonneg_left (ctl s hs) (rangeM s hs).1]
end Base

/-- The dilation formula in the original, guarded product. -/
theorem dilation_norm (S : Setting V) (N₀ : S.N) {p q : V} (hp : S.Sharp p)
    (hq : S.Sharp q) (hn : q ≠ 0) (s : ℝ) (hs : 1 ≤ s) :
    ‖s • S.sp (p + s⁻¹ • (U-p)) q‖ = 1+(s-1)*‖S.sp q p‖ := by
  change ‖s • S.sp (Base.axis p s⁻¹) q‖ = _
  rw [← S.onE (Base.axisE hp.1 hs) hq.1,← S.onE hq.1 hp.1]
  exact Base.formula S.SC S.CC N₀ hp hq hn s hs




structure CompressionBase (P : V → Prop) (J : V → V →ₗ[ℝ] V) : Prop where
  one : P U
  complement : ∀ {p}, P p → P (U-p)
  sum : ∀ {p q}, P p → P q → p+q ≤ U → P (p+q)
  normal : ∀ {d e f}, E d → E e → E f → d+e+f ≤ U → P (d+e) → P (d+f) → P d
  effect : ∀ {p}, P p → E p
  positive : ∀ {p x}, P p → 0 ≤ x → 0 ≤ J p x
  focus : ∀ {p}, P p → J p U = p
  fixes : ∀ {p x}, P p → E x → x ≤ p → J p x = x
  kernel : ∀ {p x}, P p → E x → J p x = 0 → x ≤ U-p
  compose : ∀ {p q r}, P p → P q → P r → p+q+r ≤ U →
    ∀ x, J (p+r) (J (q+r) x) = J r x

def Splits (J : V → V →ₗ[ℝ] V) (p a : V) := a = J p a + J (U-p) a

def Comparability (P : V → Prop) (J : V → V →ₗ[ℝ] V) : Prop :=
  ∀ a : V, ∃ p, P p ∧ Splits J p a ∧ (∀ q, P q → Splits J q a → Splits J p q) ∧
    J (U-p) a ≤ 0 ∧ 0 ≤ J p a

def Identity (P : V → Prop) (J : V → V →ₗ[ℝ] V) : Prop :=
  ∀ p q, P p → P q → J p q + J (U-p) (U-q) = J q p + J (U-q) (U-p)

/-- A Jordan Banach algebra on this very real space. The cone is the squares. -/
def JB (V : Type uOct) [OrderUnitSpace V] : Prop :=
  CompleteSpace V ∧ ∃ m : V →ₗ[ℝ] V →ₗ[ℝ] V,
    (∀ a b, m a b = m b a) ∧ (∀ a, m (orderUnit V) a = a) ∧
    (∀ a b, m a (m (m a a) b) = m (m a a) (m a b)) ∧
    (∀ a b, ‖m a b‖ ≤ ‖a‖ * ‖b‖) ∧ (∀ a, ‖m a a‖ = ‖a‖^2) ∧
    (∀ a b, ‖m a a‖ ≤ ‖m a a + m b b‖) ∧ (∀ x, 0 ≤ x ↔ ∃ y, m y y = x)

def MonotoneSigma (V : Type uOct) [OrderUnitSpace V] : Prop :=
  ∀ f : ℕ → V, Monotone f → BddAbove (Set.range f) → ∃ x, IsLUB (Set.range f) x

namespace Base
variable (S : Base V) {p q r d e f a b x : V}

lemma orth (hp : S.Sharp p) (hx : E x) (h : x ≤ U-p) : S.L p x = 0 := by
  have l := S.mono hp.1 h
  rw [map_sub,S.unit hp.1,hp.2,sub_self] at l
  exact le_antisymm l (S.pos hp.1 hx.1)

lemma sharpSum (hp : S.Sharp p) (hq : S.Sharp q) (h : p+q ≤ U) : S.Sharp (p+q) := by
  have k := (sharp_complement_in S.order_norm _ (S.alt (S.co hp)) (S.alt hq)
    (le_sub_iff_add_le'.mpr h)).1
  have m : S.Sharp (U-p-q) := ⟨k.1,(S.onE k.1 k.1).trans k.2⟩
  simpa only [show U-(U-p-q) = p+q by abel] using S.co m

lemma overlap (hd : E d) (he : E e) (hf : E f) (h : d+e+f ≤ U)
    (hp : S.Sharp (d+e)) (hq : S.Sharp (d+f)) :
    S.L (d+e) (S.L (d+f) x) = S.L d x := by
  have l : S.L (d+e) (d+f) = d := by
    rw [map_add,(S.fixes hp hd (le_add_of_nonneg_right he.1)).1,
      S.orth hp hf (le_sub_iff_add_le'.mpr h),add_zero]
  have k : S.L (d+f) (d+e) = d := by
    rw [map_add,(S.fixes hq hd (le_add_of_nonneg_right hf.1)).1,
      S.orth hq he (le_sub_iff_add_le'.mpr (by rwa [add_right_comm])),add_zero]
  rw [S.comp hp.1 hq.1 (l.trans k.symm),l]

theorem compression_base : CompressionBase S.Sharp S.L where
  one := ⟨OrderUnitSpace.isEffect_unit,S.unit OrderUnitSpace.isEffect_unit⟩
  complement := fun h => S.co h
  sum := fun hp hq h => S.sharpSum hp hq h
  normal := by
    intro d e f hd he hf h hp hq
    refine ⟨hd,?_⟩
    rw [← S.overlap hd he hf h hp hq,(S.fixes hq hd (le_add_of_nonneg_right hf.1)).1,
      (S.fixes hp hd (le_add_of_nonneg_right he.1)).1]
  effect := fun h => h.1
  positive := fun hp h => S.pos hp.1 h
  focus := fun hp => S.unit hp.1
  fixes := fun hp he h => (S.fixes hp he h).1
  kernel := by
    intro p x hp hx h
    have k := S.rules.S4 hp.1 hx h
    have c := S.rules.S6c hx hp.1 (k.trans h.symm)
    rw [← show S.L x (U-p) = x by rw [map_sub,S.unit hx,k,sub_zero],c]
    exact S.left (S.co hp).1 hx
  compose := by
    intro p q r hp hq hr h x
    have k : r+p+q ≤ U := by simpa only [add_assoc,add_left_comm,add_comm] using h
    have a := S.sharpSum hr hp ((le_add_of_nonneg_right hq.1.1).trans k)
    have b := S.sharpSum hr hq ((le_add_of_nonneg_right hp.1.1).trans
      (show r+q+p ≤ U by rwa [add_right_comm]))
    rw [add_comm p r,add_comm q r]
    exact S.overlap hr.1 hp.1 hq.1 k a b

lemma split_iff (hp : S.Sharp p) (ha : E a) : Splits S.L p a ↔ S.Comm a p := by
  constructor
  · intro h
    have x := S.EL hp.1 ha
    have y := S.EL (S.co hp).1 ha
    have k := S.fixes hp x (S.left hp.1 ha)
    have z := S.orth hp y (S.left (S.co hp).1 ha)
    have e : E (S.L p a + S.L (U-p) a) := Eq.mp (congrArg E h) ha
    have m := S.addComm hp.1 x y e (k.1.trans k.2.symm)
      (z.trans (S.rules.S4 hp.1 y z).symm)
    unfold Splits at h
    rw [← h] at m
    exact Eq.symm m
  · intro h
    have k := S.rules.split ha hp.1
    rw [S.rules.S6c ha hp.1 h,show S.L a p = S.L p a from h] at k
    exact k.symm

theorem comparable (sc : SupportC.SeqComplete U) (cc : S.ClosedComm) : Comparability S.Sharp S.L := by
  intro v
  let r := ‖v‖+1
  have r0 : 0 < r := by unfold r; positivity
  let t := (2*r)⁻¹
  have t0 : 0 < t := by unfold t; positivity
  let a := t • (v+r • U)
  let b := (t*r) • U
  have k : t*r = 1/2 := by unfold t; field_simp
  have br : t*r ≤ 1 := by rw [k]; norm_num
  have bound := (S.order_norm v r r0.le).mp (show ‖v‖ ≤ r by unfold r; linarith)
  have ha : E a := by
    refine ⟨smul_nonneg t0.le (neg_le_iff_add_nonneg.mp bound.1),?_⟩
    have m := smul_le_smul_of_nonneg_left (add_le_add_left bound.2 (r • U)) t0.le
    rw [← add_smul,← two_mul,inv_smul_smul₀ (by positivity : 2*r ≠ 0)] at m
    exact m
  have hb : E b := OrderUnitSpace.isEffect_smul_unit (mul_pos t0 r0).le br
  have central := S.realCentral cc (mul_pos t0 r0) br
  obtain ⟨x,y,hx,hy,_,eq,hxy,all⟩ := S.signSplit sc cc ha hb (central ha)
  obtain ⟨d,hd,xd,ky,_,all'⟩ := S.supportSplit sc cc hx hy hxy
  have id : v = t⁻¹ • (x-y) := by
    rw [← eq]
    unfold a b
    rw [mul_smul,← smul_sub,add_sub_cancel_right,inv_smul_smul₀ t0.ne']
  have dx := (S.fixes hd hx xd).1
  have dy := (S.fixes (S.co hd) hy (S.compression_base.kernel hd hy ky)).1
  have ex := S.orth (S.co hd) hx (by rwa [sub_sub_cancel])
  have pd : S.L d v = t⁻¹ • x := by rw [id,map_smul,map_sub,dx,ky,sub_zero]
  have nd : S.L (U-d) v = -(t⁻¹ • y) := by rw [id,map_smul,map_sub,ex,dy,zero_sub,smul_neg]
  refine ⟨d,hd,?_,?_,nd.trans_le (neg_nonpos.mpr (smul_nonneg (inv_pos.mpr t0).le hy.1)),
    (smul_nonneg (inv_pos.mpr t0).le hx.1).trans_eq pd.symm⟩
  · unfold Splits
    rw [pd,nd,id,smul_sub,sub_eq_add_neg]
  · intro q hq hqv
    have qa : Splits S.L q a := by
      unfold Splits a
      rw [map_smul,map_smul,map_add,map_add,map_smul,map_smul,S.unit hq.1,S.unit (S.co hq).1]
      calc
        _ = t • (S.L q v + S.L (U-q) v + r • U) := by rw [← show v = _ from hqv]
        _ = _ := by module
    exact (S.split_iff hd hq.1).mpr (all' q hq.1 (all q hq.1
      (Eq.symm ((S.split_iff hq ha).mp qa)) (central hq.1)))

include S in
theorem sigma_complete (sc : SupportC.SeqComplete U) : MonotoneSigma V := by
  have scale (a : V) (ha : 0 ≤ a) : ∃ t : ℝ, 1 ≤ t ∧ E (t⁻¹ • a) := by
    refine ⟨‖a‖+1,by simp,smul_nonneg (by positivity) ha,?_⟩
    have h := (S.le_norm a).trans (OrderUnitSpace.smul_le_smul_of_le_of_nonneg
      (show ‖a‖ ≤ ‖a‖+1 by linarith) OrderUnitSpace.ousUnit_nonneg)
    simpa only [inv_smul_smul₀ (by positivity : ‖a‖+1 ≠ 0)] using
      smul_le_smul_of_nonneg_left h (by positivity : 0 ≤ (‖a‖+1)⁻¹)
  have ambient {g : ℕ → V} (he : ∀ i, E (g i)) (hi : Monotone g) {w : V}
      (hw : IntervalSup g w) (z : V) (h : ∀ i, g i ≤ z) : w ≤ z := by
    obtain ⟨t,ht,hz⟩ := scale z ((he 0).1.trans (h 0))
    have h0 : 0 < t := by linarith
    have l := (inv_pos.mpr h0).le
    have u : E (t⁻¹ • U) := OrderUnitSpace.isEffect_smul_unit l (inv_le_one_of_one_le₀ ht)
    have f (i) : E (t⁻¹ • g i) := OrderUnitSpace.isEffect_smul l (inv_le_one_of_one_le₀ ht) (he i)
    obtain ⟨x,hx,k,m⟩ := sc _ f (fun i => smul_le_smul_of_nonneg_left (hi (Nat.le_succ i)) l)
    have a := smul_le_smul_of_nonneg_left (m _ u (fun i => smul_le_smul_of_nonneg_left (he i).2 l)) h0.le
    have b := smul_le_smul_of_nonneg_left (m _ hz (fun i => smul_le_smul_of_nonneg_left (h i) l)) h0.le
    rw [smul_inv_smul₀ h0.ne'] at a b
    exact (hw.2.2 _ ⟨smul_nonneg h0.le hx.1,a⟩ (fun i => by
      simpa only [smul_inv_smul₀ h0.ne'] using smul_le_smul_of_nonneg_left (k i) h0.le)).trans b
  rintro f hf ⟨b,hb⟩
  have u (i) : f i ≤ b := hb (Set.mem_range_self i)
  obtain ⟨t,ht,h⟩ := scale (b-f 0) (sub_nonneg.mpr (u 0))
  have h0 : 0 < t := by linarith
  have l := (inv_pos.mpr h0).le
  let g (i : ℕ) := t⁻¹ • (f i - f 0)
  have he (i) : E (g i) := ⟨smul_nonneg l (sub_nonneg.mpr (hf (Nat.zero_le _))),
    (smul_le_smul_of_nonneg_left (sub_le_sub_right (u i) _) l).trans h.2⟩
  have hi : Monotone g := fun i j ij => smul_le_smul_of_nonneg_left (sub_le_sub_right (hf ij) _) l
  obtain ⟨w,hw⟩ : ∃ w, IntervalSup g w := sc g he (fun i => hi (Nat.le_succ _))
  refine ⟨t • w + f 0,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    rw [← sub_le_iff_le_add]
    simpa only [g,smul_inv_smul₀ h0.ne'] using smul_le_smul_of_nonneg_left (hw.2.1 i) h0.le
  · intro z hz
    have k := ambient he hi hw (t⁻¹ • (z-f 0)) (fun i =>
      smul_le_smul_of_nonneg_left (sub_le_sub_right (hz (Set.mem_range_self i)) _) l)
    have m := smul_le_smul_of_nonneg_left k h0.le
    rw [smul_inv_smul₀ h0.ne'] at m
    exact le_sub_iff_add_le.mp m
end Base



/- Binary threshold and the tangent inequality. Facts groups consequences of
   the ambient assumptions with the sharp norm premise for use below. -/
structure Facts (S : Base V) : Prop where
  sc : SupportC.SeqComplete (orderUnit V)
  cc : S.ClosedComm
  sym : S.N

namespace Facts
open Base
variable {S : Base V} (H : Facts S)
variable {p q r d e x y a b f g : V} {s t : ℝ}
include H

lemma inv (hp : S.Sharp p) (hs : 1 ≤ s) (x : V) :
    S.T p s (S.R p s x) = x ∧ S.R p s (S.T p s x) = x :=
  S.invert hp hs (S.realCentral H.cc (by positivity) (inv_le_one_of_one_le₀ hs)) x

lemma forward (hp : S.Sharp p) (hq : S.Sharp q) (hs : 1 ≤ s) :
    ∃ r, S.Sharp r ∧ r ≤ S.T p s q ∧ S.T p s q ≤ s • r :=
  S.forward hp hq hs (S.realCentral H.cc (by positivity) (inv_le_one_of_one_le₀ hs))

lemma test (hp : S.Sharp p) (hq : S.Sharp q) (hn : q ≠ 0) (hs : 1 ≤ s) (ht : 0 ≤ t) :
    q ≤ t • S.R p s U ↔ 1 + (s-1)*‖S.L q p‖ ≤ t := by
  rw [← Base.formula H.sc H.cc H.sym hp hq hn s hs]
  constructor
  · intro h
    have k := S.Tmono hp hs h
    rw [map_smul,(H.inv hp hs U).1] at k
    exact S.norm_le (S.Tpos hp hs hq.1.1) ht k
  · intro h
    have k := S.Rmono hp hs ((S.order_norm _ _ ht).mp h).2
    rwa [(H.inv hp hs q).2,map_smul] at k

lemma threshold (hp : S.Sharp p) (hq : S.Sharp q) (hn : q ≠ 0)
    {a b : ℝ} (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) :
    a • p + b • q ≤ U ↔ a*b*‖S.L q p‖ ≤ (1-a)*(1-b) := by
  have h := sub_pos.mpr ha'
  have hs : 1 ≤ (1-a)⁻¹ := (one_le_inv₀ h).mpr (by linarith)
  have j := H.test hp hq hn hs (inv_pos.mpr hb).le
  have e : S.R p (1-a)⁻¹ U = U-a • p := by
    rw [R,S.unit (axisE (S.co hp).1 hs),axis,inv_inv,sub_sub_cancel]
    module
  have m : q ≤ b⁻¹ • (U-a • p) ↔ b • q ≤ U-a • p := by
    constructor
    · intro h; simpa only [smul_inv_smul₀ hb.ne'] using smul_le_smul_of_nonneg_left h hb.le
    · intro h; simpa only [inv_smul_smul₀ hb.ne'] using smul_le_smul_of_nonneg_left h (inv_pos.mpr hb).le
  rw [e,m,le_sub_iff_add_le'] at j
  rw [j]
  field_simp
  constructor <;> intro k <;> linarith only [k]

theorem binary : S.Binary := by
  intro p q hp _ _ hq hn _ a b ha ha' hb hb' h
  have h₁ : (0:ℝ) < a := by exact_mod_cast ha
  have h₂ : (a:ℝ) < 1 := by exact_mod_cast ha'
  have h₃ : (0:ℝ) < b := by exact_mod_cast hb
  have h₄ : (b:ℝ) < 1 := by exact_mod_cast hb'
  have h₅ : 0 < 2-(b:ℝ) := by linarith
  have u := (H.threshold hp hq hn h₁ h₂ h₃).mp h
  apply (H.threshold hp hq hn (by positivity)
    ((div_lt_one (by positivity)).mpr (by linarith)) (by positivity)).mpr
  field_simp
  linarith only [u]

omit H in
lemma num (S : Base V) {x : V} (hx : E x) {t : ℝ} (ht : 0 ≤ t) : ‖t • x‖ ≤ t := by
  rw [norm_smul,Real.norm_of_nonneg ht]
  exact mul_le_of_le_one_right ht (S.nle hx)

omit H in
lemma tight (hp : S.Sharp p) (x : V) : S.L p x ≤ ‖S.L p x‖ • p := by
  have k := S.mono hp.1 (S.le_norm (S.L p x))
  rwa [S.nest hp hp le_rfl,map_smul,S.unit hp.1] at k

lemma cut (ha : E a) (hb : E b) (hab : S.Comm a b) (hp : S.Sharp p) (ap : a ≤ p) :
    ∃ d, S.Sharp d ∧ d ≤ p ∧ S.L d b ≤ S.L d a ∧ S.L (U-d) a ≤ S.L (U-d) b ∧
      ∀ z, E z → S.Comm z a → S.Comm z b → S.Comm z d := by
  obtain ⟨x,y,hx,hy,xa,eq,k,m⟩ := S.signSplit H.sc H.cc ha hb hab
  obtain ⟨d,hd,xd,dy,l,n⟩ := S.supportSplit H.sc H.cc hx hy k
  refine ⟨d,hd,l p hp (xa.trans ap),?_,?_,fun z hz u v => n z hz (m z hz u v)⟩
  · rw [← sub_nonneg,← map_sub,eq,map_sub,dy,sub_zero]
    exact S.pos hd.1 hx.1
  · rw [← sub_nonpos,← map_sub,eq,map_sub,S.orth (S.co hd) hx (by rwa [sub_sub_cancel]),zero_sub]
    exact neg_nonpos.mpr (S.pos (S.co hd).1 hy.1)

lemma band (ha : E a) (hp : S.Sharp p) (ap : a ≤ p) (ht : 0 < t) (ht' : t ≤ 1) :
    ∃ d, S.Sharp d ∧ d ≤ p ∧ t • d ≤ S.L d a ∧ S.L (U-d) a ≤ t • (U-d) ∧ S.Comm a d := by
  have hb : E (t • U) := OrderUnitSpace.isEffect_smul_unit ht.le ht'
  have k := S.realCentral H.cc ht ht' ha
  obtain ⟨d,hd,dp,l,h,m⟩ := H.cut ha hb k hp ap
  rw [map_smul,S.unit hd.1] at l
  rw [map_smul,S.unit (S.co hd).1] at h
  exact ⟨d,hd,dp,l,h,m a ha rfl k⟩

lemma witness (ha : E a) (hp : S.Sharp p) (ap : a ≤ p) (ht : 0 < t) (ht' : t < ‖a‖) :
    ∃ d, S.Sharp d ∧ d ≠ 0 ∧ d ≤ p ∧ t • d ≤ a := by
  obtain ⟨d,hd,dp,h,k,c⟩ := H.band ha hp ap ht (ht'.le.trans (S.nle ha))
  have e := (S.split_iff hd ha).mpr c
  unfold Splits at e
  refine ⟨d,hd,?_,dp,h.trans ((le_add_of_nonneg_right (S.pos (S.co hd).1 ha.1)).trans_eq e.symm)⟩
  intro f
  subst d
  rw [sub_zero,S.rules.S3 ha] at k
  exact ht'.not_ge (S.norm_le ha.1 ht.le k)

/- Hs is the largest effect under the inverse-filter unit in the q corner. -/
lemma short (hp : S.Sharp p) (_hq : S.Sharp q) (hs : 1 ≤ s)
    (hr : S.Sharp r) (l : r ≤ S.T p s q) (u : S.T p s q ≤ s • r) :
    S.R p s r ≤ q ∧ (∀ x, E x → x ≤ q → x ≤ S.R p s U → x ≤ S.R p s r) := by
  have j := S.Rmono hp hs l
  rw [(H.inv hp hs q).2] at j
  refine ⟨j,fun x hx xq k => ?_⟩
  have b := S.Tmono hp hs k
  rw [(H.inv hp hs U).1] at b
  have a := S.Rmono hp hs (S.face hr ⟨S.Tpos hp hs hx.1,b⟩
    ⟨s,by linarith,(S.Tmono hp hs xq).trans u⟩).2.2
  rwa [(H.inv hp hs x).2] at a

lemma tangent (hp : S.Sharp p) (hq : S.Sharp q) (hs : 1 < s) :
    q - (s-1) • S.L q p ≤ S.R p s U := by
  obtain ⟨r,hr,lo,hi⟩ := H.forward hp hq hs.le
  obtain ⟨l,k⟩ := H.short hp hq hs.le hr lo hi
  apply le_trans _ (S.Rmono hp hs.le hr.1.2)
  let a := q-S.R p s r
  have ha := diff hq.1 (S.EL (axisE (S.co hp).1 hs.le) hr.1) l
  have aq : a ≤ q := sub_le_self _ (S.Rpos hp hs.le hr.1.1)
  rw [sub_le_comm]
  by_contra bad
  have h0 : 0 < s-1 := by linarith
  have s0 : 0 < s := by linarith
  let y := S.L q (U-p)
  let v := s⁻¹ • (a+(s-1) • y)
  have yq : y ≤ q := S.left hq.1 (S.co hp).1
  have vq : v ≤ q := by
    have z := smul_le_smul_of_nonneg_left
      (add_le_add aq (smul_le_smul_of_nonneg_left yq h0.le)) (inv_pos.mpr s0).le
    rwa [show q+(s-1) • q = s • q by module,inv_smul_smul₀ s0.ne'] at z
  have ev : E v := ⟨smul_nonneg (inv_pos.mpr s0).le
    (add_nonneg ha.1 (smul_nonneg h0.le (S.pos hq.1 (S.co hp).1.1))),vq.trans hq.1.2⟩
  have lt : s⁻¹*(s-1) < ‖v‖ := by
    by_contra! w
    have j := S.mono hq.1 ((S.order_norm _ _ (mul_nonneg (inv_pos.mpr s0).le h0.le)).mp w).2
    rw [(S.fixes hq ev vq).1,map_smul,S.unit hq.1] at j
    have m := smul_le_smul_of_nonneg_left j s0.le
    unfold v y at m
    rw [mul_smul,smul_inv_smul₀ s0.ne',smul_inv_smul₀ s0.ne',map_sub,S.unit hq.1,smul_sub] at m
    apply bad
    simpa only [sub_sub_cancel] using (le_sub_iff_add_le.mpr m)
  obtain ⟨v₀,vl,vu⟩ := exists_between lt
  have st := mul_pos (inv_pos.mpr s0) h0
  have vpos := st.trans vl
  obtain ⟨d,hd,hn,dq,vd⟩ := H.witness ev hq vq vpos vu
  have hv := (OrderUnitSpace.smul_le_smul_of_le_of_nonneg vl.le hd.1.1).trans vd
  let c := 1+(s-1)*‖S.L d p‖
  have c1 : 1 ≤ c := le_add_of_nonneg_right (mul_nonneg h0.le (norm_nonneg _))
  have c0 : 0 < c := by linarith
  have dd : c⁻¹ • d ≤ d := by
    simpa only [one_smul] using OrderUnitSpace.smul_le_smul_of_le_of_nonneg
      (inv_le_one_of_one_le₀ c1) hd.1.1
  have m := smul_le_smul_of_nonneg_left ((H.test hp hd hn hs.le c0.le).mpr le_rfl) (inv_pos.mpr c0).le
  rw [inv_smul_smul₀ c0.ne'] at m
  have w := k _ ⟨smul_nonneg (inv_pos.mpr c0).le hd.1.1,dd.trans hd.1.2⟩ (dd.trans dq) m
  have j := S.mono hd.1 (smul_le_smul_of_nonneg_left hv s0.le)
  unfold v a y at j
  rw [mul_smul,smul_inv_smul₀ s0.ne',smul_inv_smul₀ s0.ne',map_smul,hd.2,map_add,map_sub,
    (S.fixes hq hd.1 dq).2,map_smul,S.nest hq hd dq,map_sub,S.unit hd.1,smul_sub] at j
  have w' := S.mono hd.1 w
  rw [map_smul,hd.2] at w'
  have b : (s-1) • S.L d p ≤ (1-c⁻¹) • d := by
    rw [sub_smul (1:ℝ) c⁻¹,one_smul,le_sub_iff_add_le]
    have i : (s-1) • S.L d p ≤ d-S.L d (S.R p s r) := by
      rw [← sub_le_iff_le_add] at j
      simpa only [sub_sub_cancel] using j
    exact le_sub_iff_add_le.mp (i.trans (sub_le_sub_left w' d))
  have z := S.nmono (smul_nonneg h0.le (S.pos hd.1 hp.1.1)) b
  rw [norm_smul,norm_smul,Real.norm_of_nonneg h0.le,Real.norm_of_nonneg
    (sub_nonneg.mpr (inv_le_one_of_one_le₀ c1)),S.nsharp hd hn,mul_one] at z
  have g : c ≤ 1 := by
    by_contra! l
    have zz : c-1 ≤ 1-c⁻¹ := by unfold c at *; linarith only [z]
    field_simp at zz
    nlinarith [sq_pos_of_pos (sub_pos.mpr l)]
  have zero : ‖S.L d p‖ = 0 := by
    unfold c at g
    nlinarith [norm_nonneg (S.L d p)]
  have ww : c = 1 := le_antisymm g c1
  rw [ww,inv_one,one_smul] at w'
  have u : S.L d (S.R p s r) = d := le_antisymm
    (S.left hd.1 (S.EL (axisE (S.co hp).1 hs.le) hr.1)) w'
  have i := S.mono hd.1 vd
  unfold v a y at i
  rw [map_smul,hd.2,map_smul,map_add,map_sub,(S.fixes hq hd.1 dq).2,u,sub_self,zero_add,
    map_smul,S.nest hq hd dq,map_sub,S.unit hd.1,norm_eq_zero.mp zero,sub_zero,smul_smul] at i
  have n := S.nmono (smul_nonneg vpos.le hd.1.1) i
  rw [norm_smul,norm_smul,Real.norm_of_nonneg vpos.le,Real.norm_of_nonneg st.le,
    S.nsharp hd hn,mul_one,mul_one] at n
  exact vl.not_ge n
end Facts

/- Reverse lower bounds via the supports of large dilations. -/
namespace Facts
open Base
variable {S : Base V} (H : Facts S)
variable {p q r d e x y a b f g : V} {s t : ℝ}
include H

omit H in
lemma cozero (hp : S.Sharp p) (hq : S.Sharp q) (h : q ≤ p) :
    S.L (U-p) q = 0 := S.orth (S.co hp) hq.1 (by rwa [sub_sub_cancel])

omit H in
lemma LT (hp : S.Sharp p) (hs : 1 ≤ s) (x : V) :
    S.T p s (S.L p x) = s • S.L p x := by
  obtain ⟨i,j⟩ := S.axisP hp hs
  change s • S.L (axis p s⁻¹) (S.L p x) = _
  rw [S.comp (axisE hp.1 hs) hp.1 (j.trans i.symm),j]

omit H in
lemma kills (hr : S.Sharp r) (hx : 0 ≤ x) (h : x ≤ s • r) :
    S.L (U-r) x = 0 := by
  have k := S.mono (S.co hr).1 h
  rw [map_smul,cozero hr hr le_rfl,smul_zero] at k
  exact le_antisymm k (S.pos (S.co hr).1 hx)

/-- A subprojection seen with uniformly positive weight is nearly contained
    in a suitably dilated support. The scale is chosen before the support. -/
lemma saturate (hp : S.Sharp p) (hq : S.Sharp q) (hd : S.Sharp d) (hn : d ≠ 0)
    (_dp : d ≤ p) (ht : 0 < t) (dt : t • d ≤ S.L p q) {c : ℝ} (hc : c < 1) :
    ∃ s r, 1 ≤ s ∧ S.Sharp r ∧ r ≤ S.T p s q ∧ S.T p s q ≤ s • r ∧ c < ‖S.L d r‖ := by
  obtain ⟨h,h0,hb⟩ := exists_between (show 0 < min 1 (t*(1-c)) by
    exact lt_min zero_lt_one (mul_pos ht (sub_pos.mpr hc)))
  obtain ⟨h1,he⟩ := lt_min_iff.mp hb
  let s := (h^2)⁻¹
  have hs : 1 ≤ s := (one_le_inv₀ (by positivity : 0 < h^2)).mpr (by nlinarith)
  obtain ⟨r,hr,l,u⟩ := H.forward hp hq hs
  refine ⟨s,r,hs,hr,l,u,?_⟩
  have j := H.tangent (S.co hq) hp (show 1 < 1+h by linarith)
  rw [show 1+h-1 = h by ring,map_sub,S.unit hp.1,R,S.unit (axisE (S.co (S.co hq)).1 (by linarith)),
    sub_sub_cancel,axis] at j
  have k := smul_le_smul_of_nonneg_left j (show 0 ≤ 1+h by positivity)
  rw [smul_add,smul_inv_smul₀ (by positivity : 1+h ≠ 0)] at k
  have a : ((1+h)*h) • S.L p q ≤ h^2 • p + (U-p) + h • q := by
    rw [← sub_le_sub_iff_right (((1+h)*h) • S.L p q - (1+h) • (p - h • (p - S.L p q)))]
    convert k using 1 <;> module
  have w := S.Tmono hp hs a
  have tp : S.T p s p = s • p := congrArg (s • ·) (S.axisP hp hs).2
  rw [map_smul,LT hp hs,map_add,map_add,map_smul,tp,map_sub,S.Tunit hp hs,tp,map_smul,
    smul_smul,smul_smul,show h^2*s = 1 by unfold s; field_simp,
    one_smul,show p + (U + (s-1) • p - s • p) = U by module] at w
  have v := S.mono (S.co hr).1 w
  rw [map_add,map_smul,map_smul,S.unit (S.co hr).1,kills hr (S.Tpos hp hs hq.1.1) u,
    smul_zero,add_zero] at v
  have m := S.mono (S.co hr).1 dt
  rw [map_smul] at m
  have hpos : 0 < (1+h)*h*s := by unfold s; positivity
  have n := S.nmono (smul_nonneg hpos.le (smul_nonneg ht.le (S.pos (S.co hr).1 hd.1.1)))
    ((smul_le_smul_of_nonneg_left m hpos.le).trans v)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hpos.le,Real.norm_of_nonneg ht.le,H.sym (S.co hr) hd] at n
  have m' := n.trans (S.nle (S.co hr).1)
  have k' : t * ‖S.L d (U-r)‖ ≤ h := by
    unfold s at m'
    field_simp at m'
    nlinarith [mul_nonneg ht.le (norm_nonneg (S.L d (U-r)))]
  have o := norm_add_le (S.L d r) (S.L d (U-r))
  rw [S.rules.split hd.1 hr.1,S.nsharp hd hn] at o
  apply lt_of_mul_lt_mul_left _ ht.le
  linarith only [k',he,mul_le_mul_of_nonneg_left o ht.le]

/- If compression of p to q is at least t, the reverse compression on
   every dilated support has an upper bound obtained from a single band. -/
lemma shortBound (hp : S.Sharp p) (hq : S.Sharp q) (ht : 0 < t) (tq : t • q ≤ S.L q p)
    (hs : 1 ≤ s) (hr : S.Sharp r) (l : r ≤ S.T p s q) (u : S.T p s q ≤ s • r) :
    S.L p r ≤ t⁻¹ • S.L p q := by
  have j := (H.short hp hq hs hr l u).1
  have he := S.EL (axisE (S.co hp).1 hs) hr.1
  let w := S.R p s r
  have h : ‖w‖ ≤ (s*t)⁻¹ := by
    by_contra! bad
    have s0 : 0 < s := by linarith
    obtain ⟨b,hb,hb'⟩ := exists_between bad
    have b0 : 0 < b := (inv_pos.mpr (mul_pos s0 ht)).trans hb
    obtain ⟨d,hd,hn,dq,bd⟩ := H.witness (a := w) he hq j b0 hb'
    have i := S.mono hd.1 tq
    rw [map_smul,(S.fixes hq hd.1 dq).2,S.nest hq hd dq] at i
    have m := S.nmono (smul_nonneg ht.le hd.1.1) i
    rw [norm_smul,Real.norm_of_nonneg ht.le,S.nsharp hd hn,mul_one] at m
    have tc := S.nle (S.EL hd.1 hp.1)
    have v := smul_le_smul_of_nonneg_left (bd.trans (S.Rmono hp hs hr.1.2)) (inv_pos.mpr b0).le
    rw [inv_smul_smul₀ b0.ne'] at v
    have o := (H.test hp hd hn hs (inv_pos.mpr b0).le).mp v
    have z : s*t ≤ b⁻¹ := by nlinarith
    exact hb.not_ge ((le_inv_comm₀ (mul_pos s0 ht) b0).mp z)
  have c := S.mono hq.1 (S.le_norm w)
  rw [(S.fixes (x := w) hq he j).1,map_smul,S.unit hq.1] at c
  have v := S.mono hp.1 (S.Tmono hp hs (c.trans (OrderUnitSpace.smul_le_smul_of_le_of_nonneg h hq.1.1)))
  unfold w at v
  rw [(H.inv hp hs r).1,map_smul,map_smul,S.PT hp hs,smul_smul,
    show (s*t)⁻¹*s=t⁻¹ by rw [mul_inv_rev,mul_assoc,inv_mul_cancel₀ (by linarith : s ≠ 0),mul_one]] at v
  exact v

def Cover (S : Base V) (g x : V) : Prop :=
  S.Sharp g ∧ x ≤ g ∧ ∀ r, S.Sharp r → x ≤ r → g ≤ r

lemma cover (hx : E x) : ∃ g, Cover S g x := by
  obtain ⟨g,hg,xg,_,m,_⟩ := S.supportSplit H.sc H.cc hx OrderUnitSpace.isEffect_zero (map_zero _)
  exact ⟨g,hg,xg,m⟩

omit H in
lemma cutDown (hp : S.Sharp p) (hd : S.Sharp d) (dp : d ≤ p)
    (hx : E x) (xp : x ≤ p) (c : S.Comm x d) :
    x = S.L d x + S.L (p-d) x := by
  have e := (S.split_iff hd hx).mpr c
  have j := S.overlap (x := x) (show E (p-d) from diff hp.1 hd.1 dp) (S.co hp).1 hd.1
    (by rw [show p-d+(U-p)+d = U by abel]) (by rw [show p-d+(U-p) = U-d by abel]; exact S.co hd)
    (by rw [sub_add_cancel]; exact hp)
  rw [show p-d+(U-p) = U-d by abel,sub_add_cancel,(S.fixes hp hx xp).1] at j
  unfold Splits at e
  rwa [j] at e

omit H in
lemma minus (hp : S.Sharp p) (hd : S.Sharp d) (dp : d ≤ p) : S.Sharp (p-d) := by
  have k := (sharp_complement_in S.order_norm _ (S.alt hp) (S.alt hd) dp).1
  exact ⟨k.1,(S.onE k.1 k.1).trans k.2⟩

lemma transfer (hp : S.Sharp p) (hq : S.Sharp q) (ht : 0 < t) (t1 : t ≤ 1)
    (tq : t • q ≤ S.L q p) (cg : Cover S g (S.L p q)) :
    t • g ≤ S.L p q := by
  let x := S.L p q
  obtain ⟨hg,xg,m⟩ := cg
  have gp := m p hp (S.left hp.1 hq.1)
  have hx : E x := S.EL hp.1 hq.1
  by_contra bad
  have hy := diff hg.1 hx xg
  have yg : g-x ≤ g := sub_le_self _ hx.1
  have lt : 1-t < ‖g-x‖ := by
    by_contra! v
    have h := S.mono hg.1 ((S.order_norm _ _ (sub_nonneg.mpr t1)).mp v).2
    rw [(S.fixes hg hy yg).1,map_smul,S.unit hg.1,sub_smul,one_smul,sub_le_sub_iff_left] at h
    exact bad h
  obtain ⟨b,hb,bl⟩ := exists_between lt
  have b0 : 0 < b := lt_of_le_of_lt (sub_nonneg.mpr t1) hb
  obtain ⟨k,hk,kg,h,low,c⟩ := H.band hy hg yg b0 (bl.le.trans (S.nle hy))
  have xk : S.Comm x k := by
    have a := S.fixes hg hk.1 kg
    have z := S.commSub hk.1 hg.1 hy yg (a.2.trans a.1.symm) (Eq.symm c)
    rw [sub_sub_cancel] at z
    exact Eq.symm z
  have kn : k ≠ 0 := by
    intro e
    subst k
    rw [sub_zero,S.rules.S3 hy] at low
    exact bl.not_ge (S.norm_le hy.1 b0.le low)
  have nz : S.L k x ≠ 0 := by
    intro eq
    have ux := S.compression_base.kernel hk hx eq
    have ku := m _ (S.co hk) ux
    have w := S.orth hk hk.1 (kg.trans ku)
    exact kn (hk.2.symm.trans w)
  obtain ⟨δ,δ0,δl⟩ := exists_between (norm_pos_iff.mpr nz)
  obtain ⟨d,hd,hn,dk,dd⟩ := H.witness (S.EL hk.1 hx) hk (S.left hk.1 hx) δ0 δl
  have dx := dd.trans ((le_add_of_nonneg_right (S.pos (S.co hk).1 hx.1)).trans_eq
    ((S.split_iff hk hx).mpr xk).symm)
  have ct : t⁻¹*(1-b) < 1 := by rw [inv_mul_lt_iff₀ ht]; linarith
  obtain ⟨s,r,hs,hr,l,u,ab⟩ := H.saturate hp hq hd hn (dk.trans (kg.trans gp)) δ0 dx ct
  have j := S.mono hd.1 (H.shortBound hp hq ht tq hs hr l u)
  rw [S.nest hp hd (dk.trans (kg.trans gp)),map_smul] at j
  have v := S.mono hd.1 h
  rw [map_smul,(S.fixes hk hd.1 dk).2,S.nest hk hd dk,map_sub,(S.fixes hg hd.1 (dk.trans kg)).2] at v
  have a : S.L d x ≤ (1-b) • d := by
    rw [sub_smul,one_smul]; exact le_sub_comm.mp v
  have z := S.nmono (S.pos hd.1 hr.1.1) (j.trans (smul_le_smul_of_nonneg_left a (inv_pos.mpr ht).le))
  rw [smul_smul] at z
  exact ab.not_ge (z.trans (num S hd.1 (mul_nonneg (inv_pos.mpr ht).le (sub_nonneg.mpr (bl.le.trans (S.nle hy))))))
end Facts


/- Orthogonality of the images of a spectral cut and its complement. -/
namespace Facts
open Base
variable {S : Base V} (H : Facts S)
variable {p q r d e x y a b f g k : V} {s t : ℝ}
include H

omit H in
lemma boundL (hp : S.Sharp p) (_hx : E x) {t : ℝ} (h : ‖S.L p x‖ ≤ t) :
    S.L p x ≤ t • p :=
  (tight hp _).trans (OrderUnitSpace.smul_le_smul_of_le_of_nonneg h hp.1.1)

lemma flip (hp : S.Sharp p) (hq : S.Sharp q) (ht : 0 ≤ t) (h : S.L p q ≤ t • p) :
    S.L q p ≤ t • q := by
  apply boundL hq hp.1
  rw [H.sym hq hp]
  exact (S.nmono (S.pos hp.1 hq.1.1) h).trans (num S hp.1 ht)

omit H in
lemma sum_of_le (hp : S.Sharp p) (hq : S.Sharp q) (hr : S.Sharp r)
    (a : p ≤ r) (b : q ≤ r) (h : p+q ≤ U) : p+q ≤ r := by
  have l := S.compression_base.kernel (S.co hr) (S.sharpSum hp hq h).1
    (by rw [map_add,cozero hr hp a,cozero hr hq b,add_zero])
  rwa [sub_sub_cancel] at l

omit H in
lemma covKill (hg : Cover S g (S.L p f)) (hp : S.Sharp p) (hf : S.Sharp f) :
    g ≤ p ∧ S.L (p-g) f = 0 ∧ S.L f g = S.L f p := by
  have gp := hg.2.2 p hp (S.left hp.1 hf.1)
  have hm := minus hp hg.1 gp
  have k : S.L (p-g) f = 0 := by
    rw [← S.nest hp hm (sub_le_self _ hg.1.1.1)]
    apply S.orth hm (S.EL hp.1 hf.1)
    exact hg.2.1.trans (le_sub_iff_add_le.mpr (by rw [add_sub_cancel]; exact hp.1.2))
  have z := S.rules.S4 hm.1 hf.1 k
  rw [map_sub,sub_eq_zero] at z
  exact ⟨gp,k,z.symm⟩

omit H in
lemma vanish (hp : S.Sharp p) (hq : S.Sharp q) (hf : S.Sharp f) (fq : f ≤ q)
    (h : S.L p f = 0) : S.L q p ≤ q-f := by
  have k : S.L f (S.L q p) = 0 := by rw [S.nest hq hf fq,S.rules.S4 hp.1 hf.1 h]
  have v := S.compression_base.kernel hf (S.EL hq.1 hp.1) k
  have z := S.mono hq.1 v
  rwa [S.nest hq hq le_rfl,map_sub,S.unit hq.1,(S.fixes hq hf.1 fq).1] at z

lemma retained (hq : S.Sharp q) (hg : S.Sharp g) (hf : S.Sharp f)
    (fq : f ≤ q) (ht : 0 < t) (t1 : t ≤ 1) (h : t • g ≤ S.L g f)
    (hs : 1 ≤ s) (hr : S.Sharp r) (l : r ≤ S.T q s g) :
    ‖S.L r (U-f)‖ ≤ 1-t := by
  by_contra! bad
  obtain ⟨b,bl,bu⟩ := exists_between bad
  obtain ⟨a,ha,ar,hn,hi⟩ := S.topBand H.sc H.cc (S.co hf) hr
    ((sub_nonneg.mpr t1).trans_lt bl) bu
  rw [sub_sub_cancel] at hi
  have a0 : a ≠ 0 := by
    intro w
    subst a
    rw [S.rules.S4 (S.co hf).1 ha.1 (map_zero _),norm_zero] at hn
    linarith
  have hc := S.realCentral H.cc (by positivity : 0 < s⁻¹) (inv_le_one_of_one_le₀ hs)
  obtain ⟨v,hv,j,m⟩ := S.back hq ha hs hc
  have vg : v ≤ g := by
    have i := S.Rmono hq hs (ar.trans l)
    rw [(H.inv hq hs g).2] at i
    exact (S.face hg hv.1 ⟨s,by linarith,m.trans (smul_le_smul_of_nonneg_left i (by linarith))⟩).2.2
  have vn : v ≠ 0 := by
    intro w
    have i := S.Tmono hq hs j
    rw [w,map_zero,(H.inv hq hs a).1] at i
    exact a0 (le_antisymm i ha.1.1)
  have k := S.mono hv.1 h
  rw [map_smul,(S.fixes hg hv.1 vg).2,S.nest hg hv vg] at k
  have u := S.nmono (smul_nonneg ht.le hv.1.1) k
  rw [norm_smul,Real.norm_of_nonneg ht.le,S.nsharp hv vn,mul_one,H.sym hv hf] at u
  have j' := S.mono hf.1 m
  have i := S.PT hq hs (S.R q s a)
  rw [(H.inv hq hs a).1] at i
  have o := congrArg (S.L f) i
  rw [map_smul,S.nest hq hf fq,S.nest hq hf fq] at o
  rw [map_smul,← o] at j'
  have v' := S.nmono (S.pos hf.1 hv.1.1) j'
  rw [H.sym hf ha] at v'
  linarith

/-- Orthogonality after compressing two bands. Only one band needs
    a strictly positive lower endpoint. -/
lemma separate (hp : S.Sharp p) (hq : S.Sharp q) (hf : S.Sharp f)
    (fq : f ≤ q) (ht : 0 < t) (t1 : t ≤ 1) (h : t • f ≤ S.L f p)
    (split : S.L q p = S.L f p + S.L (q-f) p)
    (cg : Cover S g (S.L p f)) (ck : Cover S k (S.L p (q-f))) : g+k ≤ U := by
  have he := minus hq hf fq
  have eq := sub_le_self q hf.1.1
  have hg := cg.1
  obtain ⟨gp,kf,fg⟩ := covKill cg hp hf
  have m := vanish (minus hp hg gp) hq hf fq kf
  have l : S.L (q-f) g ≤ S.L q g := by
    have a := (S.fixes he (S.EL hq.1 (minus hp hg gp).1) m).1
    rw [S.nest hq he eq,map_sub,map_sub] at a
    rw [split,sub_eq_sub_iff_add_eq_add] at a
    have j := add_right_cancel (show S.L (q-f) g + S.L f p + S.L (q-f) p = S.L q g + S.L (q-f) p by
      rw [add_assoc,add_comm (S.L q g),a,add_comm (S.L (q-f) g)])
    exact (le_add_of_nonneg_right (S.pos hf.1 hp.1.1)).trans_eq j
  have z : S.L (q-f) g = 0 := by
    by_contra ne
    obtain ⟨δ,hδ,v⟩ := exists_between (norm_pos_iff.mpr ne)
    obtain ⟨d,hd,hn,de,dd⟩ := H.witness (S.EL he.1 hg.1) he (S.left he.1 hg.1) hδ v
    obtain ⟨s,r,hs,hr,lo,_,lt⟩ := H.saturate hq hg hd hn (de.trans eq) hδ (dd.trans l)
      (show 1-t < 1 by linarith)
    have i := H.transfer hp hf ht t1 h cg
    have j := S.mono hg.1 i
    rw [map_smul,hg.2,S.nest hp hg gp] at j
    have o := H.retained hq hg hf fq ht t1 j hs hr lo
    have du : d ≤ U-f := de.trans (sub_le_sub_right hq.1.2 f)
    rw [H.sym hd hr] at lt
    exact lt.not_ge ((S.nmono (S.pos hr.1 hd.1.1) (S.mono hr.1 du)).trans o)
  have v := S.rules.S4 he.1 hg.1 z
  have u : S.L g (S.L p (q-f)) = 0 := by rw [S.nest hp hg gp,v]
  exact le_sub_iff_add_le'.mp (ck.2.2 _ (S.co hg) (S.compression_base.kernel hg (S.EL hp.1 he.1) u))
end Facts


/- Reassembly of the two orientations of a pair on one interval. -/
namespace Facts
open Base
variable {S : Base V} (H : Facts S)
variable {p q r d e f g h k v : V} {a b : ℝ}

def err (S : Base V) (p q : V) :=
  S.L p q - S.L (U-p) q - S.L q p + S.L (U-q) p + q - p

lemma total (hp : S.Sharp p) (hq : S.Sharp q) (cg : Cover S g (S.L p q))
    (ch : Cover S h (S.L (U-p) q)) : S.Sharp (g+h) ∧ q ≤ g+h := by
  obtain ⟨gp,z,_⟩ := covKill cg hp hq
  obtain ⟨hc,w,_⟩ := covKill ch (S.co hp) hq
  have u := (add_le_add gp hc).trans_eq (add_sub_cancel p U)
  have hv := S.sharpSum cg.1 ch.1 u
  refine ⟨hv,?_⟩
  have j : S.L q (U-(g+h)) = 0 := by
    rw [show U-(g+h) = p-g+(U-p-h) by abel,map_add,
      S.rules.S4 (minus hp cg.1 gp).1 hq.1 z,S.rules.S4 (minus (S.co hp) ch.1 hc).1 hq.1 w,add_zero]
  simpa only [sub_sub_cancel] using S.compression_base.kernel (S.co hv) hq.1 (S.rules.S4 hq.1 (S.co hv).1 j)

lemma part (hq : S.Sharp q) (hv : S.Sharp v) (hg : S.Sharp g)
    (qv : q ≤ v) (gv : g ≤ v) : S.L (U-q) g = S.L (v-q) g := by
  have k := S.overlap (x := g) (minus hv hq qv).1 (S.co hv).1 hq.1
    (by rw [show v-q+(U-v)+q = U by abel]) (by rw [show v-q+(U-v)=U-q by abel]; exact S.co hq)
    (by rw [sub_add_cancel];exact hv)
  rwa [show v-q+(U-v)=U-q by abel,sub_add_cancel,(S.fixes hv hg.1 gv).1] at k

lemma complementPart (hp : S.Sharp p) (hq : S.Sharp q) (cg : Cover S g (S.L p q))
    (hv : S.Sharp v) (qv : q ≤ v) (gv : g ≤ v) :
    S.L (U-q) p = S.L (v-q) g + (p-g) := by
  obtain ⟨gp,z,_⟩ := covKill cg hp hq
  have hm := minus hp cg.1 gp
  have l := S.compression_base.kernel hq hm.1 (S.rules.S4 hm.1 hq.1 z)
  have m := (S.fixes (S.co hq) hm.1 l).1
  rw [map_sub,part hq hv cg.1 qv gv,sub_eq_iff_eq_add] at m
  rw [m,add_comm]

lemma addErr (hp : S.Sharp p) (hq : S.Sharp q) (hf : S.Sharp f) (fq : f ≤ q)
    (split : S.L q p = S.L f p + S.L (q-f) p)
    (cg : Cover S g (S.L p f)) (ck : Cover S k (S.L p (q-f))) (gk : g+k ≤ U) :
    err S p q = err S p f + err S p (q-f) := by
  have he := minus hq hf fq
  have eq := sub_le_self q hf.1.1
  obtain ⟨gp,z,_⟩ := covKill cg hp hf
  have a : g ≤ U-(q-f) := by
    have m := S.orth cg.1 (S.EL hp.1 he.1) (ck.2.1.trans (le_sub_iff_add_le'.mpr gk))
    rw [S.nest hp cg.1 gp] at m
    exact S.compression_base.kernel he cg.1.1 (S.rules.S4 cg.1.1 he.1 m)
  have b := S.compression_base.kernel hf (minus hp cg.1 gp).1 (S.rules.S4 (minus hp cg.1 gp).1 hf.1 z)
  have l := part hf (S.co he) cg.1 (le_sub_iff_add_le.mpr (by rw [add_sub_cancel]; exact hq.1.2)) a
  have u := part he (S.co hf) (minus hp cg.1 gp)
    (sub_le_sub_right hq.1.2 f) b
  rw [show U-(q-f)-f = U-q by abel] at l
  rw [show U-f-(q-f) = U-q by abel] at u
  rw [map_sub,map_sub] at u
  have m := (S.fixes (S.co hf) (minus hp cg.1 gp).1 b).1
  rw [map_sub,l] at m
  have n := (S.fixes (S.co he) cg.1.1 a).1
  rw [n,sub_eq_iff_eq_add] at u
  rw [sub_eq_iff_eq_add] at m
  unfold err
  rw [map_sub,map_sub,split,m,u]
  abel

include H
lemma interval (hp : S.Sharp p) (hq : S.Sharp q) (cg : Cover S g (S.L p q))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (l : a • q ≤ S.L q p) (u : S.L q p ≤ b • q) :
    a • g ≤ S.L p q ∧ S.L p q ≤ b • g := by
  constructor
  · rcases ha.eq_or_lt with he|ht
    · rw [← he,zero_smul]; exact S.pos hp.1 hq.1.1
    · exact H.transfer hp hq ht (hab.trans hb) l cg
  · have k := S.mono cg.1.1 (H.flip hq hp (ha.trans hab) u)
    have gp := (covKill cg hp hq).1
    rwa [(S.fixes cg.1 (S.EL hp.1 hq.1) cg.2.1).1,map_smul,(S.fixes hp cg.1.1 gp).2] at k

lemma localUpper (hp : S.Sharp p) (hq : S.Sharp q) (cg : Cover S g (S.L p q))
    (hv : S.Sharp v) (qv : q ≤ v) (gv : g ≤ v)
    (_ha : 0 ≤ a) (ha' : a ≤ 1) (l : a • g ≤ S.L p q) :
    S.L (v-q) g ≤ (1-a) • (v-q) := by
  have gp := (covKill cg hp hq).1
  apply H.flip cg.1 (minus hv hq qv) (sub_nonneg.mpr ha')
  have m := (S.fixes cg.1 (S.EL hp.1 hq.1) cg.2.1).1
  rw [S.nest hp cg.1 gp] at m
  rw [map_sub,(S.fixes hv cg.1.1 gv).2,m,sub_smul,one_smul]
  exact sub_le_sub_left l _

lemma errBound (hp : S.Sharp p) (hq : S.Sharp q) (cg : Cover S g (S.L p q))
    (ch : Cover S h (S.L (U-p) q)) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (l : a • q ≤ S.L q p) (u : S.L q p ≤ b • q) :
    -((b-a) • (g+h)) ≤ err S p q ∧ err S p q ≤ (b-a) • (g+h) := by
  have gl : g ≤ g+h := le_add_of_nonneg_right ch.1.1.1
  have hl : h ≤ g+h := le_add_of_nonneg_left cg.1.1.1
  obtain ⟨hv,qv⟩ := total hp hq cg ch
  obtain ⟨g1,g2⟩ := H.interval hp hq cg ha hab hb l u
  obtain ⟨h1,h2⟩ := H.interval (S.co hp) hq ch (sub_nonneg.mpr hb) (sub_le_sub_left hab 1)
    (sub_le_self _ ha) (by rw [map_sub,S.unit hq.1,sub_smul,one_smul];exact sub_le_sub_left u _)
    (by rw [map_sub,S.unit hq.1,sub_smul,one_smul];exact sub_le_sub_left l _)
  let v := g+h
  let X := S.L p q + (h-S.L (U-p) q)
  let Y := S.L q p + S.L (v-q) h
  have xl : a • v ≤ X := by
    rw [show a • v = a • g + a • h by unfold v; rw [smul_add]]
    rw [sub_smul,one_smul] at h2
    exact add_le_add g1 (le_sub_comm.mp h2)
  have xu : X ≤ b • v := by
    rw [show b • v = b • g + b • h by unfold v; rw [smul_add]]
    rw [sub_smul,one_smul] at h1
    exact add_le_add g2 (sub_le_comm.mp h1)
  have yg := H.localUpper hp hq cg hv qv gl ha (hab.trans hb) g1
  have yh := H.localUpper (S.co hp) hq ch hv qv hl (sub_nonneg.mpr hb) (sub_le_self _ (ha.trans hab)) h1
  rw [sub_sub_cancel] at yh
  have m := minus hv hq qv
  have sum : S.L (v-q) g + S.L (v-q) h = v-q := by
    rw [← map_add]
    exact (S.fixes hv m.1 (sub_le_self _ hq.1.1)).2
  have yl : a • v ≤ Y := by
    have k := sub_le_sub_left yg (v-q)
    rw [sub_smul,one_smul,sub_sub_cancel,show v-q-S.L (v-q) g = S.L (v-q) h from
      sub_eq_iff_eq_add'.mpr sum.symm] at k
    exact (show a • v = a • q + a • (v-q) by module).trans_le (add_le_add l k)
  have yu : Y ≤ b • v := (add_le_add u yh).trans_eq (by change b • q + b • (v-q) = _; module)
  have eq : err S p q = X-Y := by
    have c := complementPart hp hq cg hv qv gl
    have j := eq_sub_of_add_eq sum
    unfold err X Y
    change S.L (v-q) g = _ at j
    rw [c,j]
    unfold v
    abel
  rw [eq,sub_smul,neg_sub]
  exact ⟨sub_le_sub xl yu,sub_le_sub xu yl⟩
end Facts


/- Recursive bisection and the reduction. -/
namespace Facts
open Base
variable {S : Base V} (H : Facts S)
variable {p q f g h k : V} {a b : ℝ}

lemma smaller (hp : S.Sharp p) (_hq : S.Sharp q) (_hf : S.Sharp f) (fq : f ≤ q)
    (cg : Cover S g (S.L p q)) (ck : Cover S k (S.L p f)) : k ≤ g :=
  ck.2.2 _ cg.1 ((S.mono hp.1 fq).trans cg.2.1)

lemma restrict (hq : S.Sharp q) (hf : S.Sharp f) (fq : f ≤ q)
    (l : a • q ≤ S.L q p) (u : S.L q p ≤ b • q) :
    a • f ≤ S.L f p ∧ S.L f p ≤ b • f := by
  have i := S.mono hf.1 l
  have j := S.mono hf.1 u
  rw [map_smul,(S.fixes hq hf.1 fq).2,S.nest hq hf fq] at i j
  exact ⟨i,j⟩

include H

/-- Halve an interval for the compression to q. In the other direction
    the supports fit inside the previous pair of supports, with no overlap. -/
lemma mesh (n : ℕ) (hp : S.Sharp p) (hq : S.Sharp q) (cg : Cover S g (S.L p q))
    (ch : Cover S h (S.L (U-p) q)) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (l : a • q ≤ S.L q p) (u : S.L q p ≤ b • q) :
    -(((1/2:ℝ)^n*(b-a)) • (g+h)) ≤ err S p q ∧
      err S p q ≤ ((1/2:ℝ)^n*(b-a)) • (g+h) := by
  induction n generalizing q g h a b with
  | zero => simpa only [pow_zero,one_mul] using H.errBound hp hq cg ch ha hab hb l u
  | succ n ih =>
    rcases hab.eq_or_lt with rfl|lt
    · simpa only [sub_self,mul_zero,zero_smul] using H.errBound hp hq cg ch ha le_rfl hb l u
    let t := (a+b)/2
    have at' : a < t := by unfold t; linarith
    have tb : t < b := by unfold t; linarith
    have t0 := ha.trans_lt at'
    have t1 := tb.trans_le hb
    obtain ⟨f,hf,fq,fl,eu,c⟩ := H.band (S.EL hq.1 hp.1) hq (S.left hq.1 hp.1) t0 t1.le
    let e := q-f
    have he : S.Sharp e := minus hq hf fq
    have eq : e ≤ q := sub_le_self _ hf.1.1
    have ec : e ≤ U-f := sub_le_sub_right hq.1.2 _
    have split := cutDown hq hf fq (S.EL hq.1 hp.1) (S.left hq.1 hp.1) c
    rw [S.nest hq hf fq,S.nest hq he eq] at split
    rw [S.nest hq hf fq] at fl
    have j := S.mono he.1 eu
    rw [S.nest (S.co hf) he ec,S.nest hq he eq,map_smul,(S.fixes (S.co hf) he.1 ec).2] at j
    obtain ⟨g₁,cg₁⟩ := H.cover (S.EL hp.1 hf.1)
    obtain ⟨g₂,cg₂⟩ := H.cover (S.EL hp.1 he.1)
    obtain ⟨h₁,ch₁⟩ := H.cover (S.EL (S.co hp).1 hf.1)
    obtain ⟨h₂,ch₂⟩ := H.cover (S.EL (S.co hp).1 he.1)
    have gg := H.separate hp hq hf fq t0 t1.le fl split cg₁ cg₂
    have ee : q-e = f := sub_sub_cancel _ _
    have sp : S.L q (U-p) = S.L e (U-p) + S.L (q-e) (U-p) := by
      rw [ee,map_sub,map_sub,map_sub,S.unit hq.1,S.unit he.1,S.unit hf.1,split]
      unfold e
      abel
    have rev : (1-t) • e ≤ S.L e (U-p) := by
      rw [map_sub,S.unit he.1,sub_smul,one_smul]
      exact sub_le_sub_left j _
    have hh := H.separate (S.co hp) hq he eq (sub_pos.mpr t1) (sub_le_self _ t0.le) rev sp
      ch₂ (k := h₁) (by rw [ee]; exact ch₁)
    have fit : g₁+h₁+(g₂+h₂) ≤ g+h := by
      rw [add_add_add_comm]
      exact add_le_add
        (sum_of_le cg₁.1 cg₂.1 cg.1 (smaller hp hq hf fq cg cg₁) (smaller hp hq he eq cg cg₂) gg)
        (sum_of_le ch₁.1 ch₂.1 ch.1 (smaller (S.co hp) hq hf fq ch ch₁) (smaller (S.co hp) hq he eq ch ch₂)
          (by rwa [add_comm]))
    have i₁ := ih hf cg₁ ch₁ t0.le tb.le hb fl (restrict hq hf fq l u).2
    have i₂ := ih he cg₂ ch₂ ha at'.le t1.le (restrict hq he eq l u).1 j
    let w := (1/2:ℝ)^(n+1)*(b-a)
    have m : 0 ≤ w := mul_nonneg (by positivity) (sub_nonneg.mpr lt.le)
    rw [show (1/2:ℝ)^n*(b-t) = w by unfold w t; rw [pow_succ]; ring] at i₁
    rw [show (1/2:ℝ)^n*(t-a) = w by unfold w t; rw [pow_succ]; ring] at i₂
    have bnd := smul_le_smul_of_nonneg_left fit m
    rw [smul_add w (g₁+h₁)] at bnd
    rw [addErr hp hq hf fq split cg₁ cg₂ gg]
    refine ⟨?_,(add_le_add i₁.2 i₂.2).trans bnd⟩
    apply (neg_le_neg bnd).trans
    rw [neg_add]
    exact add_le_add i₁.1 i₂.1

theorem identity : Identity S.Sharp S.L := by
  intro p q hp hq
  obtain ⟨g,cg⟩ := H.cover (S.EL hp.1 hq.1)
  obtain ⟨h,ch⟩ := H.cover (S.EL (S.co hp).1 hq.1)
  have u := (total hp hq cg ch).1.1.2
  have z : ‖err S p q‖ ≤ 0 := by
    by_contra! bad
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one bad (by norm_num : (1/2:ℝ) < 1)
    obtain ⟨l,r⟩ := H.mesh n hp hq cg ch (le_refl (0:ℝ)) zero_le_one (le_refl 1)
      (by rw [zero_smul]; exact S.pos hq.1 hp.1.1) (by rw [one_smul]; exact S.left hq.1 hp.1)
    rw [sub_zero,mul_one] at l r
    have m := smul_le_smul_of_nonneg_left u (by positivity : 0 ≤ (1/2:ℝ)^n)
    exact hn.not_ge ((S.order_norm _ _ (by positivity : 0 ≤ (1/2:ℝ)^n)).mpr
      ⟨(neg_le_neg m).trans l,r.trans m⟩)
  have v := norm_le_zero_iff.mp z
  rw [map_sub,map_sub,S.unit (S.co hp).1,S.unit (S.co hq).1]
  apply sub_eq_zero.mp
  exact (show _ = err S p q by unfold err; abel).trans v
end Facts

theorem compression_identity (S : Setting V) (N₀ : S.N) {p q : V}
    (hp : S.Sharp p) (hq : S.Sharp q) :
    S.sp p q + S.sp (U-p) (U-q) = S.sp q p + S.sp (U-q) (U-p) := by
  rw [← S.onE hp.1 hq.1,← S.onE hq.1 hp.1,← S.onE (S.co hp).1 (S.co hq).1,
    ← S.onE (S.co hq).1 (S.co hp).1]
  exact Facts.identity (S := S.toBase) ⟨S.SC,S.CC,N₀⟩ p q hp hq

theorem binary_iff_N (S : Setting V) : S.Binary ↔ S.N :=
  ⟨S.binary_implies_N, fun n => Facts.binary (S := S.toBase) ⟨S.SC,S.CC,n⟩⟩

/-- Identification with the entirely effect-level norm test. -/
theorem sharp_norm_iff (S : Base V) :
    S.N ↔ ∀ p q, E p → E q → S.sp p p = p → S.sp q q = q → ‖S.sp p q‖ = ‖S.sp q p‖ := by
  constructor
  · intro n p q hp hq pp qq
    rw [← S.onE hp hq, ← S.onE hq hp]
    exact n ⟨hp,(S.onE hp hp).trans pp⟩ ⟨hq,(S.onE hq hq).trans qq⟩
  · intro h p q hp hq
    rw [S.onE hp.1 hq.1,S.onE hq.1 hp.1]
    exact h p q hp.1 hq.1 (S.alt hp).2 (S.alt hq).2

/-- The effect-level conclusion of L10a, including both endpoints. -/
theorem scalar_central (S : Setting V) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (b : V) (hb : E b) :
    S.sp (t • U) b = t • b ∧ S.sp b (t • U) = t • b ∧
    ∀ c, E c → S.sp (t • b) c = t • S.sp b c := by
  have he : E (t • U) := OrderUnitSpace.isEffect_smul_unit ht.1 ht.2
  have central : S.Central t := by
    rcases ht.1.eq_or_lt with e|h
    · rw [← e]
      intro x hx
      unfold Base.Comm
      rw [zero_smul]
      exact (map_zero (S.L x)).trans (S.rules.S4 hx OrderUnitSpace.isEffect_zero (map_zero _)).symm
    · exact S.realCentral S.CC h ht.2
  rw [← S.onE he hb,← S.onE hb he,S.scalar central,map_smul,S.unit hb]
  refine ⟨rfl,rfl,fun c hc => ?_⟩
  have j := S.comp he hb (Eq.symm (central hb)) c
  rw [S.scalar central,S.scalar central] at j
  rw [← S.onE (OrderUnitSpace.isEffect_smul ht.1 ht.2 hb) hc,← S.onE hb hc,j]


end RedC

noncomputable section
namespace RedC
attribute [local instance] ordered scaled
variable {V : Type uOct} [OrderUnitSpace V]
local notation "U" => orderUnit V
local notation "E" => orderEffect
namespace Redundant

/-- The order-norm law gives the Archimedean property. -/
lemma arch (on : OrderNorm V) {x : V} (h : ∀ ε : ℝ, 0 < ε → -(ε • U) ≤ x) : 0 ≤ x := by
  obtain ⟨r,hr,hu⟩ := OrderUnitSpace.archimedean x
  have n : ‖x - (r/2) • U‖ ≤ r/2 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    refine (on _ _ (by positivity)).mpr ⟨?_,?_⟩
    · rw [← sub_nonneg]
      have id : x - (r/2) • U - -((r/2+ε) • U) = x - -(ε • U) := by module
      rw [id]
      exact sub_nonneg.mpr (h ε hε)
    · rw [← sub_nonneg]
      have id : (r/2+ε) • U - (x - (r/2) • U) = (r • U - x) + ε • U := by module
      rw [id]
      exact add_nonneg (sub_nonneg.mpr hu) (smul_nonneg hε.le OrderUnitSpace.ousUnit_nonneg)
  have k := ((on _ _ (by positivity)).mp n).1
  have id : x = (x - (r/2) • U) - -((r/2) • U) := by module
  rw [id]
  exact sub_nonneg.mpr k

theorem closed_of (on : OrderNorm V) : IsClosed {x : V | 0 ≤ x} := by
  refine isClosed_of_closure_subset fun x hx => arch on fun ε hε => ?_
  obtain ⟨y,hy,d⟩ := Metric.mem_closure_iff.mp hx ε hε
  rw [dist_eq_norm] at d
  exact ((on (x-y) ε hε.le).mp d.le).1.trans (sub_le_self x hy)

lemma toEff {C : ℝ} (hC : 0 < C) {v : V} (h1 : -(C • U) ≤ v) (h2 : v ≤ C • U) :
    E ((2*C)⁻¹ • (v + C • U)) := by
  have p : (0:ℝ) < 2*C := by positivity
  refine ⟨smul_nonneg (inv_pos.mpr p).le ?_,?_⟩
  · have id : v + C • U = v - -(C • U) := by module
    rw [id]
    exact sub_nonneg.mpr h1
  · have k : v + C • U ≤ (2*C) • U := by
      rw [← sub_nonneg]
      have id : (2*C) • U - (v + C • U) = C • U - v := by module
      rw [id]
      exact sub_nonneg.mpr h2
    simpa only [inv_smul_smul₀ p.ne'] using smul_le_smul_of_nonneg_left k (inv_pos.mpr p).le

lemma ctrl (on : OrderNorm V) (sc : SupportC.SeqComplete U) (x : ℕ → V) {R : ℝ} (hR : 0 ≤ R)
    (lo : ∀ n, -(R • U) ≤ x n) (hi : ∀ n, x n ≤ R • U)
    (b : ∀ n m, n ≤ m → -((2:ℝ)⁻¹^n • U) ≤ x m - x n ∧ x m - x n ≤ (2:ℝ)⁻¹^n • U) :
    ∃ l, Tendsto x atTop (𝓝 l) := by
  have e0 : ∀ n : ℕ, (0:ℝ) < 2⁻¹^n := fun n => by positivity
  have e1 : ∀ n : ℕ, (2:ℝ)⁻¹^n ≤ 1 := fun n => pow_le_one₀ (by norm_num) (by norm_num)
  have un : (0:V) ≤ U := OrderUnitSpace.ousUnit_nonneg
  have hC : (0:ℝ) < R+2 := by linarith
  have p : (0:ℝ) < 2*(R+2) := by positivity
  have ylo : ∀ n, -((R+2) • U) ≤ x n - (2*(2:ℝ)⁻¹^n) • U := fun n => by
    rw [← sub_nonneg]
    have id : x n - (2*(2:ℝ)⁻¹^n) • U - -((R+2) • U) =
        (x n - -(R • U)) + (2*(1 - (2:ℝ)⁻¹^n)) • U := by module
    rw [id]
    exact add_nonneg (sub_nonneg.mpr (lo n)) (smul_nonneg (by linarith [e1 n]) un)
  have zhi : ∀ n, x n + (2*(2:ℝ)⁻¹^n) • U ≤ (R+2) • U := fun n => by
    rw [← sub_nonneg]
    have id : (R+2) • U - (x n + (2*(2:ℝ)⁻¹^n) • U) =
        (R • U - x n) + (2*(1 - (2:ℝ)⁻¹^n)) • U := by module
    rw [id]
    exact add_nonneg (sub_nonneg.mpr (hi n)) (smul_nonneg (by linarith [e1 n]) un)
  have yz : ∀ n m, x n - (2*(2:ℝ)⁻¹^n) • U ≤ x m + (2*(2:ℝ)⁻¹^m) • U := fun n m => by
    rw [← sub_nonneg]
    rcases le_total n m with h | h
    · have id : x m + (2*(2:ℝ)⁻¹^m) • U - (x n - (2*(2:ℝ)⁻¹^n) • U) =
          (x m - x n - -((2:ℝ)⁻¹^n • U)) + ((2:ℝ)⁻¹^n + 2*(2:ℝ)⁻¹^m) • U := by module
      rw [id]
      exact add_nonneg (sub_nonneg.mpr (b n m h).1) (smul_nonneg (by linarith [e0 n,e0 m]) un)
    · have id : x m + (2*(2:ℝ)⁻¹^m) • U - (x n - (2*(2:ℝ)⁻¹^n) • U) =
          ((2:ℝ)⁻¹^m • U - (x n - x m)) + ((2:ℝ)⁻¹^m + 2*(2:ℝ)⁻¹^n) • U := by module
      rw [id]
      exact add_nonneg (sub_nonneg.mpr (b m n h).2) (smul_nonneg (by linarith [e0 n,e0 m]) un)
  have ymono : ∀ n, x n - (2*(2:ℝ)⁻¹^n) • U ≤ x (n+1) - (2*(2:ℝ)⁻¹^(n+1)) • U := fun n => by
    rw [← sub_nonneg]
    have id : x (n+1) - (2*(2:ℝ)⁻¹^(n+1)) • U - (x n - (2*(2:ℝ)⁻¹^n) • U) =
        x (n+1) - x n - -((2:ℝ)⁻¹^n • U) := by
      rw [pow_succ]
      module
    rw [id]
    exact sub_nonneg.mpr (b n (n+1) (Nat.le_succ n)).1
  obtain ⟨s,hs,hub,least⟩ := sc (fun n => (2*(R+2))⁻¹ • (x n - (2*(2:ℝ)⁻¹^n) • U + (R+2) • U))
    (fun n => toEff hC (ylo n) ((yz n n).trans (zhi n)))
    (fun n => smul_le_smul_of_nonneg_left (add_le_add_left (ymono n) _) (inv_pos.mpr p).le)
  have low : ∀ n, x n - (2*(2:ℝ)⁻¹^n) • U ≤ (2*(R+2)) • s - (R+2) • U := fun n => by
    have k := smul_le_smul_of_nonneg_left (hub n) p.le
    have k' : x n - (2*(2:ℝ)⁻¹^n) • U + (R+2) • U ≤ (2*(R+2)) • s := by
      simpa only [smul_inv_smul₀ p.ne'] using k
    exact le_sub_iff_add_le.mpr k'
  have high : ∀ m, (2*(R+2)) • s - (R+2) • U ≤ x m + (2*(2:ℝ)⁻¹^m) • U := fun m => by
    have g := least _ (toEff hC ((ylo m).trans (yz m m)) (zhi m)) (fun n =>
      smul_le_smul_of_nonneg_left (add_le_add_left (yz n m) _) (inv_pos.mpr p).le)
    have k := smul_le_smul_of_nonneg_left g p.le
    have k' : (2*(R+2)) • s ≤ x m + (2*(2:ℝ)⁻¹^m) • U + (R+2) • U := by
      simpa only [smul_inv_smul₀ p.ne'] using k
    exact sub_le_iff_le_add.mpr k'
  refine ⟨(2*(R+2)) • s - (R+2) • U,?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have t : Tendsto (fun n : ℕ => 2*(2:ℝ)⁻¹^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)).const_mul 2
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) t
  refine (on _ _ (by positivity)).mpr ⟨?_,?_⟩
  · rw [← sub_nonneg]
    have id : x n - ((2*(R+2)) • s - (R+2) • U) - -((2*(2:ℝ)⁻¹^n) • U) =
        x n + (2*(2:ℝ)⁻¹^n) • U - ((2*(R+2)) • s - (R+2) • U) := by module
    rw [id]
    exact sub_nonneg.mpr (high n)
  · rw [← sub_nonneg]
    have id : (2*(2:ℝ)⁻¹^n) • U - (x n - ((2*(R+2)) • s - (R+2) • U)) =
        (2*(R+2)) • s - (R+2) • U - (x n - (2*(2:ℝ)⁻¹^n) • U) := by module
    rw [id]
    exact sub_nonneg.mpr (low n)

theorem complete_of (on : OrderNorm V) (sc : SupportC.SeqComplete U) : CompleteSpace V := by
  refine Metric.complete_of_convergent_controlled_sequences (fun n => (2:ℝ)⁻¹^n)
    (fun n => by positivity) fun x hx => ?_
  have b : ∀ n m, n ≤ m → -((2:ℝ)⁻¹^n • U) ≤ x m - x n ∧ x m - x n ≤ (2:ℝ)⁻¹^n • U :=
    fun n m h => by
      have d : dist (x m) (x n) < (2:ℝ)⁻¹^n := hx n m n h le_rfl
      rw [dist_eq_norm] at d
      exact (on _ _ (by positivity)).mp d.le
  have h0 : ∀ n, -U ≤ x n - x 0 ∧ x n - x 0 ≤ U := fun n => by
    have k := b 0 n (Nat.zero_le n)
    rw [pow_zero,one_smul] at k
    exact k
  have a0 := (on (x 0) _ (norm_nonneg _)).mp le_rfl
  refine ctrl on sc x (R := ‖x 0‖+1) (by positivity) (fun n => ?_) (fun n => ?_) b
  · rw [← sub_nonneg]
    have id : x n - -((‖x 0‖+1) • U) = (x 0 - -(‖x 0‖ • U)) + ((x n - x 0) - -U) := by module
    rw [id]
    exact add_nonneg (sub_nonneg.mpr a0.1) (sub_nonneg.mpr (h0 n).1)
  · rw [← sub_nonneg]
    have id : (‖x 0‖+1) • U - x n = (‖x 0‖ • U - x 0) + (U - (x n - x 0)) := by module
    rw [id]
    exact add_nonneg (sub_nonneg.mpr a0.2) (sub_nonneg.mpr (h0 n).2)

end Redundant
end RedC
end

namespace RedC
open Sequential Sequential.Reconstruction
variable {V : Type uOct} [OrderUnitSpace V]

/-- Build the theorem's input from the product, the order norm, SC and CC. -/
def Setting.ofRules (P : FiveProduct V) (on : OrderNorm V)
    (sc : SupportC.SeqComplete (orderUnit V))
    (cc : ∀ (f : ℕ → V) (x a : V), (∀ i, orderEffect (f i)) →
      (∀ i, f i ≤ f (i+1)) → IntervalSup f x → orderEffect a →
      (∀ i, P.sp a (f i) = P.sp (f i) a) → P.sp a x = P.sp x a) : Setting V :=
  { toFiveProduct := P, order_norm := on, SC := sc, CC := cc,
    cone_closed := Redundant.closed_of on, complete := Redundant.complete_of on sc }

end RedC
