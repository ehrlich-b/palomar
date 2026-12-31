/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Tactic.Module
public import SequentialJordan.Product.SharpComplement

/-!
# If norm symmetry fails, two selected sharp effects have a gap

Suppose `‖p ∘ q‖ ≠ ‖q ∘ p‖` for some sharp `p` and `q`. Then in a corner of the space there are sharp
effects `e` and `f` and numbers `l < t` with `t • e ≤ L e f` and `L f e ≤ l • f`, and both are *selected*:
every sharp effect below `e` is `L z e` for exactly one central sharp `z`, and so for `f` and the two
complements (`halfA`).

The definitions at the top repeat those of `SequentialJordan.Product.Setting` in the namespace `StepA`.
`SequentialJordan.Jordan.Main` converts one into the other.
-/

@[expose] public section

universe uOct
namespace SupportA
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
end SupportA

noncomputable section
open Filter Topology Sequential Sequential.Reconstruction
namespace StepA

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
  SC : SupportA.SeqComplete (orderUnit V)
  CC : ∀ (f : ℕ → V) (x a : V), (∀ i, orderEffect (f i)) →
    (∀ i, f i ≤ f (i+1)) → IntervalSup f x → orderEffect a →
    (∀ i, sp a (f i) = sp (f i) a) → sp a x = sp x a

namespace Base
variable (S : Base V) {a b c p q x y z d : V} {s t : ℝ}

def L (a : V) : V →ₗ[ℝ] V := by
  classical
  exact if h : E a then (left_map S.order_norm S.toBareProduct a h).choose else 0

def Sharp (p : V) := E p ∧ S.L p p = p
def N := ∀ ⦃p q : V⦄, S.Sharp p → S.Sharp q → ‖S.L p q‖ = ‖S.L q p‖
end Base
def Base.Central (S : Base V) (z : V) : Prop := S.Sharp z ∧ ∀ x, S.L z x + S.L (U - z) x = x
def Base.Selected (S : Base V) (p : V) : Prop := S.Sharp p ∧ (∀ d, S.Sharp d → d ≤ p → ∃! z, S.Central z ∧ S.L z p = d) ∧ (∀ d, S.Sharp d → d ≤ U - p → ∃! z, S.Central z ∧ S.L z (U - p) = d)
def Base.NoGap (S : Base V) : Prop := ∀ (e f : V) (a l : ℝ), S.Selected e → S.Selected f → a • e ≤ S.L e f → S.L f e ≤ l • f → a ≤ l
namespace Base
variable (S : Base V) {a b c p q x y z d : V} {s t : ℝ}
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

lemma rules : SupportA.Rules U (fun x y => S.L x y) where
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
    have he : E (U-b) := SupportA.compl hb
    exact (S.onE ha he).trans ((S.S6_compl _ _ ha hb
      ((S.onE ha hb).symm.trans (h.trans (S.onE hb ha)))).trans (S.onE he ha).symm)

def Comm (a b : V) := S.L a b = S.L b a

lemma alt (hp : S.Sharp p) : S.toBareProduct.IsSharp p :=
  ⟨hp.1,(S.onE hp.1 hp.1).symm.trans hp.2⟩
lemma co (hp : S.Sharp p) : S.Sharp (U-p) :=
  ⟨SupportA.compl hp.1,S.rules.sharpCompl hp.1 hp.2⟩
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

def ScalarCentral (r : ℝ) := ∀ ⦃x : V⦄, E x → S.Comm x (r • U)

lemma fraction (m n : ℕ) (hn : 0 < (n : ℝ)) (hm : (m:ℝ)/n ≤ 1) :
    S.ScalarCentral ((m:ℝ)/n) := by
  have hi : (n:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ n by exact_mod_cast hn))
  have he {a : V} (ha : E a) : E ((n:ℝ)⁻¹ • a) := OrderUnitSpace.isEffect_smul (by positivity) hi ha
  have self {a : V} (ha : E a) : S.Comm ((n:ℝ)⁻¹ • a) a := by
    have h : n • ((n:ℝ)⁻¹ • a) = a := by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hn.ne']
    simpa only [h] using S.copies (he ha) (he ha) rfl n (h.symm ▸ ha)
  intro x hx
  have hc := S.rules.S6c (he (SupportA.compl hx)) (SupportA.compl hx) (self (SupportA.compl hx))
  rw [sub_sub_cancel] at hc
  have e : (n:ℝ)⁻¹ • x + (n:ℝ)⁻¹ • (U-x) = (n:ℝ)⁻¹ • U := by rw [← smul_add,add_sub_cancel]
  have k := S.addComm hx (he hx) (he (SupportA.compl hx)) (e.symm ▸ he OrderUnitSpace.isEffect_unit)
    (Eq.symm (self hx)) hc.symm
  rw [e] at k
  have r : m • ((n:ℝ)⁻¹ • U) = ((m:ℝ)/n) • U := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, div_eq_mul_inv]
  simpa only [r] using S.copies hx (he OrderUnitSpace.isEffect_unit) k m
    (r.symm ▸ (show E (((m:ℝ)/n) • U) from OrderUnitSpace.isEffect_smul_unit (by positivity) hm))

lemma realCentral (cc : ∀ (f : ℕ → V) (x a : V), (∀ i, E (f i)) →
    (∀ i, f i ≤ f (i+1)) → IntervalSup f x → E a →
    (∀ i, S.sp a (f i) = S.sp (f i) a) → S.sp a x = S.sp x a)
    (ht : 0 < t) (ht' : t ≤ 1) : S.ScalarCentral t := by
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

lemma scalar (hc : S.ScalarCentral t) (x : V) : S.L (t • U) x = t • x := by
  refine extE (A := S.L _) (B := t • LinearMap.id) (fun y hy => ?_) x
  change S.L (t • U) y = t • y
  rw [← show S.L y (t • U) = _ from hc hy,map_smul,S.unit hy]

def axis (p : V) (a : ℝ) := p + a • (U-p)
def T (p : V) (s : ℝ) := s • S.L (axis p s⁻¹)
def R (p : V) (s : ℝ) := S.L (axis (U-p) s⁻¹)

omit S in
lemma axisE (hp : E p) (hs : 1 ≤ s) : E (axis p s⁻¹) := by
  have hi : 0 ≤ s⁻¹ := by positivity
  exact ⟨add_nonneg hp.1 (smul_nonneg hi (SupportA.compl hp).1),
    (add_le_add_right (OrderUnitSpace.smul_le_smul_of_le_of_nonneg (inv_le_one_of_one_le₀ hs)
      (SupportA.compl hp).1) p).trans_eq (by rw [one_smul,add_sub_cancel])⟩

lemma axisP (hp : S.Sharp p) (hs : 1 ≤ s) :
    S.L p (axis p s⁻¹) = p ∧ S.L (axis p s⁻¹) p = p := by
  have h : S.L p (axis p s⁻¹) = p := by
    rw [axis,map_add,map_smul,map_sub,hp.2,S.unit hp.1,sub_self,smul_zero,add_zero]
  have he := axisE hp.1 hs
  have h0 : S.L p (U-axis p s⁻¹) = 0 := by rw [map_sub,h,S.unit hp.1,sub_self]
  have k := S.rules.S6c hp.1 (SupportA.compl he) (h0.trans (S.rules.S4 hp.1 (SupportA.compl he) h0).symm)
  rw [sub_sub_cancel] at k
  exact ⟨h,k.symm.trans h⟩

lemma axes (hp : S.Sharp p) (hs : 1 ≤ s) :
    S.L (axis p s⁻¹) (axis (U-p) s⁻¹) = s⁻¹ • U := by
  rw [(show axis (U-p) s⁻¹ = U-p + s⁻¹ • (U-(U-p)) from rfl),sub_sub_cancel,map_add,map_sub,map_smul,S.unit (axisE hp.1 hs),(S.axisP hp hs).2]
  unfold axis
  module

lemma invert (hp : S.Sharp p) (hs : 1 ≤ s) (hc : S.ScalarCentral s⁻¹) (x : V) :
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
/- A bounded face needs no general sequence hypothesis. -/
open SupportA.Rules in
lemma uniformSupport (hz : E z) (ht : 1 ≤ t)
    (hu : ∀ v, E v → Below v z → v ≤ t • z) :
    ∃ f, S.Sharp f ∧ z ≤ f ∧ f ≤ t • z := by
  let := S.complete
  let b := U-z
  let g := powers (fun a x => S.L a x) b
  let f (n : ℕ) := U - g n
  let d (n : ℕ) := S.L z (g n)
  have hb : E b := SupportA.compl hz
  have hg (n) : E (g n) := S.rules.powEff hb n
  have he (n) : E (f n) := SupportA.compl (hg n)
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
    refine ⟨SupportA.compl ew,S.rules.sharpInf hb (SupportA.compl ew) (fun n => ?_) (fun v _ h => ?_)⟩
    · simpa only [f,sub_sub_cancel] using sub_le_sub_left (lower n) U
    · exact le_sub_comm.mp (S.rightLimit hw (Eventually.of_forall fun n => sub_le_sub_left (h n) U))
  have h := S.co hk
  rw [sub_sub_cancel] at h
  exact ⟨w,h,f0 ▸ lower 0,S.rightLimit hw (Eventually.of_forall bound)⟩

lemma back (hp : S.Sharp p) (hq : S.Sharp q) (hs : 1 ≤ s) (hc : S.ScalarCentral s⁻¹) :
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

lemma forward (hp : S.Sharp p) (hq : S.Sharp q) (hs : 1 ≤ s) (hc : S.ScalarCentral s⁻¹) :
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
  have e : E (U-a+b) := ⟨add_nonneg (SupportA.compl ha).1 hb.1,
    (add_le_add_right h (U-a)).trans_eq (sub_add_cancel _ _)⟩
  have k := S.rules.S6c hx e (S.addComm hx (SupportA.compl ha) hb e (S.rules.S6c hx ha h₁) h₂)
  rwa [show U-(U-a+b) = a-b by abel] at k

def matchPart (a b : V) : ℕ → V
  | 0 => 0
  | n+1 => let w := matchPart a b n
           w + S.L (a-w) (b-w)

lemma signSplit (sc : SupportA.SeqComplete U) (cc : S.ClosedComm)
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

open SupportA.Rules in
lemma supportSplit (sc : SupportA.SeqComplete U) (cc : S.ClosedComm)
    (hx : E x) (hy : E y) (h : S.L x y = 0) :
    ∃ d, S.Sharp d ∧ x ≤ d ∧ S.L d y = 0 ∧ (∀ r, S.Sharp r → x ≤ r → d ≤ r) ∧
      ∀ z, E z → S.Comm z x → S.Comm z d := by
  let b := U-x
  let g := powers (fun a v => S.L a v) b
  have hb : E b := SupportA.compl hx
  have hg (i) : E (g i) := S.rules.powEff hb i
  have hd (i) : g (i+1) ≤ g i :=
    (le_add_of_nonneg_right (S.EL (SupportA.compl hb) (hg i)).1).trans_eq (S.rules.dropEq hb i)
  obtain ⟨p,hp,lo,gl⟩ := SupportA.infs sc g hg hd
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
        have m := gl (U-v) (SupportA.compl hv) (fun i => sub_le_comm.mp (h i))
        simpa only [sub_sub_cancel] using sub_le_sub_left m U⟩
    exact S.commSup cc (fun i => SupportA.compl (hg i)) (fun i => sub_le_sub_left (hd i) U) hs hz
      (fun i => S.rules.S6c hz (hg i) (S.rules.commutePow hz hb (S.rules.S6c hz hx k) i))

end Base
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

end Base
structure Data (S : Base V) : Prop where
  sc : SupportA.SeqComplete (orderUnit V)
  cc : S.ClosedComm
namespace Data
open Base
variable {S : Base V} (H : Data S)
variable {p q a b x y : V} {s t : ℝ}
include H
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
end Data
end StepA
end
noncomputable section
open Filter Topology Sequential Sequential.Reconstruction
namespace StepA
attribute [local instance] ordered scaled
variable {V : Type uOct} [OrderUnitSpace V]
local notation "U" => orderUnit V
local notation "E" => orderEffect
open Base
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
/- The range of a sharp compression, with the inherited norm and order. -/
variable {S : Base V} {p q a b x y : V}

lemma Base.cont (ha : E a) : Continuous (S.L a) := by
  refine ((S.L a).mkContinuous 1 ?_).continuous
  intro v
  rw [one_mul]
  obtain ⟨l,r⟩ := (S.order_norm v _ (norm_nonneg v)).mp le_rfl
  have h := smul_le_smul_of_nonneg_left ha.2 (norm_nonneg v)
  apply (S.order_norm _ _ (norm_nonneg v)).mpr
  have i := S.mono ha l
  have j := S.mono ha r
  rw [map_neg,map_smul,S.unit ha] at i
  rw [map_smul,S.unit ha] at j
  exact ⟨(neg_le_neg h).trans i,j.trans h⟩

namespace Corner
def space (hp : S.Sharp p) : Submodule ℝ V where
  carrier := {x | S.L p x = x}
  zero_mem' := map_zero _
  add_mem' := fun {x y} hx hy => (map_add _ x y).trans (congrArg₂ (·+·) hx hy)
  smul_mem' := fun t x hx => (map_smul _ t x).trans (congrArg (t • ·) hx)

variable (hp : S.Sharp p)
abbrev W := ↥(space hp)

instance ous : OrderUnitSpace (W hp) where
  ousUnit := ⟨p,hp.2⟩
  add_le_add_left := fun a b h c => OrderUnitSpace.add_le_add_left (a : V) b h c
  smul_nonneg_mono := fun r hr {a b} h => OrderUnitSpace.smul_nonneg_mono r hr (a := (a : V)) (b := b) h
  ousUnit_nonneg := hp.1.1
  archimedean := by
    intro x
    obtain ⟨r,hr,h⟩ := OrderUnitSpace.archimedean (x : V)
    have k := S.mono hp.1 h
    rw [show S.L p (x : V) = _ from x.property,map_smul,S.unit hp.1] at k
    exact ⟨r,hr,k⟩

lemma eff {v : W hp} (hv : E v) : E (v : V) := ⟨hv.1, (show (v : V) ≤ p from hv.2).trans hp.1.2⟩

def product (x y : W hp) : W hp :=
  ⟨S.L p (S.L x y), S.nest hp hp le_rfl _⟩

lemma val {x y : W hp} (hx : E x) (hy : E y) : (product hp x y : V) = S.L x y :=
  (S.fixes hp (S.EL (eff hp hx) (eff hp hy)) ((S.left (eff hp hx) (eff hp hy)).trans hx.2)).1

lemma eq {x y : W hp} (hx : E x) (hy : E y) :
    product hp x y = product hp y x ↔ S.Comm x y := by
  rw [← Subtype.coe_inj,val hp hx hy,val hp hy hx]
  rfl

lemma closed {x y : W hp} (hx : E x) (hy : E y) : E (product hp x y) := by
  change 0 ≤ (product hp x y : V) ∧ (product hp x y : V) ≤ p
  rw [val hp hx hy]
  exact ⟨S.pos (eff hp hx) (eff hp hy).1,(S.left (eff hp hx) (eff hp hy)).trans hx.2⟩

lemma complete : CompleteSpace (W hp) := by
  let := S.complete
  have h : IsClosed (space hp : Set V) := isClosed_eq (Base.cont (S := S) hp.1) continuous_id
  exact h.completeSpace_coe

lemma orderNorm : OrderNorm (W hp) := by
  intro x r hr
  change ‖(x : V)‖ ≤ r ↔ -(r • p) ≤ (x : V) ∧ (x : V) ≤ r • p
  rw [S.order_norm _ _ hr]
  constructor
  · rintro ⟨l,h⟩
    have i := S.mono hp.1 l
    have j := S.mono hp.1 h
    rw [map_neg,map_smul,S.unit hp.1, show S.L p (x : V) = _ from x.property] at i
    rw [map_smul,S.unit hp.1, show S.L p (x : V) = _ from x.property] at j
    exact ⟨i,j⟩
  · have k := smul_le_smul_of_nonneg_left hp.1.2 hr
    exact fun h => ⟨(neg_le_neg k).trans h.1,h.2.trans k⟩

lemma sup (H : Data S) (f : ℕ → W hp) (he : ∀ i, E (f i)) (hi : ∀ i, f i ≤ f (i+1)) :
    ∃ x, IntervalSup f x ∧ IntervalSup (fun i => (f i : V)) (x : V) := by
  obtain ⟨x,hx,l,m⟩ := H.sc (fun i => (f i : V)) (fun i => eff hp (he i)) hi
  have k := m _ hp.1 (fun i => (he i).2)
  exact ⟨⟨x,(S.fixes hp hx k).1⟩,⟨⟨hx.1,k⟩,l,fun y hy => m _ (eff hp hy)⟩,hx,l,m⟩

def setting (H : Data S) : Setting (W hp) where
  complete := complete hp
  cone_closed := S.cone_closed.preimage (continuous_subtypeVal (p := fun x => x ∈ space hp))
  order_norm := orderNorm hp
  sp := product hp
  closed := fun _ _ => closed hp
  S1 := by
    intro x y z hx hy hz hs
    apply Subtype.ext
    rw [val hp hx hs,Submodule.coe_add,Submodule.coe_add,val hp hx hy,val hp hx hz,map_add]
  S3 := by
    intro x hx
    exact Subtype.ext ((val hp OrderUnitSpace.isEffect_unit hx).trans x.property)
  S4 := by
    intro x y hx hy h
    rw [← Subtype.coe_inj,val hp hx hy,Submodule.coe_zero] at h
    exact Subtype.ext ((val hp hy hx).trans (S.rules.S4 (eff hp hx) (eff hp hy) h))
  S5 := by
    intro x y z hx hy hz h
    apply Subtype.ext
    rw [val hp hx (closed hp hy hz),val hp (closed hp hx hy) hz,val hp hy hz,val hp hx hy]
    exact S.rules.S5 (eff hp hx) (eff hp hy) (eff hp hz) ((eq hp hx hy).mp h)
  S6_compl := by
    intro x y hx hy h
    apply (eq hp hx (SupportA.compl hy)).mpr
    have k := S.fixes hp (eff hp hx) hx.2
    exact S.commSub (eff hp hx) hp.1 (eff hp hy) hy.2 (k.2.trans k.1.symm) ((eq hp hx hy).mp h)
  S6_sum := by
    intro x y z hx hy hz hs h k
    exact (eq hp hx hs).mpr (S.addComm (eff hp hx) (eff hp hy) (eff hp hz) (eff hp hs)
      ((eq hp hx hy).mp h) ((eq hp hx hz).mp k))
  SC := by
    intro f he hi
    obtain ⟨x,hx,_⟩ := sup hp H f he hi
    exact ⟨x,hx⟩
  CC := by
    intro f x a he hi hs ha h
    obtain ⟨y,hy,k⟩ := sup hp H f he hi
    have e := le_antisymm (hs.2.2 _ hy.1 hy.2.1) (hy.2.2 _ hs.1 hs.2.1)
    subst y
    exact (eq hp ha hs.1).mpr (S.commSup H.cc (fun i => eff hp (he i)) hi k (eff hp ha)
      (fun i => (eq hp ha (he i)).mp (h i)))

lemma map (H : Data S) {x y : W hp} (hx : E x) (hy : E y) :
    ((setting hp H).L x y : V) = S.L x y := by
  rw [(setting hp H).onE hx hy]
  exact val hp hx hy

lemma sharp (H : Data S) {x : W hp} : (setting hp H).Sharp x ↔ S.Sharp x := by
  constructor
  · rintro ⟨hx,k⟩
    exact ⟨eff hp hx,(map hp H hx hx).symm.trans (congrArg Subtype.val k)⟩
  · intro hx
    have he : E x := ⟨hx.1.1,(show (x : V) = S.L p x from Eq.symm x.property).trans_le (S.left hp.1 hx.1)⟩
    exact ⟨he,Subtype.ext ((map hp H he he).trans hx.2)⟩
end Corner
end StepA
end
noncomputable section
open Filter Topology Sequential Sequential.Reconstruction
namespace StepA
attribute [local instance] ordered scaled
variable {V : Type uOct} [OrderUnitSpace V]
local notation "U" => orderUnit V
local notation "E" => orderEffect
open Base
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Down
variable {S : Base V} {p q r d e f a b x y z : V} {s t : ℝ} (H : Data S)
lemma cozero (hp : S.Sharp p) (hq : S.Sharp q) (h : q ≤ p) :
    S.L (U-p) q = 0 := S.orth (S.co hp) hq.1 (by rwa [sub_sub_cancel])
def Cover (S : Base V) (g x : V) : Prop :=
  S.Sharp g ∧ x ≤ g ∧ ∀ r, S.Sharp r → x ≤ r → g ≤ r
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
lemma minus (hp : S.Sharp p) (hd : S.Sharp d) (dp : d ≤ p) : S.Sharp (p-d) := by
  have k := (sharp_complement_in S.order_norm _ (S.alt hp) (S.alt hd) dp).1
  exact ⟨k.1,(S.onE k.1 k.1).trans k.2⟩
lemma sum_of_le (hp : S.Sharp p) (hq : S.Sharp q) (hr : S.Sharp r)
    (a : p ≤ r) (b : q ≤ r) (h : p+q ≤ U) : p+q ≤ r := by
  have l := S.compression_base.kernel (S.co hr) (S.sharpSum hp hq h).1
    (by rw [map_add,cozero hr hp a,cozero hr hq b,add_zero])
  rwa [sub_sub_cancel] at l

abbrev Sub (S : Base V) (p d : V) := S.Sharp d ∧ d ≤ p
lemma Sub.eff (hd : Sub S p d) : E d := hd.1.1
lemma Sub.sub (hp : S.Sharp p) (hd : Sub S p d) : Sub S p (p-d) :=
  ⟨minus hp hd.1 hd.2,sub_le_self _ hd.1.1.1⟩
lemma subself (hp : S.Sharp p) : Sub S p p := ⟨hp,le_rfl⟩
lemma all (hp : S.Sharp p) : Sub S U p := ⟨hp,hp.1.2⟩
lemma zero (S : Base V) : S.Sharp (0:V) := ⟨OrderUnitSpace.isEffect_zero,map_zero _⟩
lemma top (S : Base V) : S.Sharp U := S.compression_base.one

lemma bl (h : x ≤ y) : Below x y := ⟨1,zero_le_one,by rwa [one_smul]⟩
lemma bmap {F : V →ₗ[ℝ] V} (m : Monotone F) (h : Below x y) : Below (F x) (F y) := by
  obtain ⟨t,ht,k⟩ := h
  exact ⟨t,ht,by simpa only [map_smul] using m k⟩
lemma bpos (ht : 0 < t) (h : t • x ≤ y) : Below x y :=
  ⟨_,(inv_pos.mpr ht).le, by simpa only [inv_smul_smul₀ ht.ne'] using smul_le_smul_of_nonneg_left h (inv_pos.mpr ht).le⟩
lemma bface (hp : S.Sharp p) (hx : E x) : Below x p ↔ x ≤ p :=
  ⟨fun h => (S.face hp hx h).2.2,bl⟩
lemma cmp (hx : 0 ≤ x) (h : s ≤ t) : s • x ≤ t • x :=
  OrderUnitSpace.smul_le_smul_of_le_of_nonneg h hx
lemma posmap {F : V →ₗ[ℝ] V} (m : Monotone F) (h : 0 ≤ x) : 0 ≤ F x :=
  (map_zero F).symm.trans_le (m h)

include H in
lemma cover (hx : E x) : ∃ g, Cover S g x := by
  obtain ⟨g,hg,xg,_,m,_⟩ := S.supportSplit H.sc H.cc hx OrderUnitSpace.isEffect_zero (map_zero _)
  exact ⟨g,hg,xg,m⟩

/- A monotone affine contraction. The two extremal sequences avoid any
   passage of a product through a supremum. -/
include H in
lemma reciprocal (ha : E a) (ht : 0 < t) (ht1 : t ≤ 1) (lo : t • U ≤ a) :
    ∃ b, E b ∧ S.Comm a b ∧ S.L a b = t • U := by
  let F (x : V) := t • U + S.L (U-a) x
  have hb : E (U-a) := SupportA.compl ha
  have mono : Monotone F := fun _ _ h => add_le_add le_rfl (S.mono hb h)
  have i : 0 ≤ F 0 := add_nonneg (smul_nonneg ht.le OrderUnitSpace.ousUnit_nonneg) (S.pos hb le_rfl)
  have j : F U ≤ U := by
    unfold F
    rw [S.unit hb]
    exact (add_le_add_left lo _).trans_eq (add_sub_cancel _ _)
  have ef {x} (hx : E x) : E (F x) := ⟨i.trans (mono hx.1),(mono hx.2).trans j⟩
  let f (v : V) (n : ℕ) := F^[n] v
  have step (v n) : f v (n+1) = F (f v n) := Function.iterate_succ_apply' F n v
  have he {v} (hv : E v) (n) : E (f v n) := by
    induction n with
    | zero => exact hv
    | succ n ih => rw [step]; exact ef ih
  have he0 := he (show E (0:V) from OrderUnitSpace.isEffect_zero)
  have he1 := he (show E U from OrderUnitSpace.isEffect_unit)
  have inc (n) : f 0 n ≤ f 0 (n+1) :=
    (mono.iterate n i).trans_eq (Function.iterate_succ_apply F n 0).symm
  have dec (n) : f U (n+1) ≤ f U n :=
    (Function.iterate_succ_apply F n U).trans_le (mono.iterate n j)
  obtain ⟨v,hv,l,m⟩ := H.sc _ he0 inc
  obtain ⟨w,hw,r,k⟩ := SupportA.infs H.sc _ he1 dec
  have vw : v ≤ w := by
    apply k _ hv
    intro n
    apply m _ (he1 n)
    intro o
    exact (monotone_nat_of_le_succ inc (show o ≤ n+o by omega)).trans
      (((mono.iterate (n+o)) OrderUnitSpace.ousUnit_nonneg).trans
        (antitone_nat_of_succ_le dec (show n ≤ n+o by omega)))
  have vl : v ≤ F v := by
    apply m _ (ef hv)
    intro n
    exact (inc n).trans ((step _ _).trans_le (mono (l n)))
  have wr : F w ≤ w := by
    apply k _ (ef hw)
    intro n
    exact (mono (r n)).trans ((step _ _).symm.trans_le (dec n))
  have close : w = v := by
    have bound (n : ℕ) : f U n - f 0 n ≤ (1-t)^n • U := by
      induction n with
      | zero => change U-(0:V) ≤ _; rw [pow_zero,one_smul,sub_zero]
      | succ n ih =>
        rw [step,step]
        unfold F
        rw [add_sub_add_left_eq_sub,← map_sub,pow_succ,mul_smul]
        apply (S.mono hb ih).trans
        rw [map_smul,S.unit hb]
        apply smul_le_smul_of_nonneg_left _ (pow_nonneg (sub_nonneg.mpr ht1) n)
        rw [sub_smul,one_smul]
        exact sub_le_sub_left lo _
    have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr ht1)
      (show 1-t < 1 by linarith)).smul_const U
    rw [zero_smul] at lim
    exact le_antisymm (sub_nonpos.mp (S.leftLimit lim
      (Eventually.of_forall fun n => (sub_le_sub (r n) (l n)).trans (bound n)))) vw
  subst w
  have c : S.Comm a v := by
    apply S.commSup H.cc he0 inc ⟨hv,l,m⟩ ha
    intro n
    induction n with
    | zero => exact (map_zero (S.L a)).trans (S.rules.S4 ha OrderUnitSpace.isEffect_zero (map_zero _)).symm
    | succ n ih =>
      rw [step]
      have ca := S.rules.S6c ha ha rfl
      exact S.addComm ha (OrderUnitSpace.isEffect_smul_unit ht.le ht1) (S.EL hb (he0 n)) (ef (he0 n))
        (S.realCentral H.cc ht ht1 ha)
        (S.rules.commuteMul ha hb (he0 n) ca ih (Eq.symm (S.rules.S6c (he0 n) ha (Eq.symm ih))))
  refine ⟨v,hv,c,?_⟩
  have h := le_antisymm vl wr
  unfold F at h
  rw [← S.rules.S6c hv ha (Eq.symm c),map_sub,S.unit hv,← show S.L a v = _ from c] at h
  exact add_right_cancel ((add_sub_cancel (S.L a v) v).trans h)

structure Change (V : Type uOct) [OrderUnitSpace V] where
  go : V →ₗ[ℝ] V
  back : V →ₗ[ℝ] V
  up : Monotone go
  down : Monotone back
  gb : ∀ x, go (back x) = x
  bg : ∀ x, back (go x) = x

include H in
lemma filter (ha : E a) (ht : 0 < t) (ht1 : t ≤ 1) (lo : t • U ≤ a) :
    ∃ G : Change V, G.go = S.L a := by
  obtain ⟨b,hb,h,k⟩ := reciprocal H ha ht ht1 lo
  refine ⟨⟨S.L a,t⁻¹ • S.L b,S.mono ha,
    fun _ _ l => smul_le_smul_of_nonneg_left (S.mono hb l) (inv_pos.mpr ht).le,?_,?_⟩,rfl⟩
  · intro x
    rw [LinearMap.smul_apply,map_smul,S.comp ha hb h,k,S.scalar (S.realCentral H.cc ht ht1),inv_smul_smul₀ ht.ne']
  · intro x
    rw [LinearMap.smul_apply,S.comp hb ha (Eq.symm h),← show S.L a b = _ from h,k,
      S.scalar (S.realCentral H.cc ht ht1),inv_smul_smul₀ ht.ne']
end Down
end StepA
end
noncomputable section
open Filter Topology Sequential Sequential.Reconstruction
namespace StepA
attribute [local instance] ordered scaled
variable {V : Type uOct} [OrderUnitSpace V]
local notation "U" => orderUnit V
local notation "E" => orderEffect
open Base
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Down
variable {S : Base V} {p q r d e f a b x y z v w j k : V} {s t l : ℝ} (H : Data S)

lemma big (S : Base V) (v : V) : ∃ s : ℝ, 1 ≤ s ∧ v ≤ s • U :=
  ⟨‖v‖+1,by simp,(S.le_norm v).trans (cmp OrderUnitSpace.ousUnit_nonneg (by linarith))⟩
lemma normalized (hx : 0 ≤ x) (hs : 0 < s) (h : x ≤ s • U) : E (s⁻¹ • x) :=
  ⟨smul_nonneg (inv_pos.mpr hs).le hx,by simpa only [inv_smul_smul₀ hs.ne'] using smul_le_smul_of_nonneg_left h (inv_pos.mpr hs).le⟩

lemma interior (hx : 0 ≤ x) (h : Below U x) : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t • U ≤ x := by
  obtain ⟨r,hr,k⟩ := h
  have m : 0 < r+1 := by positivity
  refine ⟨_,inv_pos.mpr m,inv_le_one_of_one_le₀ (by linarith : 1 ≤ r+1),?_⟩
  simpa only [inv_smul_smul₀ m.ne'] using smul_le_smul_of_nonneg_left
    (k.trans (cmp hx (show r ≤ r+1 by linarith))) (inv_pos.mpr m).le

include H in
lemma move (hx : 0 ≤ x) (h : Below U x) : ∃ G : Change V, G.go U = x := by
  obtain ⟨s,hs,k⟩ := big S x
  have h0 : 0 < s := by linarith
  have a := normalized hx h0 k
  obtain ⟨t,ht,ht',l⟩ := interior a.1 (Below.trans h
    (show Below x (s⁻¹ • x) from ⟨s,h0.le,by rw [smul_inv_smul₀ h0.ne']⟩))
  obtain ⟨G,g⟩ := filter H a ht ht' l
  refine ⟨⟨s • G.go,s⁻¹ • G.back,
    fun _ _ h => smul_le_smul_of_nonneg_left (G.up h) h0.le,
    fun _ _ h => smul_le_smul_of_nonneg_left (G.down h) (inv_pos.mpr h0).le,?_,?_⟩,?_⟩
  · intro y
    simp only [LinearMap.smul_apply,map_smul,G.gb,inv_smul_smul₀ h0.ne']
  · intro y
    simp only [LinearMap.smul_apply,map_smul,G.bg,smul_inv_smul₀ h0.ne']
  · change s • G.go U = _
    rw [g,S.unit a,smul_inv_smul₀ h0.ne']

def Change.rev (G : Change V) : Change V := ⟨G.back,G.go,G.down,G.up,G.bg,G.gb⟩

lemma Change.iff (G : Change V) : Below (G.go x) (G.go y) ↔ Below x y :=
  ⟨fun k => by simpa only [G.bg] using bmap G.down k,bmap G.up⟩

/-- Transport an entire principal face, including the uniform lower estimate. -/
lemma transport (G : Change V) (hp : S.Sharp p) :
    ∃ d, S.Sharp d ∧ Below (G.go p) d ∧ Below d (G.go p) := by
  obtain ⟨s,hs,h⟩ := big S (G.go p)
  obtain ⟨t,ht,k⟩ := big S (G.back U)
  have s0 : 0 < s := by linarith
  have t0 : 0 < t := by linarith
  have e := normalized (posmap G.up hp.1.1) s0 h
  have m : Below (s⁻¹ • G.go p) (G.go p) := ⟨_,(inv_pos.mpr s0).le,le_rfl⟩
  have n : Below (G.go p) (s⁻¹ • G.go p) := ⟨s,s0.le,by rw [smul_inv_smul₀ s0.ne']⟩
  have bound (v) (hv : E v) (l : Below v (s⁻¹ • G.go p)) : v ≤ (t*s) • s⁻¹ • G.go p := by
    have b := bmap G.down (Below.trans l m)
    rw [G.bg] at b
    have a := normalized (posmap G.down hv.1) t0 ((G.down hv.2).trans k)
    have z := (bface hp a).mp (Below.trans
      (show Below (t⁻¹ • G.back v) (G.back v) from ⟨_,(inv_pos.mpr t0).le,le_rfl⟩) b)
    have u := G.up (smul_le_smul_of_nonneg_left z t0.le)
    rw [smul_inv_smul₀ t0.ne',G.gb,map_smul] at u
    rwa [mul_smul,smul_inv_smul₀ s0.ne']
  obtain ⟨d,hd,i,j⟩ := S.uniformSupport e (one_le_mul_of_one_le_of_one_le ht hs) bound
  exact ⟨d,hd,Below.trans n (bl i),Below.trans ⟨t*s,by positivity,j⟩ m⟩

lemma moveSub (G : Change V) (hp : S.Sharp p) (hq : S.Sharp q)
    (h : Below (G.go p) q) (k : Below q (G.go p)) (hd : Sub S p d) :
    ∃ r, Sub S q r ∧ Below (G.go d) r ∧ Below r (G.go d) := by
  obtain ⟨r,hr,i,j⟩ := transport G hd.1
  exact ⟨r,⟨hr,(bface hq hr.1).mp (Below.trans j (Below.trans (bl (G.up hd.2)) h))⟩,i,j⟩

def Apart (x y : V) := ∀ z, 0 ≤ z → z ≤ x → z ≤ y → z = 0
lemma Apart.flip (h : Apart x y) : Apart y x := fun z hz i j => h z hz j i
lemma Apart.sharp (h : Apart x y) (hx : E x) (hy : E y) (e : x+y = U) (S : Base V) :
    S.Sharp x := by
  have c : S.Comm x y := by
    rw [show y = U-x by rw [← e]; abel]
    exact S.rules.S6c hx hx rfl
  have z := h _ (S.pos hx hy.1) (S.left hx hy) ((show S.L x y = _ from c).trans_le (S.left hy hx))
  have k := congrArg (S.L x) e
  rw [map_add,z,add_zero,S.unit hx] at k
  exact ⟨hx,k⟩

lemma backSharp (G : Change V) (hp : S.Sharp p) (hq : S.Sharp q)
    (h : Apart p q) (eq : G.go U = p+q) :
    S.Sharp (G.back p) ∧ G.back q = U-G.back p := by
  have i := posmap G.down hp.1.1
  have j := posmap G.down hq.1.1
  have k := congrArg G.back eq
  rw [G.bg,map_add] at k
  have a : Apart (G.back p) (G.back q) := by
    intro z hz l r
    have e := h _ (posmap G.up hz) ((G.up l).trans_eq (G.gb p)) ((G.up r).trans_eq (G.gb q))
    rw [← G.bg z,e,map_zero]
  exact ⟨a.sharp ⟨i,(le_add_of_nonneg_right j).trans_eq k.symm⟩
    ⟨j,(le_add_of_nonneg_left i).trans_eq k.symm⟩ k.symm S,by rw [k]; abel⟩

lemma addface (hp : S.Sharp p) (hd : Sub S p d) : S.Sharp (d+(U-p)) :=
  S.sharpSum hd.1 (S.co hp) ((add_le_add_left hd.2 _).trans_eq (add_sub_cancel _ _))

lemma restrict_iff (hp : S.Sharp p) (hd : Sub S p d) (hx : E x) :
    S.L p x ≤ d ↔ x ≤ d+(U-p) := by
  constructor
  · intro h
    have k := S.orth (minus hp hd.1 hd.2) (S.EL hp.1 hx)
      (h.trans (le_sub_iff_add_le'.mpr ((sub_add_cancel _ _).trans_le hp.1.2)))
    rw [S.nest hp (minus hp hd.1 hd.2) (sub_le_self _ hd.1.1.1)] at k
    simpa only [show U-(p-d) = d+(U-p) by abel] using S.compression_base.kernel
      (minus hp hd.1 hd.2) hx k
  · intro h
    simpa only [map_add,(S.fixes hp hd.1.1 hd.2).1,map_sub,S.unit hp.1,hp.2,sub_self,add_zero]
      using S.mono hp.1 h

lemma relative (hp : S.Sharp p) (hd : Sub S p d) (hx : E x) (xp : x ≤ p) :
    x ≤ d+(U-p) ↔ x ≤ d := by
  rw [← restrict_iff hp hd hx,(S.fixes hp hx xp).1]

lemma unpack (hp : S.Sharp p) (hy : S.Sharp y) (h : U-p ≤ y) :
    Sub S p (y-(U-p)) :=
  ⟨minus hy (S.co hp) h,sub_le_iff_le_add.mpr (by rw [add_sub_cancel]; exact hy.1.2)⟩
end Down
end StepA
end
noncomputable section
open Filter Topology Sequential Sequential.Reconstruction
namespace StepA
attribute [local instance] ordered scaled
variable {V : Type uOct} [OrderUnitSpace V]
local notation "U" => orderUnit V
local notation "E" => orderEffect
open Base
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Down
variable {S : Base V} {p q r d e f a b x y z v w j k : V} {s t l : ℝ} (H : Data S)

lemma carry (G : Change V) (hp : S.Sharp p) (hq : S.Sharp q) (h : Below (G.go p) q)
    (k : Below q (G.go p)) (hx : S.Sharp x) :
    Below (G.go x) q ↔ x ≤ p :=
  ⟨fun l => (bface hp hx.1).mp (G.iff.mp (Below.trans l k)),fun l => Below.trans (bl (G.up l)) h⟩

structure Linked (S : Base V) (p q x y : V) : Prop where
  le : x ≤ y
  least : ∀ r, S.Sharp r → q ≤ r → x ≤ r → y ≤ r
  most : ∀ r, Sub S p r → r ≤ y → r ≤ x

lemma link (G : Change V) (hp : S.Sharp p) (hq : S.Sharp q)
    (hm : S.Sharp a) (gp : G.go p = a) (gq : G.go q = U-a)
    (hx : Sub S p x) (hy : S.Sharp y) (hd : Sub S a d)
    (i : Below (G.go x) d) (j : Below d (G.go x))
    (k : Below (G.go y) (d+(U-a))) (l : Below (d+(U-a)) (G.go y)) :
    Linked S p q x y := by
  have h := addface hm hd
  refine ⟨(bface hy hx.1.1).mp (G.iff.mp (Below.trans i (Below.trans
    (bl (le_add_of_nonneg_right (S.co hm).1.1)) l))),?_,?_⟩
  · intro r hr qr xr
    obtain ⟨b,hb,u,v⟩ := transport G hr
    have z := (bface hb (S.co hm).1).mp (Below.trans (bl (gq.symm.trans_le (G.up qr))) u)
    have w := (bface hb hd.1.1).mp (Below.trans j (Below.trans (bl (G.up xr)) u))
    have sum := sum_of_le hd.1 (S.co hm) hb w z h.1.2
    exact (bface hr hy.1).mp (G.iff.mp (Below.trans k (Below.trans (bl sum) v)))
  · intro r hr ry
    obtain ⟨b,hb,u,v⟩ := moveSub G hp hm (bl gp.le) (bl gp.ge) hr
    have z := (bface h hb.1.1).mp (Below.trans v (Below.trans (bl (G.up ry)) k))
    have w := (relative hm hd hb.1.1 hb.2).mp z
    exact (bface hx.1 hr.1.1).mp (G.iff.mp (Below.trans u (Below.trans (bl w) j)))

structure Across (S : Base V) (p q : V) : Prop where
  left : S.Sharp p
  right : S.Sharp q
  apart : Apart p q
  full : Below U (p+q)

include H in
lemma links (h : Across S p q) :
    (∀ x, Sub S p x → ∃ y, S.Sharp y ∧ q ≤ y ∧ Linked S p q x y) ∧
    (∀ y, S.Sharp y → q ≤ y → ∃ x, Sub S p x ∧ Linked S p q x y) := by
  obtain ⟨G,g⟩ := move H (add_nonneg h.left.1.1 h.right.1.1) h.full
  obtain ⟨ha,b⟩ := backSharp G h.left h.right h.apart g
  constructor
  · intro x hx
    obtain ⟨d,hd,i,j⟩ := moveSub G.rev h.left ha (bl le_rfl) (bl le_rfl) hx
    obtain ⟨y,hy,u,v⟩ := transport G (addface ha hd)
    have k := bmap G.down v
    have l := bmap G.down u
    rw [G.bg] at k l
    have qy := (bface hy h.right.1).mp (G.rev.iff.mp (Below.trans
      (bl (b.trans_le (le_add_of_nonneg_left hd.1.1.1))) l))
    exact ⟨y,hy,qy,link G.rev h.left h.right ha rfl b hx hy hd i j k l⟩
  · intro y hy qy
    obtain ⟨w,hw,k,l⟩ := transport G.rev hy
    have z := (bface hw (S.co ha).1).mp (Below.trans (bl (b.symm.trans_le (G.down qy))) k)
    have hd := unpack ha hw z
    obtain ⟨x,hx,u,v⟩ := moveSub G ha h.left (bl (G.gb p).le) (bl (G.gb p).ge) hd
    have i := bmap G.down v
    have j := bmap G.down u
    rw [G.bg] at i j
    refine ⟨x,hx,link G.rev h.left h.right ha rfl b hx hy hd i j ?_ ?_⟩
    · rwa [sub_add_cancel]
    · rwa [sub_add_cancel]

def Matches (S : Base V) (p q : V) (T : V →ₗ[ℝ] V) (x y : V) :=
  (∀ z, Sub S q z → (T x ≤ z ↔ y ≤ z)) ∧
  (∀ v, Sub S p v → (T v ≤ y ↔ v ≤ x))

structure Corresponds (S : Base V) (p q : V) (T : V →ₗ[ℝ] V) : Prop where
  mono : Monotone T
  unit : T p ≤ q
  forth : ∀ x, Sub S p x → ∃ y, Sub S q y ∧ Matches S p q T x y
  back : ∀ y, Sub S q y → ∃ x, Sub S p x ∧ Matches S p q T x y

lemma matched (he : S.Sharp e) (hx : Sub S f x) (hd : Sub S e d)
    (h : Linked S f (U-e) x (d+(U-e))) : Matches S f e (S.L e) x d := by
  have l := (restrict_iff he hd hx.1.1).mpr h.le
  constructor
  · intro z hz
    refine ⟨fun i => ?_,fun i => l.trans i⟩
    have t := h.least _ (addface he hz) (le_add_of_nonneg_left hz.1.1.1) ((restrict_iff he hz hx.1.1).mp i)
    exact le_of_add_le_add_right t
  · intro v hv
    exact ⟨fun k => h.most v hv ((restrict_iff he hd hv.1.1).mp k),
      fun k => (S.mono he.1 k).trans l⟩

include H in
lemma project (he : S.Sharp e) (h : Across S f (U-e)) :
    Corresponds S f e (S.L e) := by
  obtain ⟨a,b⟩ := links H h
  refine ⟨S.mono he.1,S.left he.1 h.left.1,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,l,k⟩ := a x hx
    exact ⟨_,unpack he hy l,matched he hx (unpack he hy l) (by rwa [sub_add_cancel])⟩
  · intro y hy
    obtain ⟨x,hx,k⟩ := b _ (addface he hy) (le_add_of_nonneg_left hy.1.1.1)
    exact ⟨x,hx,matched he hx hy k⟩
end Down
end StepA
end
noncomputable section
open Filter Topology Sequential Sequential.Reconstruction
namespace StepA
attribute [local instance] ordered scaled
variable {V : Type uOct} [OrderUnitSpace V]
local notation "U" => orderUnit V
local notation "E" => orderEffect
open Base
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Down
variable {S : Base V} {p q r d e f a b x y z v w j k : V} {s t l : ℝ} (H : Data S)

variable {T : V →ₗ[ℝ] V}
lemma Corresponds.reflect (C : Corresponds S f e T) (hx : Sub S f x) (hy : Sub S f y)
    (h : T x ≤ T y) : x ≤ y := by
  obtain ⟨z,hz,_,m⟩ := C.forth y hy
  exact (m x hx).mp (h.trans ((m y hy).mpr le_rfl))

lemma effof (he : S.Sharp e) (h : Monotone T) (k : T f ≤ e)
    (hx : E x) (xl : x ≤ f) : E (T x) := ⟨posmap h hx.1,((h xl).trans k).trans he.1.2⟩

lemma Csharp (he : S.Sharp e) (hx : E x) (hy : E y) (k : x+y=e) (h : Apart x y) :
    S.Sharp x := by
  have c : S.Comm x y := by
    have u := S.fixes he hx ((le_add_of_nonneg_right hy.1).trans_eq k)
    rw [show y = e-x by rw [← k]; abel]
    exact S.commSub hx he.1 hx ((le_add_of_nonneg_right hy.1).trans_eq k) (u.2.trans u.1.symm) rfl
  have z := h _ (S.pos hx hy.1) (S.left hx hy) ((show S.L x y = _ from c).trans_le (S.left hy hx))
  have l := congrArg (S.L x) k
  rw [map_add,z,add_zero,(S.fixes he hx ((le_add_of_nonneg_right hy.1).trans_eq k)).2] at l
  exact ⟨hx,l⟩

structure Normal (S : Base V) (e f : V) (G : Change V) (M : V →ₗ[ℝ] V) : Prop where
  he : S.Sharp e
  hf : S.Sharp f
  mono : Monotone M
  unit : M f = e
  eq : ∀ x, G.go (M x) = S.L e x
  ref : ∀ {x y}, Sub S f x → Sub S f y → M x ≤ M y → x ≤ y
  sharp : ∀ {x}, Sub S f x → Sub S e (M x)
  onto : ∀ {d}, Sub S e d → ∃ x, Sub S f x ∧ M x = d

include H in
lemma normalize (he : S.Sharp e) (ac : Across S f (U-e)) (G : Change V)
    (g : G.go e = S.L e f) (k : Below e (G.go e)) :
    ∃ M, Normal S e f G M := by
  have C := project H he ac
  let M := G.back.comp (S.L e)
  have eq (x) : G.go (M x) = S.L e x := G.gb _
  have mono : Monotone M := G.down.comp C.mono
  have u : M f = e := by change G.back (S.L e f) = e; rw [← g,G.bg]
  have eff {x} (hx : Sub S f x) := effof he mono u.le hx.1.1 hx.2
  have ref {x y} (hx : Sub S f x) (hy : Sub S f y) (h : M x ≤ M y) : x ≤ y := by
    apply C.reflect hx hy
    rw [← eq,← eq]
    exact G.up h
  have l := bl (g.trans_le C.unit)
  have sur {d} (hd : Sub S e d) : ∃ x, Sub S f x ∧ Cover S d (M x) := by
    obtain ⟨z,hz,i,j⟩ := moveSub G he he l k hd
    obtain ⟨x,hx,m,n⟩ := C.back z hz
    have a := (n x hx).mpr le_rfl
    rw [← eq] at a
    refine ⟨x,hx,hd.1,(bface hd.1 (eff hx)).mp (G.iff.mp (Below.trans (bl a) j)),?_⟩
    intro r hr h
    obtain ⟨w,hw,o,p⟩ := transport G hr
    have h' := (bface hw (S.EL he.1 hx.1.1)).mp (Below.trans (bl ((eq x).symm.trans_le (G.up h))) o)
    obtain ⟨c,hc⟩ := cover H (S.EL he.1 hx.1.1)
    have zc := (m c ⟨hc.1,hc.2.2 _ he (S.left he.1 hx.1.1)⟩).mp hc.2.1
    exact (bface hr hd.1.1).mp (G.iff.mp (Below.trans i (Below.trans
      (bl (zc.trans (hc.2.2 _ hw h'))) p)))
  have sh {x} (hx : Sub S f x) : Sub S e (M x) := by
    have hy := Sub.sub ac.left hx
    refine ⟨Csharp he (eff hx) (eff hy) (by rw [← map_add,add_sub_cancel,u]) ?_, (mono hx.2).trans_eq u⟩
    intro z hz i j
    obtain ⟨d,hd⟩ := cover H (show E z from ⟨hz,i.trans (eff hx).2⟩)
    obtain ⟨a,ha,c⟩ := sur ⟨hd.1,hd.2.2 _ he (i.trans ((mono hx.2).trans_eq u))⟩
    have aux {v} (hv : Sub S f v) (h : z ≤ M v) : a ≤ v := by
      obtain ⟨r,hr,_,n⟩ := C.forth v hv
      have m := (n v hv).mpr le_rfl
      rw [← eq] at m
      obtain ⟨b,hb,i,j⟩ := transport G.rev hr.1
      change Below (G.back r) b at i
      change Below b (G.back r) at j
      have v' := G.down m
      rw [G.bg] at v'
      have db := hd.2.2 _ hb ((bface hb ⟨hz,h.trans (eff hv).2⟩).mp
        (Below.trans (bl (h.trans v')) i))
      have t := bmap G.up (Below.trans (bl (c.2.1.trans db)) j)
      rw [eq,G.gb] at t
      exact (n a ha).mp ((bface hr.1 (S.EL he.1 ha.1.1)).mp t)
    have az := S.orth hx.1 ha.1.1 ((aux hy j).trans (sub_le_sub ac.left.1.2 (le_refl x)))
    have a0 := (S.fixes hx.1 ha.1.1 (aux hx i)).1.symm.trans az
    have d0 := c.2.2 _ (zero S) (by rw [a0,map_zero])
    exact le_antisymm (hd.2.1.trans d0) hz
  refine ⟨M,he,ac.left,mono,u,eq,ref,sh,?_⟩
  intro d hd
  obtain ⟨x,hx,c⟩ := sur hd
  exact ⟨x,hx,le_antisymm c.2.1 (c.2.2 _ (sh hx).1 le_rfl)⟩
end Down
end StepA
end
noncomputable section
open Filter Topology Sequential Sequential.Reconstruction
namespace StepA
attribute [local instance] ordered scaled
variable {V : Type uOct} [OrderUnitSpace V]
local notation "U" => orderUnit V
local notation "E" => orderEffect
open Base
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Down
variable {S : Base V} {p q r d e f a b x y z v w j k : V} {s t l : ℝ} (H : Data S)

lemma fixesComm (hp : S.Sharp p) (hx : E x) (xp : x ≤ p) : S.Comm x p :=
  (S.fixes hp hx xp).2.trans (S.fixes hp hx xp).1.symm

lemma orthComm (hp : S.Sharp p) (hx : E x) (xp : x ≤ U-p) : S.Comm x p :=
  (S.rules.S4 hp.1 hx (S.orth hp hx xp)).trans (S.orth hp hx xp).symm

lemma orthrel (hp : S.Sharp p) (hd : Sub S p d) (hx : E x) (xp : x ≤ p) :
    S.L d x = 0 ↔ x ≤ p-d := by
  constructor
  · intro h
    apply (relative hp (Sub.sub hp hd) hx xp).mp
    rw [show p-d+(U-p) = U-d by abel]
    exact S.compression_base.kernel hd.1 hx h
  · exact fun h => S.orth hd.1 hx (h.trans (sub_le_sub hp.1.2 le_rfl))

lemma kill (hd : S.Sharp d) (hx : E x) (h : S.L d x = 0) (hy : E y)
    (k : Below y x) : S.L d y = 0 :=
  S.orth hd hy ((bface (S.co hd) hy).mp (Below.trans k (bl (S.compression_base.kernel hd hx h))))

lemma commuteMaps (ha : E a) (hb : E b) (h : S.Comm a b) (x) :
    S.L a (S.L b x) = S.L b (S.L a x) := by
  rw [S.comp ha hb h,S.comp hb ha (Eq.symm h),show S.L a b = _ from h]

lemma fixedMark (hp : S.Sharp p) (ha : E a) (h : p ≤ a) : S.L p a = p ∧ S.L a p = p := by
  have e := le_antisymm (S.left hp.1 ha) (hp.2.symm.trans_le (S.mono hp.1 h))
  have k := S.rules.S6c hp.1 (SupportA.compl ha)
    (Eq.symm (orthComm hp (SupportA.compl ha) (sub_le_sub_left h U)))
  rw [sub_sub_cancel,e] at k
  exact ⟨e,k.symm⟩

lemma above (hp : S.Sharp p) (hx : E x) (k : S.L p x = p) : p ≤ x := by
  have h : S.L p (U-x) = 0 := by rw [map_sub,S.unit hp.1,k,sub_self]
  have k := S.compression_base.kernel hp (SupportA.compl hx) h
  simpa only [sub_sub_cancel] using sub_le_sub_left k U

lemma lowPlus (he : S.Sharp e) (ht : 0 < t) (ht' : t ≤ 1) (h : t • e ≤ x) :
    t • U ≤ x+(U-e) := by
  simpa only [← smul_add, add_sub_cancel,one_smul] using
    add_le_add h ((cmp (S.co he).1.1 ht').trans_eq (one_smul ℝ _))

include H in
lemma normal (he : S.Sharp e) (ac : Across S f (U-e))
    (ht : 0 < t) (ht' : t ≤ 1) (lo : t • e ≤ S.L e f) :
    ∃ (G : Change V) (M : V →ₗ[ℝ] V), Normal S e f G M ∧ G.go = S.L (S.L e f + (U-e)) := by
  have hf := ac.left
  have k := S.left he.1 hf.1
  have ha : E (S.L e f+(U-e)) := ⟨add_nonneg (S.pos he.1 hf.1.1) (S.co he).1.1,
    (add_le_add_left k _).trans_eq (add_sub_cancel _ _)⟩
  obtain ⟨G,g⟩ := filter H ha ht ht' (lowPlus he ht ht' lo)
  have u : G.go e = S.L e f := by
    rw [g,← show S.L e (S.L e f+(U-e)) = _ from S.addComm he.1 (S.EL he.1 hf.1)
      (S.co he).1 ha (Eq.symm (fixesComm he (S.EL he.1 hf.1) k)) (S.rules.S6c he.1 he.1 rfl),
      map_add,S.nest he he le_rfl,map_sub,S.unit he.1,he.2,sub_self,add_zero]
  obtain ⟨M,m⟩ := normalize H he ac G u (bpos ht (lo.trans_eq u.symm))
  exact ⟨G,M,m,g⟩

variable {G : Change V} {M : V →ₗ[ℝ] V}

lemma Normal.image (m : Normal S e f G M) : G.go e = S.L e f := by
  simpa only [m.unit] using m.eq f

lemma Normal.face (m : Normal S e f G M) (h : Below e (G.go e)) (hy : Sub S e y) :
    ∃ r, Sub S e r ∧ Below (G.go y) r ∧ Below r (G.go y) :=
  moveSub G m.he m.he (bl (m.image.trans_le (S.left m.he.1 m.hf.1))) h hy

lemma Normal.reverse (m : Normal S e f G M) (hj : Sub S f j) (hx : Sub S e x)
    (h : S.L x (G.go (M j)) = 0) : M (S.L f x) ≤ e - M j := by
  rw [m.eq,S.nest m.he hx.1 hx.2] at h
  have k : S.L j (S.L f x) = 0 := by
    rw [S.nest m.hf hj.1 hj.2,S.rules.S4 hx.1.1 hj.1.1 h]
  have a := (orthrel m.hf hj (S.EL m.hf.1 hx.1.1) (S.left m.hf.1 hx.1.1)).mp k
  simpa only [map_sub,m.unit] using m.mono a

lemma Normal.cross (m : Normal S e f G M) (hy : Sub S e y) (hr : Sub S e r)
    (h : Below (G.go y) r) : M (S.L f (e-r)) ≤ e-y := by
  obtain ⟨j,hj,rfl⟩ := m.onto hy
  have k := (bface hr.1 (S.EL m.he.1 hj.1.1)).mp (by rwa [m.eq] at h)
  apply m.reverse hj (Sub.sub m.he hr)
  rw [m.eq]
  exact S.orth (Sub.sub m.he hr).1 (S.EL m.he.1 hj.1.1)
    (k.trans (le_sub_iff_add_le'.mpr ((sub_add_cancel _ _).trans_le m.he.1.2)))

lemma splitLoss (he : S.Sharp e) (hz : S.Sharp z) (ez : e+z ≤ U)
    (hy : Sub S (e+z) y) (hx : E x) (l : x ≤ y)
    (h : S.L z x = S.L z y) (ht : t < 1) (u : x ≤ t • e + z)
    (c : Cover S d (y-x)) : S.Comm y e := by
  have hp := S.sharpSum he hz ez
  have hd : Sub S y d := ⟨c.1,c.2.2 _ hy.1 (sub_le_self _ hx.1)⟩
  have de : d ≤ e := by
    apply c.2.2 _ he
    have k := (orthrel hp (show Sub S (e+z) z from ⟨hz,le_add_of_nonneg_left he.1.1⟩)
      (diff hy.1.1 hx l) ((sub_le_self _ hx.1).trans hy.2)).mp (by rw [map_sub,h,sub_self])
    rwa [add_sub_cancel_right] at k
  have hr := Sub.sub hy.1 hd
  have rle : y-d ≤ z := by
    have a := S.mono hr.1.1 u
    have b := S.orth hr.1 (diff hy.1.1 hx l)
      (c.2.1.trans (le_sub_iff_add_le.mpr ((add_sub_cancel _ _).trans_le hy.1.1.2)))
    rw [map_sub,(S.fixes hy.1 hr.1.1 hr.2).2,sub_eq_zero] at b
    have p := (S.fixes hp hr.1.1 (hr.2.trans hy.2)).2
    rw [map_add] at p
    rw [← b,map_add,map_smul] at a
    have a := le_of_add_le_add_right (p.trans_le a)
    have n := S.pos hr.1.1 he.1.1
    have k := le_antisymm (sub_nonpos.mpr a)
      (by rw [show S.L (y-d) e - t • S.L (y-d) e = (1-t) • S.L (y-d) e by module]
          exact smul_nonneg (sub_nonneg.mpr ht.le) n)
    have zero : S.L (y-d) e = 0 :=
      (smul_eq_zero.mp (show (1-t) • S.L (y-d) e = 0 by rw [sub_smul,one_smul];exact k)).resolve_left
        (sub_pos.mpr ht).ne'
    rw [zero,zero_add] at p
    exact above hr.1 hz.1 p
  have a := S.addComm he.1 hd.1.1 hr.1.1 (show E (d+(y-d)) by rw [add_sub_cancel]; exact hy.1.1)
    (Eq.symm (fixesComm he hd.1.1 de)) (Eq.symm (orthComm he hr.1.1 (rle.trans (le_sub_iff_add_le'.mpr ez))))
  rw [add_sub_cancel] at a
  exact Eq.symm a
end Down
end StepA
end
noncomputable section
open Filter Topology Sequential Sequential.Reconstruction
namespace StepA
attribute [local instance] ordered scaled
variable {V : Type uOct} [OrderUnitSpace V]
local notation "U" => orderUnit V
local notation "E" => orderEffect
open Base
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Down
variable {S : Base V} {p q r d e f a b x y z v w j k : V} {s t l : ℝ} (H : Data S)
variable {G : Change V} {M : V →ₗ[ℝ] V}

/- Two complementary estimates. Write B = M ∘ P_f. At every sharp y
   we can choose x with G⁻¹ B x supported under y and B G⁻¹ (e-x)
   supported under e-y. Only G needs an inverse. -/
lemma comparison (m : Normal S e f G M) (k : Below e (G.go e)) (hy : Sub S e y) :
    ∃ x, Sub S e x ∧ Below (G.back (M (S.L f x))) y ∧
      Below (M (S.L f (G.back (e-x)))) (e-y) := by
  obtain ⟨r,hr,i,j⟩ := m.face k hy
  obtain ⟨w,hw,l,o⟩ := m.face k (Sub.sub m.he hr)
  have a := m.cross (Sub.sub m.he hr) hw l
  rw [sub_sub_cancel] at a
  refine ⟨e-w,Sub.sub m.he hw,?_,?_⟩
  · have b := bmap G.down (Below.trans (bl a) j)
    rwa [G.bg] at b
  · rw [sub_sub_cancel]
    have b := bmap G.down o
    rw [G.bg] at b
    exact Below.trans (bmap m.mono (bmap (S.mono m.hf.1) b)) (bl (m.cross hy hr i))

lemma squeeze (hz : S.Sharp z) (ha : Sub S p y)
    (l : x ≤ y) (r : w ≤ p-y) (h : S.L z x + S.L z w = S.L z p) :
    S.L z x = S.L z y := by
  have t := S.mono hz.1 r
  rw [map_sub,← h] at t
  exact le_antisymm (S.mono hz.1 l)
    (le_sub_comm.mp t |>.trans_eq (add_sub_cancel_right _ _))

def Compatible (S : Base V) (p e : V) :=
  ∀ y, Sub S p y → S.Comm y e

lemma Compatible.pull (he : S.Sharp e) (hf : S.Sharp f)
    (m : Normal S p q G M) (h : Sub S q f) (k : M f = e)
    (c : Compatible S p e) : Compatible S q f := by
  intro x hx
  have he' : Sub S p e := k ▸ m.sharp h
  have a := c _ (m.sharp hx)
  have aux {y} (hy : Sub S p y) (cy : S.Comm (M x) y) : S.Sharp (S.L y (M x)) := by
    refine ⟨S.EL hy.1.1 (m.sharp hx).1.1,?_⟩
    rw [← S.comp hy.1.1 (m.sharp hx).1.1 (Eq.symm cy),
      commuteMaps (m.sharp hx).1.1 hy.1.1 cy,(m.sharp hx).1.2,S.nest hy.1 hy.1 le_rfl]
  have b := S.commSub (m.sharp hx).1.1 m.he.1 he.1 he'.2
    (fixesComm m.he (m.sharp hx).1.1 (m.sharp hx).2) a
  obtain ⟨i,hi,ii⟩ := m.onto ⟨aux he' a,(S.left he.1 (m.sharp hx).1.1).trans he'.2⟩
  obtain ⟨j,hj,jj⟩ := m.onto ⟨aux (Sub.sub m.he he') b,
    (S.left (Sub.sub m.he he').1.1 (m.sharp hx).1.1).trans (Sub.sub m.he he').2⟩
  have u := m.ref hi h (ii.trans_le ((S.left he.1 (m.sharp hx).1.1).trans_eq k.symm))
  have v := m.ref hj (Sub.sub m.hf h)
    (jj.trans_le ((S.left (Sub.sub m.he he').1.1 (m.sharp hx).1.1).trans_eq (by rw [map_sub,m.unit,k])))
  have ij := le_sub_iff_add_le'.mp (v.trans (sub_le_sub le_rfl u))
  have ih : Sub S q (i+j) := ⟨S.sharpSum hi.1 hj.1 (ij.trans m.hf.1.2),ij⟩
  have eq := cutDown m.he he he'.2 (m.sharp hx).1.1 (m.sharp hx).2 a
  have mx : M x = M (i+j) := by rw [map_add,ii,jj]; exact eq
  have z := le_antisymm (m.ref hx ih mx.le) (m.ref ih hx mx.ge)
  rw [z]
  exact Eq.symm (S.addComm hf.1 hi.1.1 hj.1.1 ih.1.1 (Eq.symm (fixesComm hf hi.1.1 u))
    (Eq.symm (orthComm hf hj.1.1 (v.trans (sub_le_sub m.hf.1.2 le_rfl)))))

include H in
lemma common (he : S.Sharp e) (hf : S.Sharp f) (hz : S.Sharp z)
    (ez : e+z ≤ U) (fz : f+z ≤ U) (ac : Across S (f+z) (U-(e+z)))
    (ht : 0 < t) (ht' : t ≤ 1) (hl : 0 ≤ l) (gap : l < t)
    (lo : t • e + z ≤ S.L (e+z) (f+z))
    (hi : S.L (f+z) (e+z) ≤ l • f + z) :
    Compatible S (e+z) e ∧ Compatible S (f+z) f := by
  have hp := S.sharpSum he hz ez
  have hq := S.sharpSum hf hz fz
  have zp : z ≤ e+z := le_add_of_nonneg_left he.1.1
  have zq : z ≤ f+z := le_add_of_nonneg_left hf.1.1
  have k : t • (e+z) ≤ S.L (e+z) (f+z) := by
    rw [smul_add]
    exact (add_le_add le_rfl ((cmp hz.1.1 ht').trans_eq (one_smul ℝ _))).trans lo
  obtain ⟨G,M,m,g⟩ := normal H hp ac ht ht' k
  have a : E (S.L (e+z) (f+z) + (U-(e+z))) := ⟨add_nonneg (S.pos hp.1 hq.1.1) (S.co hp).1.1,
    (add_le_add_left (S.left hp.1 hq.1) _).trans_eq (add_sub_cancel _ _)⟩
  have za := (le_add_of_nonneg_left (smul_nonneg ht.le he.1.1)).trans
    (lo.trans (le_add_of_nonneg_right (S.co hp).1.1))
  obtain ⟨c,d⟩ := fixedMark hz a za
  have gz : G.go z = z := by rw [g,d]
  have mz : M z = z := by
    rw [← G.bg (M z),m.eq,(S.fixes hp hz.1 zp).1]
    exact (congrArg G.back gz).symm.trans (G.bg z)
  have mf : M f = e := by simpa only [map_add,mz,add_left_inj] using m.unit
  suffices C : Compatible S (e+z) e from
    ⟨C,Compatible.pull he hf m ⟨hf,le_add_of_nonneg_right hz.1.1⟩ mf C⟩
  let B := M.comp (S.L (f+z))
  have mb : Monotone B := m.mono.comp (S.mono hq.1)
  have bz : B z = z := by rw [LinearMap.comp_apply,(S.fixes hq hz.1 zq).1,mz]
  have be : B e ≤ l • e := by
    have h := m.mono hi
    rw [map_add M,map_smul,mf,mz] at h
    change B (e+z) ≤ _ at h
    rwa [map_add,bz,add_le_add_iff_right] at h
  have ge : t • e ≤ G.go e := by
    rw [← m.image,map_add,gz,add_le_add_iff_right] at lo
    exact lo
  have ub := G.down ge
  rw [G.bg,map_smul] at ub
  have gz' : G.back z = z := (congrArg G.back gz).symm.trans (G.bg z)
  have k' : G.back e ≤ t⁻¹ • e := by
    simpa only [inv_smul_smul₀ ht.ne'] using smul_le_smul_of_nonneg_left ub (inv_pos.mpr ht).le
  have bound : G.back (B (e+z)) ≤ (l/t) • e + z := by
    rw [map_add,bz,map_add,gz',div_eq_mul_inv,mul_smul]
    exact add_le_add ((G.down be).trans (by rw [map_smul]; exact smul_le_smul_of_nonneg_left k' hl)) le_rfl
  have gl : l/t < 1 := (div_lt_one ht).mpr gap
  have bound' : B (G.back (e+z)) ≤ e+z := by
    rw [map_add,gz',map_add,bz]
    apply add_le_add _ le_rfl
    apply (mb k').trans
    rw [map_smul]
    apply (smul_le_smul_of_nonneg_left be (inv_pos.mpr ht).le).trans
    rw [smul_smul,mul_comm,← div_eq_mul_inv]
    exact (cmp he.1.1 gl.le).trans_eq (one_smul ℝ _)
  have fix (x) : S.L z (G.go x) = S.L z x := by
    rw [g,S.comp hz.1 a (c.trans d.symm),c]
  have back (x) : S.L z (G.back x) = S.L z x := by
    simpa only [G.gb] using (fix (G.back x)).symm
  have proj (x) : S.L z (B x) = S.L z x := by
    rw [LinearMap.comp_apply,← fix,m.eq,S.nest hp hz zp,S.nest hq hz zq]
  intro y hy
  obtain ⟨x,hx,i,j⟩ := comparison m (bpos ht (k.trans_eq m.image.symm)) hy
  have v := effof (T := G.back.comp B) (f := e+z) hp (G.down.comp mb)
    (bound.trans (add_le_add ((cmp he.1.1 gl.le).trans_eq (one_smul ℝ _)) le_rfl)) hx.1.1 hx.2
  have w := effof (T := B.comp G.back) (f := e+z) hp (mb.comp G.down) bound' (Sub.sub hp hx).1.1 (Sub.sub hp hx).2
  have l₁ : G.back (B x) ≤ y := (bface hy.1 v).mp i
  have l₂ : B (G.back (e+z-x)) ≤ e+z-y := (bface (Sub.sub hp hy).1 w).mp j
  have eq := squeeze hz hy l₁ l₂ (by rw [back,proj,proj,back,← map_add,add_sub_cancel])
  obtain ⟨r,hr⟩ := cover H (diff hy.1.1 v l₁)
  exact splitLoss he hz ez hy v l₁ eq gl ((G.down (mb hx.2)).trans bound) hr
end Down
end StepA
end
noncomputable section
open Filter Topology Sequential Sequential.Reconstruction
namespace StepA
attribute [local instance] ordered scaled
variable {V : Type uOct} [OrderUnitSpace V]
local notation "U" => orderUnit V
local notation "E" => orderEffect
open Base
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Down
variable {S : Base V} {p q r d e f a b x y z v w j k : V} {s t l : ℝ} (H : Data S)
lemma overlap2 (he : S.Sharp e) (hz : S.Sharp z) (ez : e+z ≤ U)
    (hx : E x) (xz : x+z ≤ U) : S.L (e+z) x = S.L e x := by
  have h := S.sharpSum he hz ez
  have k : S.L (e+z) (U-z) = e := by
    rw [map_sub,S.unit h.1,(S.fixes h hz.1 (le_add_of_nonneg_left he.1.1)).1,add_sub_cancel_right]
  have g := S.fixes h hz.1 (le_add_of_nonneg_left he.1.1)
  have i := S.rules.S6c h.1 hz.1 (g.1.trans g.2.symm)
  have a := S.comp h.1 (S.co hz).1 i x
  rw [k,(S.fixes (S.co hz) hx (le_sub_iff_add_le.mpr xz)).1] at a
  exact a

structure Gap (S : Base V) (e f : V) (t l : ℝ) : Prop where
  he : S.Sharp e
  ac : Across S f (U-e)
  ht : 0 < t
  ht' : t ≤ 1
  hl : 0 ≤ l
  gap : l < t
  lo : t • e ≤ S.L e f
  hi : S.L f e ≤ l • f

lemma Gap.hf (g : Gap S e f t l) : S.Sharp f := g.ac.left

include H in
lemma extend (g : Gap S e f t l) (hz : S.Sharp z) (ez : e+z ≤ U) (fz : f+z ≤ U) :
    Compatible S (e+z) e ∧ Compatible S (f+z) f := by
  have hp := S.sharpSum g.he hz ez
  have hq := S.sharpSum g.hf hz fz
  have ac : Across S (f+z) (U-(e+z)) := by
    refine ⟨hq,S.co hp,?_,by rw [show f+z+(U-(e+z))=f+(U-e) by abel];exact g.ac.full⟩
    intro x hx i j
    have ex : E x := ⟨hx,i.trans hq.1.2⟩
    have a := j.trans (sub_le_sub_left (le_add_of_nonneg_left g.he.1.1) U)
    have k := (orthrel hq (show Sub S (f+z) z from ⟨hz,le_add_of_nonneg_left g.hf.1.1⟩)
      ex i).mp (S.orth hz ex a)
    rw [add_sub_cancel_right] at k
    exact g.ac.apart x hx k (j.trans (sub_le_sub_left (le_add_of_nonneg_right hz.1.1) U))
  apply common H g.he g.hf hz ez fz ac g.ht g.ht' g.hl g.gap
  · rw [map_add,overlap2 g.he hz ez g.hf.1 fz,(S.fixes hp hz.1 (le_add_of_nonneg_left g.he.1.1)).1]
    exact add_le_add g.lo le_rfl
  · rw [map_add,overlap2 g.hf hz fz g.he.1 ez,(S.fixes hq hz.1 (le_add_of_nonneg_left g.hf.1.1)).1]
    exact add_le_add g.hi le_rfl

structure Join (S : Base V) (e f v : V) : Prop where
  hv : S.Sharp v
  le : e ≤ v
  right : f ≤ v
  least : ∀ r, S.Sharp r → e ≤ r → f ≤ r → v ≤ r

include H in
lemma join (he : S.Sharp e) (hf : S.Sharp f) : ∃ v, Join S e f v := by
  have h : (2:ℝ)⁻¹ • (e+f) ≤ U := by
    have a := add_le_add he.1.2 hf.1.2
    rw [← two_smul ℝ U] at a
    simpa only [inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] using
      smul_le_smul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 2⁻¹)
  obtain ⟨v,hv,l,k⟩ := cover H (show E ((2:ℝ)⁻¹ • (e+f)) from
    ⟨smul_nonneg (by norm_num) (add_nonneg he.1.1 hf.1.1),h⟩)
  have a := bpos (by norm_num : (0:ℝ) < 2⁻¹) l
  refine ⟨v,hv,(bface hv he.1).mp (Below.trans (bl (le_add_of_nonneg_right hf.1.1)) a),
    (bface hv hf.1).mp (Below.trans (bl (le_add_of_nonneg_left he.1.1)) a),?_⟩
  intro r hr i j
  apply k _ hr
  have b := add_le_add i j
  rw [← two_smul ℝ r] at b
  simpa only [inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] using
    smul_le_smul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 2⁻¹)

lemma sharpMul (hx : S.Sharp x) (hy : S.Sharp y) (c : S.Comm x y) :
    S.Sharp (S.L x y) := by
  refine ⟨S.EL hx.1 hy.1,?_⟩
  rw [← S.comp hx.1 hy.1 c,commuteMaps hy.1 hx.1 (Eq.symm c),hy.2,S.nest hx hx le_rfl]

include H in
lemma block (h : Across S v w) (he : Sub S v e) (c : Compatible S (e+(U-v)) e) :
    w ≤ U-e := by
  obtain ⟨y,hy,wy,k⟩ := (links H h).1 _ (Sub.sub h.left he)
  have i := unpack (S.sharpSum he.1 (S.co h.left)
    ((add_le_add_left he.2 _).trans_eq (add_sub_cancel _ _))) hy
    (by rw [show U-(e+(U-v))=v-e by abel];exact k.le)
  rw [show U-(e+(U-v))=v-e by abel] at i
  have a := c _ i
  have b := sharpMul he.1 i.1 (Eq.symm a)
  have l := S.left he.1.1 i.1.1
  have j := k.most _ ⟨b,l.trans he.2⟩
    ((Eq.symm a).trans_le ((S.left i.1.1 he.1.1).trans (sub_le_self _ (Sub.sub h.left he).1.1.1)))
  have z := S.orth he.1 b.1 (j.trans (sub_le_sub h.left.1.2 le_rfl))
  rw [S.nest he.1 he.1 le_rfl,map_sub,(orthrel h.left he (Sub.sub h.left he).1.1
    (Sub.sub h.left he).2).mpr le_rfl,sub_zero] at z
  exact wy.trans (S.compression_base.kernel he.1 hy.1 z)

lemma bzero (h : Below x (0:V)) (hx : 0 ≤ x) : x = 0 := by
  obtain ⟨t,_,k⟩ := h
  rw [smul_zero] at k
  exact le_antisymm k hx

lemma disjoint (hp : S.Sharp p) (hx : 0 ≤ x) (h : Below x p) (k : Below x (U-p)) :
    x = 0 := by
  obtain ⟨s,hs,a⟩ := h
  obtain ⟨t,ht,b⟩ := k
  have a' := S.fixed hp hx (a.trans (cmp hp.1.1 (show s ≤ s+1 by linarith))) (by linarith)
  have z := S.mono hp.1 b
  rw [a',map_smul,map_sub,S.unit hp.1,hp.2,sub_self,smul_zero] at z
  exact le_antisymm z hx

lemma bsum (hx : 0 ≤ x) (hy : 0 ≤ y) (h : Below a x) (k : Below b y) :
    Below (a+b) (x+y) := by
  obtain ⟨s,hs,i⟩ := h
  obtain ⟨t,ht,j⟩ := k
  exact ⟨s+t,add_nonneg hs ht,by rw [smul_add]; exact add_le_add (i.trans (cmp hx (le_add_of_nonneg_right ht))) (j.trans (cmp hy (le_add_of_nonneg_left hs)))⟩

lemma changeAcross (G : Change V) (hm : S.Sharp p) (hv : S.Sharp v)
    (h : Below (G.go p) v) (k : Below v (G.go p)) (u : Below U (G.go U)) :
    ∃ w, Across S v w ∧ Below (G.go (U-p)) w := by
  obtain ⟨w,hw,i,j⟩ := transport G (S.co hm)
  refine ⟨w,⟨hv,hw,?_,Below.trans u ?_⟩,i⟩
  · intro z hz a b
    have l := bmap G.down (Below.trans (bl a) k)
    have r := bmap G.down (Below.trans (bl b) j)
    rw [G.bg] at l r
    rw [← G.gb z,disjoint hm (posmap G.down hz) l r,map_zero]
  · simpa only [← map_add,add_sub_cancel] using bsum hv.1.1 hw.1.1 h i

lemma splitBelow (hp : S.Sharp p) (hx : 0 ≤ x) (h : Below x p) :
    S.L p x = x ∧ S.L (U-p) x = 0 := by
  obtain ⟨s,hs,k⟩ := h
  have i := S.mono (S.co hp).1 k
  rw [map_smul,cozero hp hp le_rfl,smul_zero] at i
  exact ⟨S.fixed hp hx (k.trans (cmp hp.1.1 (show s ≤ s+1 by linarith))) (by linarith),
    le_antisymm i (S.pos (S.co hp).1 hx)⟩

include H in
theorem global (g : Gap S e f t l) (j : Join S e f v) : S.Central v := by
  have k := extend H g (S.co j.hv) ((add_le_add_left j.le _).trans_eq (add_sub_cancel _ _))
    ((add_le_add_left j.right _).trans_eq (add_sub_cancel _ _))
  have split (x) (hx : 0 ≤ x) (i : Below U x) : S.L v x + S.L (U-v) x = x := by
    obtain ⟨G,rfl⟩ := move H hx i
    obtain ⟨p,hp,o,r⟩ := transport G.rev j.hv
    have a := bmap G.up r
    have b := bmap G.up o
    change Below (G.go p) (G.go (G.back v)) at a
    change Below (G.go (G.back v)) (G.go p) at b
    rw [G.gb] at a b
    obtain ⟨w,hw,h⟩ := changeAcross G hp j.hv a b i
    have wv := le_sub_comm.mp (j.least _ (S.co hw.right)
      (le_sub_comm.mp (block H hw ⟨g.he,j.le⟩ k.1)) (le_sub_comm.mp (block H hw ⟨g.hf,j.right⟩ k.2)))
    obtain ⟨u,z⟩ := splitBelow j.hv (posmap G.up hp.1.1) a
    obtain ⟨u',z'⟩ := splitBelow (S.co j.hv) (posmap G.up (S.co hp).1.1) (Below.trans h (bl wv))
    rw [sub_sub_cancel] at z'
    have eq : G.go U = G.go p + G.go (U-p) := by rw [← map_add,add_sub_cancel]
    rw [eq,map_add,map_add,u,u',z,z',add_zero,zero_add]
  refine ⟨j.hv,fun x => ?_⟩
  obtain ⟨r,hr,k⟩ := OrderUnitSpace.archimedean (-x)
  have h := neg_le_iff_add_nonneg.mp k
  have z : U ≤ x+(r+1) • U := by
    rw [add_smul,one_smul,← add_assoc]
    exact le_add_of_nonneg_left (by simpa [add_comm] using h)
  have a := split _ (OrderUnitSpace.ousUnit_nonneg.trans z) (bl z)
  rw [map_add,map_add,map_smul,map_smul,S.unit j.hv.1,S.unit (S.co j.hv).1,
    add_add_add_comm,← smul_add,add_sub_cancel,add_left_inj] at a
  exact a
end Down
end StepA
end
noncomputable section
open Filter Topology Sequential Sequential.Reconstruction
namespace StepA
attribute [local instance] ordered scaled
variable {V : Type uOct} [OrderUnitSpace V]
local notation "U" => orderUnit V
local notation "E" => orderEffect
open Base
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Down
variable {S : Base V} {p q r d e f a b x y z v w j k : V} {s t l : ℝ} (H : Data S)

lemma lowOther (he : S.Sharp e) (hd : Sub S e d) (hx : E x) (h : S.L e x ≤ d) :
    x ≤ U-(e-d) := by
  have k := (restrict_iff he hd hx).mp h
  rwa [show U-(e-d) = d+(U-e) by abel]

lemma acrossCut (g : Gap S e f t l) (hd : Sub S e d) (hj : Sub S f j)
    (a : j ≤ U-(e-d)) (b : f-j ≤ U-d) : Across S j (U-d) := by
  have k := Sub.sub g.he hd
  refine ⟨hj.1,S.co hd.1,?_,Below.trans g.ac.full ?_⟩
  · intro x hx i r
    have h : E x := ⟨hx,i.trans hj.1.1.2⟩
    apply g.ac.apart x hx (i.trans hj.2)
    apply S.compression_base.kernel g.he h
    have z : S.L x e = 0 := by
      have v := S.rules.S4 hd.1.1 h (S.orth hd.1 h r)
      have u := S.rules.S4 k.1.1 h (S.orth k.1 h (i.trans a))
      rw [map_sub,v,sub_zero] at u
      exact u
    exact S.rules.S4 h g.he.1 z
  · refine ⟨2,by norm_num,?_⟩
    rw [two_smul]
    exact add_le_add (by rw [add_comm];exact sub_le_iff_le_add.mp b)
      ((sub_le_sub_left hd.2 U).trans (le_add_of_nonneg_left hj.1.1.1))

structure Piece (S : Base V) (e f d j : V) (t l : ℝ) : Prop where
  hd : Sub S e d
  hj : Sub S f j
  gap : Gap S d j t l
  a : j ≤ U-(e-d)
  b : f-j ≤ U-d

variable {G : Change V} {M : V →ₗ[ℝ] V}

lemma piece (g : Gap S e f t l) (m : Normal S e f G M) (u : G.go = S.L (S.L e f+(U-e)))
    (hj : Sub S f j) (c : S.Comm (S.L e f) (M j)) : Piece S e f (M j) j t l := by
  have hd := m.sharp hj
  have h := S.EL g.he.1 g.hf.1
  have a : E (S.L e f+(U-e)) := ⟨add_nonneg h.1 (S.co g.he).1.1,
    (add_le_add_left (S.left g.he.1 g.hf.1) _).trans_eq (add_sub_cancel _ _)⟩
  have i := S.addComm hd.1.1 h (S.co g.he).1 a (Eq.symm c)
    (Eq.symm (orthComm hd.1 (S.co g.he).1 (sub_le_sub_left hd.2 U)))
  have eq : S.L e j = S.L (M j) f := by
    rw [← m.eq,u,← show S.L (M j) (S.L e f+(U-e)) = _ from i,map_add,S.nest g.he hd.1 hd.2,
      S.orth hd.1 (S.co g.he).1 (sub_le_sub_left hd.2 U),add_zero]
  have l₁ := lowOther g.he hd hj.1.1 (eq.trans_le (S.left hd.1.1 g.hf.1))
  have l₂ : f-j ≤ U-M j := by
    apply S.compression_base.kernel hd.1 (Sub.sub g.hf hj).1.1
    have k := congrArg (S.L (M j)) eq
    rw [S.nest g.he hd.1 hd.2,S.nest hd.1 hd.1 le_rfl] at k
    rw [map_sub,k,sub_self]
  refine ⟨hd,hj,⟨hd.1,acrossCut g hd hj l₁ l₂,g.ht,g.ht',g.hl,g.gap,?_,?_⟩,l₁,l₂⟩
  · have k := S.mono hd.1.1 g.lo
    rw [map_smul,(S.fixes g.he hd.1.1 hd.2).2,S.nest g.he hd.1 hd.2] at k
    rw [← S.nest g.he hd.1 hd.2 j,eq,S.nest hd.1 hd.1 le_rfl]
    exact k
  · have k := S.mono hj.1.1 g.hi
    rw [map_smul,(S.fixes g.hf hj.1.1 hj.2).2,S.nest g.hf hj.1 hj.2] at k
    exact (S.mono hj.1.1 hd.2).trans k

include H in
lemma abelianStep (g : Gap S e f t l) (m : Normal S e f G M) (u : G.go = S.L (S.L e f+(U-e)))
    (hd : Sub S e d) (c : S.Comm (S.L e f) d) : Compatible S e d := by
  obtain ⟨j,hj,rfl⟩ := m.onto hd
  have p := piece g m u hj c
  have a := (extend H p.gap (Sub.sub g.he hd).1 ((add_sub_cancel _ _).trans_le g.he.1.2)
    (le_sub_iff_add_le.mp p.a)).1
  rwa [add_sub_cancel] at a

/- Successive binary cuts. Each remainder is an effect in the same
   commutant. This needs only the cut at one half. -/
include H in
lemma digit (he : S.Sharp e) (ha : E a) (hx : E x) (xe : x ≤ e) (c : S.Comm a x) :
    ∃ d y, Sub S e d ∧ S.Comm a d ∧ E y ∧ y ≤ e ∧ S.Comm a y ∧
      x = (2:ℝ)⁻¹ • (d+y) := by
  have ht : (0:ℝ) < 2⁻¹ := by norm_num
  have h1 : (2:ℝ)⁻¹ ≤ 1 := by norm_num
  have h := S.realCentral H.cc ht h1
  have k : E ((2:ℝ)⁻¹ • U) := OrderUnitSpace.isEffect_smul_unit ht.le h1
  obtain ⟨d,hd,de,l,r,u⟩ := H.cut hx k (h hx) he xe
  have cd := u a ha c (h ha)
  have cx := u x hx rfl (h hx)
  rw [map_smul,S.unit hd.1] at l
  rw [map_smul,S.unit (S.co hd).1] at r
  have sub : Sub S e d := ⟨hd,de⟩
  have hd' := Sub.sub he sub
  have v := S.mono hd'.1.1 r
  have z : S.L (e-d) (U-d) = e-d :=
    (S.fixes (S.co hd) hd'.1.1 (sub_le_sub he.1.2 le_rfl)).2
  rw [map_smul,z,S.nest (S.co hd) hd'.1 (sub_le_sub he.1.2 le_rfl)] at v
  have m := cutDown he hd de hx xe cx
  have low : (2:ℝ)⁻¹ • d ≤ x := l.trans
    ((le_add_of_nonneg_right (S.pos hd'.1.1 hx.1)).trans_eq m.symm)
  let w := x-(2:ℝ)⁻¹ • d
  have hi : w+w ≤ e := by
    have b := (m.trans_le (add_le_add (S.left hd.1 hx) v))
    have t := add_le_add b b
    unfold w
    calc
      _ = x+x-d := by module
      _ ≤ _ := sub_le_sub t (le_refl d)
      _ = e := by module
  have hw : E ((2:ℝ)⁻¹ • d) := OrderUnitSpace.isEffect_smul ht.le h1 hd.1
  have hw' : E w := diff hx hw low
  have ey : E (w+w) := ⟨add_nonneg hw'.1 hw'.1,hi.trans he.1.2⟩
  have cs := S.rules.commuteMul ha k hd.1 (h ha) cd (Eq.symm (h hd.1))
  change S.Comm a (S.L ((2:ℝ)⁻¹ • U) d) at cs
  rw [S.scalar h] at cs
  have cw := S.commSub ha hx hw low c cs
  exact ⟨d,w+w,sub,cd,ey,hi,S.addComm ha hw' hw' ey cw cw,by unfold w; module⟩

include H in
lemma abelian (g : Gap S e f t l) (m : Normal S e f G M) (u : G.go = S.L (S.L e f+(U-e)))
    (hd : Sub S e d) : S.Comm (S.L e f) d := by
  let D := (LinearMap.id : V →ₗ[ℝ] V) - (S.L d + S.L (U-d))
  have h := S.EL g.he.1 g.hf.1
  have bound (n : ℕ) (x) (hx : E x) (xe : x ≤ e) (cx : S.Comm (S.L e f) x) :
      ‖D x‖ ≤ ((2:ℝ)⁻¹)^n * 3 := by
    induction n generalizing x with
    | zero =>
      rw [pow_zero,one_mul]
      change ‖x-(S.L d x + S.L (U-d) x)‖ ≤ _
      apply (norm_sub_le _ _).trans
      exact (add_le_add (S.nle hx) ((norm_add_le _ _).trans (add_le_add
        (S.nle (S.EL hd.1.1 hx)) (S.nle (S.EL (S.co hd.1).1 hx))))).trans (by norm_num)
    | succ n ih =>
      obtain ⟨r,y,hr,c,hy,ye,cy,eq⟩ := digit H g.he h hx xe cx
      have dr : D r = 0 := sub_eq_zero.mpr ((S.split_iff hd.1 hr.1.1).mpr
        (Eq.symm (abelianStep H g m u hr c d hd)))
      rw [eq,map_smul,map_add,dr,zero_add,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹),
        pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih y hy ye cy) (by norm_num)
  have k := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
    (by norm_num : (2:ℝ)⁻¹ < 1)).mul_const 3
  rw [zero_mul] at k
  have z := le_of_tendsto_of_tendsto tendsto_const_nhds k (Eventually.of_forall
    (fun n => bound n _ h (S.left g.he.1 g.hf.1) rfl))
  exact (S.split_iff hd.1 h).mp (sub_eq_zero.mp (norm_le_zero_iff.mp z))
end Down
end StepA
end
noncomputable section
open Filter Topology Sequential Sequential.Reconstruction
namespace StepA
attribute [local instance] ordered scaled
variable {V : Type uOct} [OrderUnitSpace V]
local notation "U" => orderUnit V
local notation "E" => orderEffect
open Base
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Down
variable {S : Base V} {p q r d e f a b x y z v w j k : V} {s t l : ℝ} (H : Data S)

def Onto (S : Base V) (v p : V) :=
  ∀ d, Sub S p d → ∃ z, S.Central z ∧ z ≤ v ∧ S.L z p = d

lemma part (hp : S.Sharp p) (hd : Sub S p d) (hz : S.Sharp z)
    (l : d ≤ z) (h : z ≤ U-(p-d)) : S.L z p = d := by
  have k := S.orth hz (Sub.sub hp hd).1.1 (le_sub_comm.mp h)
  rwa [map_sub,(S.fixes hz hd.1.1 l).1,sub_eq_zero] at k

include H in
lemma cuts (g : Gap S e f t l) (h : Join S e f v) : Onto S v e ∧ Onto S v f := by
  obtain ⟨G,M,m,u⟩ := normal H g.he g.ac g.ht g.ht' g.lo
  have step (j) (hj : Sub S f j) : ∃ z, S.Central z ∧ z ≤ v ∧ S.L z e = M j ∧ S.L z f = j := by
    have p := piece g m u hj (abelian H g m u (m.sharp hj))
    obtain ⟨z,k⟩ := join H p.hd.1 p.hj.1
    have ed := Sub.sub g.he p.hd
    have fj := Sub.sub g.hf p.hj
    have sub {x y} (hx : Sub S y x) (hy : S.Sharp y) : x ≤ U-(y-x) :=
      le_sub_iff_add_le.mpr ((add_sub_cancel _ _).trans_le hy.1.2)
    exact ⟨z,global H p.gap k,k.least _ h.hv (p.hd.2.trans h.le) (p.hj.2.trans h.right),
      part g.he p.hd k.hv k.le (k.least _ (S.co ed.1) (sub p.hd g.he) p.a),
      part g.hf p.hj k.hv k.right (k.least _ (S.co fj.1) (le_sub_comm.mp p.b) (sub p.hj g.hf))⟩
  constructor
  · intro d hd
    obtain ⟨j,hj,rfl⟩ := m.onto hd
    obtain ⟨z,hz,zv,k,_⟩ := step j hj
    exact ⟨z,hz,zv,k⟩
  · intro j hj
    obtain ⟨z,hz,zv,_,k⟩ := step j hj
    exact ⟨z,hz,zv,k⟩

lemma centralComm (hz : S.Central z) (hx : E x) : S.Comm x z :=
  (S.split_iff hz.1 hx).mp (hz.2 x).symm

include H in
lemma pass (he : S.Sharp e) (h : Across S p (U-e)) (o : Onto S v e) : Onto S v p := by
  have C := project H he h
  intro d hd
  obtain ⟨y,hy,a,b⟩ := C.forth d hd
  obtain ⟨z,hz,zv,l⟩ := o y hy
  have hp := h.left
  have k : Sub S p (S.L z p) := ⟨sharpMul hz.1 hp (Eq.symm (centralComm hz hp.1)),
    (Eq.symm (centralComm hz hp.1)).trans_le (S.left hp.1 hz.1.1)⟩
  have i := (b d hd).mpr le_rfl
  have j := S.left hz.1.1 he.1
  rw [l] at j
  have g : S.L e (S.L z p) = S.L z (S.L e p) := commuteMaps he.1 hz.1.1 (centralComm hz he.1) _
  refine ⟨z,hz,zv,le_antisymm ((b _ k).mp (g.trans_le
    ((S.mono hz.1.1 (S.left he.1 hp.1)).trans_eq l))) (C.reflect hd k ?_)⟩
  rw [g]
  exact ((S.fixes hz.1 (S.EL he.1 hd.1.1) (i.trans j)).1.symm.trans_le
    (S.mono hz.1.1 (S.mono he.1 hd.2)))

include H in
lemma otherApart (he : S.Sharp e) (hf : S.Sharp f) (h : Join S e f v) :
    Apart (v-e) (U-f) := by
  intro x hx i j
  have he' := Sub.sub h.hv (show Sub S v e from ⟨he,h.le⟩)
  obtain ⟨r,hr,a,b⟩ := cover H (show E x from ⟨hx,i.trans he'.1.1.2⟩)
  have k := b _ he'.1 i
  have l := b _ (S.co hf) j
  have m := h.least _ (S.co hr) (le_sub_comm.mp (k.trans (sub_le_sub h.hv.1.2 le_rfl))) (le_sub_comm.mp l)
  exact disjoint h.hv hx (bl (i.trans he'.2)) (bl (a.trans (le_sub_comm.mp m)))

lemma otherFull (g : Gap S e f t l) (h : Join S e f v) {n : ℝ}
    (hn : 1 ≤ n) (b : e ≤ l • f + n • (U-f)) : Below U (v-e+(U-f)) := by
  have k := b.trans (add_le_add (smul_le_smul_of_nonneg_left g.hf.1.2 g.hl) le_rfl)
  have i : (1-l) • U ≤ U-e+n • (U-f) := by
    rw [sub_smul,one_smul]
    have r := add_le_add_left (sub_le_sub_left k U) (n • (U-f))
    rwa [show U-(l • U + n • (U-f))+n • (U-f) = U-l • U by abel] at r
  have j := sub_le_sub_left h.right U
  refine Below.trans (bpos (sub_pos.mpr (g.gap.trans_le g.ht')) i) ⟨n+1,by linarith,?_⟩
  calc
    _ = (v-e)+(U-v)+n • (U-f) := by abel
    _ ≤ (n+1) • (v-e)+(U-f)+n • (U-f) :=
      add_le_add (add_le_add ((one_smul ℝ (v-e)).symm.trans_le
        (cmp (sub_nonneg.mpr h.le) (by linarith))) j) le_rfl
    _ = _ := by module

include H in
lemma otherCuts (g : Gap S e f t l) (h : Join S e f v) {n : ℝ}
    (hn : 1 ≤ n) (b : e ≤ l • f + n • (U-f)) :
    Onto S v (v-e) ∧ Onto S v (v-f) := by
  have k := otherFull g h hn b
  have h' : Join S f e v := ⟨h.hv,h.right,h.le,fun r hr i j => h.least r hr j i⟩
  obtain ⟨i,j⟩ := cuts H g h
  exact ⟨pass H g.hf ⟨minus h.hv g.he h.le,S.co g.hf,otherApart H g.he g.hf h,k⟩ j,
    pass H g.he ⟨minus h.hv g.hf h.right,S.co g.he,otherApart H g.hf g.he h',
      by rwa [show v-f+(U-e)=v-e+(U-f) by abel]⟩ i⟩
end Down
end StepA
end
noncomputable section
open Filter Topology Sequential Sequential.Reconstruction
namespace StepA
attribute [local instance] ordered scaled
variable {V : Type uOct} [OrderUnitSpace V]
local notation "U" => orderUnit V
local notation "E" => orderEffect
open Base
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Down
variable {S : Base V} {p q r d e f a b x y z v w j k : V} {s t l : ℝ} (H : Data S)
def RelCentral (S : Base V) (v z : V) :=
  Sub S v z ∧ ∀ x, E x → x ≤ v → S.Comm x z

lemma RelCentral.cut (hz : RelCentral S v z) (hx : Sub S v x) :
    Sub S x (S.L z x) ∧ S.L z x ≤ z :=
  ⟨⟨sharpMul hz.1.1 hx.1 (Eq.symm (hz.2 _ hx.1.1 hx.2)),
    (Eq.symm (hz.2 _ hx.1.1 hx.2)).trans_le (S.left hx.1.1 hz.1.1.1)⟩,
    S.left hz.1.1.1 hx.1.1⟩

lemma RelCentral.sub (hv : S.Sharp v) (hz : RelCentral S v z) : RelCentral S v (v-z) :=
  ⟨Sub.sub hv hz.1,fun _ hx l => S.commSub hx hv.1 hz.1.1.1 hz.1.2 (fixesComm hv hx l) (hz.2 _ hx l)⟩

lemma RelCentral.inter (hz : RelCentral S v z) (hw : RelCentral S v w) :
    RelCentral S v (S.L z w) := by
  have k := hz.cut hw.1
  exact ⟨⟨k.1.1,k.2.trans hz.1.2⟩,fun x hx l => S.rules.commuteMul hx hz.1.1.1 hw.1.1.1
    (hz.2 _ hx l) (hw.2 _ hx l) (hw.2 _ hz.1.1.1 hz.1.2)⟩

def Detect (S : Base V) (v p : V) :=
  ∀ z, RelCentral S v z → S.L z p = 0 → z = 0

lemma detects (g : Gap S e f t l) (h : Join S e f v) : Detect S v e ∧ Detect S v f := by
  have both (z) (hz : RelCentral S v z) (a : S.L z e = 0) (b : S.L z f = 0) : z = 0 := by
    have k := h.least _ (S.co hz.1.1) (S.compression_base.kernel hz.1.1 g.he.1 a)
      (S.compression_base.kernel hz.1.1 g.hf.1 b)
    exact disjoint h.hv hz.1.1.1.1 (bl hz.1.2) (bl (le_sub_comm.mp k))
  constructor
  · intro z hz a
    have k := hz.cut ⟨g.hf,h.right⟩
    have j := le_sub_comm.mp (S.compression_base.kernel hz.1.1 g.he.1 a)
    exact both z hz a (g.ac.apart _ k.1.1.1.1 k.1.2 (k.2.trans j))
  · intro z hz b
    have k := hz.cut ⟨g.he,h.le⟩
    have i := S.mono hz.1.1.1 g.lo
    rw [map_smul,commuteMaps hz.1.1.1 g.he.1 (Eq.symm (hz.2 _ g.he.1 h.le)),b,map_zero] at i
    exact both z hz (bzero (bpos g.ht i) k.1.1.1.1) b

include H in
lemma gapApart (g : Gap S e f t l) : Apart e f := by
  intro x hx a b
  obtain ⟨r,hr,xr,k⟩ := cover H (show E x from ⟨hx,a.trans g.he.1.2⟩)
  have i := S.mono hr.1 g.hi
  rw [S.nest g.hf hr (k _ g.hf b),map_smul,(S.fixes g.hf hr.1 (k _ g.hf b)).2,
    (S.fixes g.he hr.1 (k _ g.he a)).2] at i
  have j := sub_nonpos.mpr i
  rw [show r-l • r = (1-l) • r by module] at j
  have ht := sub_pos.mpr (g.gap.trans_le g.ht')
  have z := (smul_eq_zero.mp (le_antisymm j (smul_nonneg ht.le hr.1.1))).resolve_left ht.ne'
  exact le_antisymm (xr.trans_eq z) hx

lemma detectCo (hv : S.Sharp v) (hp : Sub S v p) (hq : Sub S v q)
    (a : Apart p q) (d : Detect S v q) : Detect S v (v-p) := by
  intro z hz k
  have i := (orthrel hv (Sub.sub hv hp) hz.1.1.1 hz.1.2).mp
    (S.rules.S4 hz.1.1.1 (Sub.sub hv hp).1.1 k)
  rw [sub_sub_cancel] at i
  have u := hz.cut hq
  exact d z hz (a _ u.1.1.1.1 (u.2.trans i) u.1.2)

lemma uniqueLe (hv : S.Sharp v) (hp : Sub S v p) (d : Detect S v p)
    (hz : RelCentral S v z) (hw : RelCentral S v w) (h : S.L z p = S.L w p) : z ≤ w := by
  have k := hw.sub hv
  have a := hz.inter k
  have i : S.L z (v-w) = 0 := by
    apply d _ a
    rw [← S.comp hz.1.1.1 k.1.1.1 (k.2 _ hz.1.1.1 hz.1.2),
      commuteMaps hz.1.1.1 k.1.1.1 (k.2 _ hz.1.1.1 hz.1.2),h]
    exact (orthrel hv k.1 (hw.cut hp).1.1.1 ((hw.cut hp).2.trans hw.1.2)).mpr
      (by rw [sub_sub_cancel];exact (hw.cut hp).2)
  have l := (orthrel hv hz.1 k.1.1.1 k.1.2).mp i
  simpa only [sub_sub_cancel] using sub_le_sub_left l v

lemma unique (hv : S.Sharp v) (hp : Sub S v p) (d : Detect S v p)
    (hz : RelCentral S v z) (hw : RelCentral S v w) (h : S.L z p = S.L w p) : z = w :=
  le_antisymm (uniqueLe hv hp d hz hw h) (uniqueLe hv hp d hw hz h.symm)
end Down
end StepA
end
noncomputable section
open Filter Topology Sequential Sequential.Reconstruction
namespace StepA
attribute [local instance] ordered scaled
variable {V : Type uOct} [OrderUnitSpace V]
local notation "U" => orderUnit V
local notation "E" => orderEffect
open Base
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Down
variable {S : Base V} {p q r d e f a b x y z v w j k : V} {s t l : ℝ} (H : Data S)
open Corner
variable (hv : S.Sharp v)
def inside (hx : E x) (h : x ≤ v) : W hv := ⟨x,(S.fixes hv hx h).1⟩

lemma valSub (H : Data S) {x : W hv} (hx : (setting hv H).Sharp x) : Sub S v (x : V) :=
  ⟨(sharp hv H).mp hx,hx.1.2⟩

lemma rel (H : Data S) {z : W hv} (hz : (setting hv H).Central z) :
    RelCentral S v (z : V) := by
  refine ⟨valSub hv H hz.1,?_⟩
  intro x hx h
  have k : E (inside hv hx h) := ⟨hx.1,h⟩
  have i := congrArg Subtype.val (show (setting hv H).L (inside hv hx h) z =
    (setting hv H).L z (inside hv hx h) from centralComm hz k)
  rw [Corner.map hv H k hz.1.1,Corner.map hv H hz.1.1 k] at i
  exact i

lemma cen (H : Data S) {z : W hv} (hz : RelCentral S v (z : V)) :
    (setting hv H).Central z := by
  have k := (sharp hv H).mpr hz.1.1
  refine ⟨k,?_⟩
  let T := setting hv H
  apply Base.extE (A := T.L z + T.L (orderUnit (W hv)-z)) (B := LinearMap.id)
  intro x hx
  apply Eq.symm
  apply (T.split_iff k hx).mpr
  apply Subtype.ext
  rw [Corner.map hv H hx k.1,Corner.map hv H k.1 hx]
  exact hz.2 _ (eff hv hx) hx.2

lemma bij (H : Data S) {x : W hv} (hx : (setting hv H).Sharp x)
    (o : Onto S v (x : V)) (det : Detect S v (x : V)) :
    ∀ d, (setting hv H).Sharp d → d ≤ x →
      ∃! z, (setting hv H).Central z ∧ (setting hv H).L z x = d := by
  intro d hd dx
  obtain ⟨z,hz,h,k⟩ := o _ ⟨(sharp hv H).mp hd,dx⟩
  let w := inside hv hz.1.1 h
  have c : (setting hv H).Central w :=
    cen hv H ⟨⟨hz.1,h⟩,fun _ ha _ => centralComm hz ha⟩
  refine ⟨w,⟨c,Subtype.ext ((Corner.map hv H c.1.1 hx.1).trans k)⟩,?_⟩
  rintro y ⟨hy,i⟩
  apply Subtype.ext
  apply unique hv (valSub hv H hx) det (rel hv H hy) (rel hv H c)
  exact (Corner.map hv H hy.1.1 hx.1).symm.trans ((congrArg Subtype.val i).trans k.symm)

lemma selected (H : Data S) {x : W hv} (hx : (setting hv H).Sharp x)
    (o : Onto S v (x : V)) (det : Detect S v (x : V))
    (oc : Onto S v (v-(x : V))) (dc : Detect S v (v-(x : V))) :
    (setting hv H).Selected x :=
  ⟨hx,bij hv H hx o det,bij hv H ((setting hv H).co hx) oc dc⟩

include H in
theorem selection (g : Gap S e f t l) (h : Join S e f v) {n : ℝ}
    (hn : 1 ≤ n) (b : e ≤ l • f + n • (U-f)) :
    ¬(setting h.hv H).NoGap := by
  obtain ⟨i,j⟩ := cuts H g h
  obtain ⟨k,r⟩ := otherCuts H g h hn b
  obtain ⟨a,c⟩ := detects g h
  have he : Sub S v e := ⟨g.he,h.le⟩
  have hf : Sub S v f := ⟨g.hf,h.right⟩
  have m := gapApart H g
  let x := inside h.hv g.he.1 h.le
  let y := inside h.hv g.hf.1 h.right
  have hx : (setting h.hv H).Sharp x := (sharp h.hv H).mpr g.he
  have hy : (setting h.hv H).Sharp y := (sharp h.hv H).mpr g.hf
  have sx := selected h.hv H hx i a k (detectCo h.hv he hf m c)
  have sy := selected h.hv H hy j c r (detectCo h.hv hf he m.flip a)
  intro ng
  apply g.gap.not_ge
  exact ng x y t l sx sy (g.lo.trans_eq (Corner.map h.hv H hx.1 hy.1).symm)
    ((Corner.map h.hv H hy.1 hx.1).trans_le g.hi)
end Down
end StepA
end
noncomputable section
open Filter Topology Sequential Sequential.Reconstruction
namespace StepA
attribute [local instance] ordered scaled
variable {V : Type uOct} [OrderUnitSpace V]
local notation "U" => orderUnit V
local notation "E" => orderEffect
open Base
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Down
variable {S : Base V} {p q r d e f a b x y z v w j k : V} {s t l : ℝ} (H : Data S)

/- The strict witness by order bounds only: no state is used.
   `tilt` turns a bound on a compression into a bound on the elements, after moving
   one sharp by a binary filter. -/
lemma Rco (hp : S.Sharp p) (hs : 1 ≤ s) : S.R p s (U-p) = U-p := (S.axisP (S.co hp) hs).2

lemma Rself (hp : S.Sharp p) (hs : 1 ≤ s) : S.R p s p = s⁻¹ • p := by
  have a := S.unit (axisE (S.co hp).1 hs)
  have b := Rco hp hs
  have c : S.R p s p = S.R p s U - S.R p s (U-p) := by rw [← map_sub, sub_sub_cancel]
  rw [c,b]
  change S.L (axis (U-p) s⁻¹) U - (U-p) = s⁻¹ • p
  rw [a]
  unfold axis
  rw [sub_sub_cancel]
  module

lemma tilt (hp : S.Sharp p) (hq : S.Sharp q) {s C : ℝ} (hs : 1 < s) (hC : 0 ≤ C)
    (hc : S.ScalarCentral s⁻¹) (h : S.L q p ≤ C • q) :
    ∃ r, S.Sharp r ∧ S.R p s q ≤ r ∧ r ≤ s • S.R p s q ∧
      p ≤ (s*C) • r + (s/(s-1)) • (U-r) := by
  obtain ⟨r,hr,lo,hi⟩ := S.back hp hq hs.le hc
  refine ⟨r,hr,lo,hi,?_⟩
  have s0 : 0 < s := by linarith
  have τ0 : 0 < s-1 := by linarith
  have a1 : S.T p s r ≤ s • q := by
    have k := S.Tmono hp hs.le hi
    rwa [map_smul,(S.invert hp hs.le hc q).1] at k
  have a2 : q ≤ S.T p s r := by
    have k := S.Tmono hp hs.le lo
    rwa [(S.invert hp hs.le hc q).1] at k
  have a3 : S.T p s r ≤ U + (s-1) • p := by
    have k := S.Tmono hp hs.le hr.1.2
    rwa [S.Tunit hp hs.le] at k
  have w0 : 0 ≤ S.T p s r - q := sub_nonneg.mpr a2
  have w1 : S.T p s r - q ≤ (s-1) • q := by
    rw [sub_le_iff_le_add]
    exact a1.trans_eq (by module)
  have w2 : S.L q (S.T p s r - q) = S.T p s r - q := S.fixed hq w0 w1 τ0
  have w3 : S.T p s r - q ≤ (s-1) • p + (U-q) := by
    rw [sub_le_iff_le_add]
    exact a3.trans_eq (by module)
  have w4 : S.T p s r - q ≤ ((s-1)*C) • q := by
    have k := S.mono hq.1 w3
    rw [w2,map_add,map_smul,map_sub,S.unit hq.1,hq.2,sub_self,add_zero] at k
    exact k.trans ((smul_le_smul_of_nonneg_left h τ0.le).trans_eq (smul_smul _ _ _))
  have a4 : S.T p s r ≤ (1+(s-1)*C) • q :=
    (sub_le_iff_le_add.mp w4).trans_eq (by module)
  have a5 : r ≤ (1+(s-1)*C) • S.R p s q := by
    have k := S.Rmono hp hs.le a4
    rwa [(S.invert hp hs.le hc r).2,map_smul] at k
  have κ0 : 0 < 1+(s-1)*C := add_pos_of_pos_of_nonneg one_pos (mul_nonneg τ0.le hC)
  have eU : s • S.R p s U = s • U - (s-1) • p := by
    change s • S.L (axis (U-p) s⁻¹) U = _
    rw [S.unit (axisE (S.co hp).1 hs.le)]
    unfold axis
    rw [sub_sub_cancel,smul_add,smul_inv_smul₀ s0.ne']
    module
  have a6 : s • S.R p s q ≤ s • U - (s-1) • p :=
    (smul_le_smul_of_nonneg_left (S.Rmono hp hs.le hq.1.2) s0.le).trans_eq eU
  have a7 : s • r ≤ (1+(s-1)*C) • (s • U - (s-1) • p) :=
    ((smul_le_smul_of_nonneg_left a5 s0.le).trans_eq (smul_comm _ _ _)).trans
      (smul_le_smul_of_nonneg_left a6 κ0.le)
  have hn : (s/(s-1))*(s-1) = s := div_mul_cancel₀ _ τ0.ne'
  generalize s/(s-1) = n at hn ⊢
  have hk : (1+(s-1)*C)*(s-1)*n = (1+(s-1)*C)*s := by linear_combination (1+(s-1)*C) * hn
  have e1 : ((1+(s-1)*C)*(s-1)) • ((s*C) • r + n • (U-r)) =
      ((1+(s-1)*C)*(s-1)*(s*C)) • r + ((1+(s-1)*C)*s) • (U-r) := by
    rw [smul_add,smul_smul,smul_smul,hk]
  have key : ((1+(s-1)*C)*(s-1)) • p ≤ ((1+(s-1)*C)*(s-1)) • ((s*C) • r + n • (U-r)) := by
    rw [e1,← sub_nonneg]
    have id : ((1+(s-1)*C)*(s-1)*(s*C)) • r + ((1+(s-1)*C)*s) • (U-r)
        - ((1+(s-1)*C)*(s-1)) • p =
        ((1+(s-1)*C) • (s • U - (s-1) • p) - s • r) + ((s-1)*C*((s-1)*C)*s) • r := by module
    rw [id]
    exact add_nonneg (sub_nonneg.mpr a7)
      (smul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg τ0.le hC) (mul_nonneg τ0.le hC)) s0.le) hr.1.1)
  have m0 : 0 < (1+(s-1)*C)*(s-1) := mul_pos κ0 τ0
  have fin := smul_le_smul_of_nonneg_left key (inv_pos.mpr m0).le
  rwa [inv_smul_smul₀ m0.ne',inv_smul_smul₀ m0.ne'] at fin

include H in
lemma strict (hp : S.Sharp p) (hq : S.Sharp q) (h : ‖S.L q p‖ < ‖S.L p q‖) :
    ∃ e f t l, e ≠ 0 ∧ Gap S e f t l ∧ ∃ n : ℝ, 1 ≤ n ∧ e ≤ l • f + n • (U-f) := by
  have cen : ∀ c : ℝ, 0 < c → c ≤ 1 → S.ScalarCentral c := fun c a b => S.realCentral H.cc a b
  obtain ⟨C,hCe⟩ : ∃ C, C = ‖S.L q p‖ := ⟨_,rfl⟩
  obtain ⟨D,hDe⟩ : ∃ D, D = ‖S.L p q‖ := ⟨_,rfl⟩
  rw [← hCe,← hDe] at h
  have C0 : 0 ≤ C := hCe ▸ norm_nonneg _
  have D0 : 0 < D := C0.trans_lt h
  have qp : S.L q p ≤ C • q := by
    have a := (S.fixes hq (S.EL hq.1 hp.1) (S.left hq.1 hp.1)).1
    have b := S.mono hq.1 (S.le_norm (S.L q p))
    rw [a,map_smul,S.unit hq.1,← hCe] at b
    exact b
  -- first filter
  obtain ⟨s1,hs1,g1⟩ : ∃ s : ℝ, 1 < s ∧ s*C*s < D := by
    have k : 0 < C+D := by linarith
    have hsk : 2*D/(C+D)*(C+D) = 2*D := div_mul_cancel₀ _ k.ne'
    refine ⟨2*D/(C+D),?_,?_⟩
    · rw [lt_div_iff₀ k]
      linarith
    · generalize 2*D/(C+D) = s at hsk ⊢
      by_contra hge
      have m := mul_le_mul_of_nonneg_right (not_lt.mp hge) (mul_pos k k).le
      have e : s*C*s*((C+D)*(C+D)) = 4*D*D*C := by
        linear_combination (C*(s*(C+D)+2*D)) * hsk
      nlinarith [mul_pos D0 (mul_pos (sub_pos.mpr h) (sub_pos.mpr h))]
  have s10 : 0 < s1 := by linarith
  have c1 := cen s1⁻¹ (inv_pos.mpr s10) (inv_le_one_of_one_le₀ hs1.le)
  obtain ⟨f,hf,flo,fhi,pb⟩ := tilt hp hq hs1 C0 c1 qp
  have a1 : s1⁻¹ • S.L p q ≤ S.L p f := by
    have k := S.PT hp hs1.le (S.R p s1 q)
    rw [(S.invert hp hs1.le c1 q).1] at k
    rw [k,inv_smul_smul₀ s10.ne']
    exact S.mono hp.1 flo
  have ea : E (S.L p f) := S.EL hp.1 hf.1
  have na : D/s1 ≤ ‖S.L p f‖ := by
    have k := S.nmono (smul_nonneg (inv_pos.mpr s10).le (S.pos hp.1 hq.1.1)) a1
    rwa [norm_smul,Real.norm_of_nonneg (inv_pos.mpr s10).le,← hDe,inv_mul_eq_div] at k
  have g1' : s1*C < D/s1 := by
    rw [lt_div_iff₀ s10]
    exact g1
  obtain ⟨t,ht⟩ : ∃ t, t = (s1*C + D/s1)/2 := ⟨_,rfl⟩
  have l0 : 0 ≤ s1*C := mul_nonneg s10.le C0
  have tl : s1*C < t := by rw [ht]; linarith
  have tu : t < D/s1 := by rw [ht]; linarith
  have t0 : 0 < t := l0.trans_lt tl
  obtain ⟨d,hd,dn,dp,td⟩ := H.witness ea hp (S.left hp.1 hf.1) t0 (tu.trans_le na)
  have t1 : t ≤ 1 := (tu.trans_le na).le.trans (S.nle ea)
  have lo1 : t • d ≤ S.L d f := by
    have k := S.mono hd.1 td
    rwa [map_smul,hd.2,S.nest hp hd dp f] at k
  obtain ⟨l1,hl1⟩ : ∃ l1, l1 = s1*C := ⟨_,rfl⟩
  rw [← hl1] at l0 tl pb
  have n1 : 1 ≤ s1/(s1-1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  generalize s1/(s1-1) = n at n1 pb
  have db : d ≤ l1 • f + n • (U-f) := dp.trans pb
  -- second filter
  obtain ⟨s2,hs2,g2⟩ : ∃ s : ℝ, 1 < s ∧ s*(1-t+l1) < 1 := by
    have k : 0 < 2-(t-l1) := by linarith
    refine ⟨2/(2-(t-l1)),?_,?_⟩
    · rw [lt_div_iff₀ k]
      linarith
    · rw [div_mul_eq_mul_div,div_lt_iff₀ k]
      linarith
  have s20 : 0 < s2 := by linarith
  have c2 := cen s2⁻¹ (inv_pos.mpr s20) (inv_le_one_of_one_le₀ hs2.le)
  have dq : S.L d (U-f) ≤ (1-t) • d := by
    rw [map_sub,S.unit hd.1,sub_smul,one_smul]
    exact sub_le_sub_left lo1 d
  have hf' := S.co hf
  obtain ⟨r,hr,rlo,rhi,fb⟩ := tilt hf' hd hs2 (by linarith : 0 ≤ 1-t) c2 dq
  have n2 : 1 ≤ s2/(s2-1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  generalize s2/(s2-1) = n' at n2 fb
  have rn : r ≠ 0 := by
    intro z
    rw [z] at rlo
    have k := le_antisymm rlo (S.Rpos hf' hs2.le hd.1.1)
    have m := (S.invert hf' hs2.le c2 d).1
    rw [k,map_zero] at m
    exact dn m.symm
  have hRf : S.R (U-f) s2 f = f := by
    have k := Rco hf' hs2.le
    rwa [sub_sub_cancel] at k
  have rb : r ≤ (s2*l1) • f + n • (U-f) := by
    have k := S.Rmono hf' hs2.le db
    rw [map_add,map_smul,map_smul,Rself hf' hs2.le,hRf] at k
    have e : s2 • (l1 • f + n • s2⁻¹ • (U-f)) = (s2*l1) • f + n • (U-f) := by
      rw [smul_comm n s2⁻¹,smul_add,smul_inv_smul₀ s20.ne',smul_smul]
    exact rhi.trans ((smul_le_smul_of_nonneg_left k s20.le).trans_eq e)
  have A0 : 0 ≤ s2*(1-t) := mul_nonneg s20.le (by linarith)
  have L0 : 0 ≤ s2*l1 := mul_nonneg s20.le l0
  have gap : s2*l1 < 1-s2*(1-t) := by linarith
  have T0 : 0 < 1-s2*(1-t) := L0.trans_lt gap
  have T1 : 1-s2*(1-t) ≤ 1 := by linarith
  have fl := sub_le_comm.mp fb
  have lo2 : (1-s2*(1-t)) • r ≤ S.L r f := by
    have k := S.mono hr.1 fl
    rw [map_sub,map_add,map_smul,map_smul,map_sub,S.unit hr.1,hr.2,sub_self,smul_zero,add_zero] at k
    exact (show (1-s2*(1-t)) • r = r - (s2*(1-t)) • r by module).le.trans k
  have k1 : (1-s2*(1-t)) • U ≤ f + n' • (U-r) := by
    rw [← sub_nonneg]
    have id : f + n' • (U-r) - (1-s2*(1-t)) • U =
        (f - (U - ((s2*(1-t)) • r + n' • (U-r)))) + (s2*(1-t)) • (U-r) := by module
    rw [id]
    exact add_nonneg (sub_nonneg.mpr fl) (smul_nonneg A0 (SupportA.compl hr.1).1)
  have k2 : f + n' • (U-r) ≤ n' • (f + (U-r)) := by
    rw [← sub_nonneg]
    have id : n' • (f + (U-r)) - (f + n' • (U-r)) = (n'-1) • f := by module
    rw [id]
    exact smul_nonneg (by linarith) hf.1.1
  have k3 : U ≤ ((1-s2*(1-t))⁻¹ * n') • (f + (U-r)) := by
    have m := smul_le_smul_of_nonneg_left (k1.trans k2) (inv_pos.mpr T0).le
    rwa [inv_smul_smul₀ T0.ne',smul_smul] at m
  -- remove the common part of f and U-r
  obtain ⟨v,jv⟩ := join H hf' hr
  have hm : S.Sharp (U-v) := S.co jv.hv
  have mf : U-v ≤ f := sub_le_comm.mp jv.le
  have mr : U-v ≤ U-r := sub_le_sub_left jv.right U
  have hg : S.Sharp (f-(U-v)) := minus hf hm mf
  have gf : f-(U-v) ≤ f := sub_le_self _ hm.1.1
  have ac : Across S (f-(U-v)) (U-r) := by
    refine ⟨hg,S.co hr,?_,?_⟩
    · intro x hx i j
      have ex : E x := ⟨hx,i.trans hg.1.2⟩
      obtain ⟨dd,hdd,xd,-,least,-⟩ := S.supportSplit (y := 0) H.sc H.cc ex
        OrderUnitSpace.isEffect_zero (map_zero _)
      have d1 : dd ≤ f := least f hf (i.trans gf)
      have d2 : dd ≤ U-r := least _ (S.co hr) j
      have d3 : v ≤ U-dd := jv.least _ (S.co hdd) (sub_le_sub_left d1 U) (le_sub_comm.mp d2)
      have d4 : x ≤ U-v := xd.trans (le_sub_comm.mp d3)
      have d5 : x ≤ U-(U-v) := i.trans (sub_le_sub_right hf.1.2 _)
      exact disjoint hm hx (bl d4) (bl d5)
    · refine ⟨(1-s2*(1-t))⁻¹ * n' * 2,?_,?_⟩
      · exact mul_nonneg (mul_nonneg (inv_pos.mpr T0).le (by linarith)) (by norm_num)
      · have m : f + (U-r) ≤ (2:ℝ) • (f-(U-v) + (U-r)) := by
          rw [← sub_nonneg]
          have id : (2:ℝ) • (f-(U-v) + (U-r)) - (f + (U-r)) =
              (f-(U-v)) + ((U-r) - (U-v)) := by module
          rw [id]
          exact add_nonneg hg.1.1 (sub_nonneg.mpr mr)
        exact k3.trans ((smul_le_smul_of_nonneg_left m
          (mul_nonneg (inv_pos.mpr T0).le (by linarith))).trans_eq (smul_smul _ _ _))
  have lo3 : (1-s2*(1-t)) • r ≤ S.L r (f-(U-v)) := by
    rw [map_sub,S.orth hr hm.1 mr,sub_zero]
    exact lo2
  have hi3 : S.L (f-(U-v)) r ≤ (s2*l1) • (f-(U-v)) := by
    have a := S.mono hf.1 rb
    rw [map_add,map_smul,map_smul,map_sub,S.unit hf.1,hf.2,sub_self,smul_zero,add_zero] at a
    have b := S.mono hg.1 a
    rwa [S.nest hf hg gf,map_smul,(S.fixes hf hg.1 gf).2] at b
  have bound : r ≤ (s2*l1) • (f-(U-v)) + n • (U-(f-(U-v))) := by
    refine rb.trans ?_
    rw [← sub_nonneg]
    have id : (s2*l1) • (f-(U-v)) + n • (U-(f-(U-v))) - ((s2*l1) • f + n • (U-f)) =
        (n - s2*l1) • (U-v) := by module
    rw [id]
    exact smul_nonneg (by linarith) hm.1.1
  exact ⟨r,f-(U-v),1-s2*(1-t),s2*l1,rn,⟨hr,ac,T0,T1,L0,gap,lo3,hi3⟩,n,n1,bound⟩

theorem strictWitness (S : Setting V) (h : ¬S.N) :
    ∃ e f t l, e ≠ 0 ∧ Gap S.toBase e f t l ∧
      ∃ n : ℝ, 1 ≤ n ∧ e ≤ l • f + n • (orderUnit V-f) := by
  have H : Data S.toBase := ⟨S.SC,S.CC⟩
  unfold Base.N at h
  push Not at h
  obtain ⟨p,q,hp,hq,ne⟩ := h
  rcases lt_or_gt_of_ne ne with k | k
  · exact strict H hq hp k
  · exact strict H hp hq k

theorem halfA :
    (∀ (W : Type uOct) [OrderUnitSpace W] (T : Setting W), orderUnit W ≠ 0 → T.NoGap) →
    ∀ (V : Type uOct) [OrderUnitSpace V] (S : Setting V), S.N := by
  intro B V _ S
  by_contra h
  obtain ⟨e,f,t,l,hn,g,n,h1,b⟩ := strictWitness S h
  have H : Data S.toBase := ⟨S.SC,S.CC⟩
  obtain ⟨v,j⟩ := join H g.he g.hf
  have nz : v ≠ 0 := fun k => hn (le_antisymm (j.le.trans_eq k) g.he.1.1)
  exact selection H g j h1 b (B _ _ (fun z => nz (congrArg Subtype.val z)))
end Down
end StepA
end
