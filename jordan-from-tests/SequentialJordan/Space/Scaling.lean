/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import SequentialJordan.EffectAlgebra

/-!
# Scalars on an effect algebra

`Action E` lets the numbers in `[0,1]` act on an effect algebra `E`. A scalar above 0 can be cancelled,
and every effect below `r • 1` is `r` times an effect (`onto`).
-/

@[expose] public section

universe uOct
noncomputable section
open TauCeti TauCeti.EffectAlgebra
namespace Bridge
abbrev I := Set.Icc (0 : ℝ) 1
def Valid (r : ℝ) := 0 ≤ r ∧ r ≤ 1
def extend {E : Type uOct} (f : I → E → E) (r : ℝ) : E → E :=
  if h : r ∈ Set.Icc (0:ℝ) 1 then f ⟨r,h⟩ else id
def Sum {E : Type uOct} [EffectAlgebra E] (x y z : E) := ∃ h : Orth x y, oplus h = z

class Action (E : Type uOct) [EffectAlgebra E] where
  act : I → E → E
  add : ∀ {r t : ℝ}, Valid r → Valid t → r+t ≤ 1 → ∀ x,
    Sum (extend act r x) (extend act t x) (extend act (r+t) x)
  mul : ∀ {r t : ℝ}, Valid r → Valid t → ∀ x,
    extend act r (extend act t x) = extend act (r*t) x
  zero : ∀ x, extend act 0 x = 0
  one : ∀ x, extend act 1 x = x
  dist : ∀ {r : ℝ}, Valid r → ∀ {x y z}, Sum x y z →
    Sum (extend act r x) (extend act r y) (extend act r z)

variable {E : Type uOct} [EffectAlgebra E]
variable {a b c x y z : E} {r t : ℝ}
lemma Sum.symm (h : Sum a b c) : Sum b a c := by
  obtain ⟨h,rfl⟩ := h
  exact ⟨orth_symm h,(oplus_comm h).symm⟩
lemma Sum.uniq (h : Sum a b c) (g : Sum a b z) : c = z := by
  obtain ⟨h,rfl⟩ := h
  obtain ⟨g,rfl⟩ := g
  rfl
lemma Sum.cancel (h : Sum a b c) (g : Sum a y c) : b = y := by
  obtain ⟨h,rfl⟩ := h
  obtain ⟨g,hg⟩ := g
  exact oplus_left_cancel h g hg.symm
lemma Sum.left (h : Sum a b c) : le a c := ⟨b,h⟩
lemma Sum.assoc (h : Sum a b c) (g : Sum c x y) : ∃ w, Sum b x w ∧ Sum a w y := by
  obtain ⟨h,rfl⟩ := h
  obtain ⟨g,rfl⟩ := g
  exact ⟨_,⟨orth_of_oplus_orth h g,rfl⟩,⟨_,(oplus_assoc h g).symm⟩⟩
lemma Sum.down (h : Sum a b c) (p : le x a) (q : le y b) :
    ∃ z, Sum x y z ∧ le z c := by
  obtain ⟨h,rfl⟩ := h
  have k := orth_of_le_right h q
  refine ⟨_, ⟨orth_symm (orth_of_le_right (orth_symm k) p),rfl⟩, ?_⟩
  rw [oplus_comm (orth_symm (orth_of_le_right (orth_symm k) p))]
  apply EffectAlgebra.le_trans (oplus_le_oplus_right (orth_symm k) p)
  rw [← oplus_comm k]
  exact oplus_le_oplus_right h q
lemma Sum.mono (h : Sum a b c) (g : Sum x y z) (p : le x a) (q : le y b) :
    le z c := by
  obtain ⟨w,k,l⟩ := h.down p q
  rwa [g.uniq k]

variable [Action E]
abbrev s (r : ℝ) (a : E) := extend Action.act r a
@[simp] lemma s_zero (x : E) : s 0 x = 0 := Action.zero _
@[simp] lemma s_one (x : E) : s 1 x = x := Action.one _
lemma s_act (r : I) (x : E) : s r.val x = Action.act r x := by
  simp [s,extend,r.property]
lemma s_mul (hr : Valid r) (ht : Valid t) (x : E) : s r (s t x) = s (r*t) x :=
  Action.mul hr ht x
lemma Sum.sc (h : Sum x y z) (hr : Valid r) : Sum (s r x) (s r y) (s r z) :=
  Action.dist hr h
lemma s_add (hr : Valid r) (ht : Valid t) (h : r+t ≤ 1) (x : E) :
    Sum (s r x) (s t x) (s (r+t) x) := Action.add hr ht h x
lemma s_mono (hr : Valid r) (h : le x y) : le (s r x) (s r y) := by
  obtain ⟨z,h⟩ := h
  exact (Sum.sc h hr).left
lemma s_null (hr : Valid r) : s r (0:E) = 0 := by
  have h := s_mul hr (t:=0) ⟨le_rfl,zero_le_one⟩ (0:E)
  simpa using h
lemma split (p : 0 ≤ r) (q : 0 < t) (h : r ≤ t) : Valid (r/t) :=
  ⟨div_nonneg p q.le,(div_le_one q).mpr h⟩
lemma step (ht : Valid t) {i : ℕ} (h : ((i:ℝ)+1)*t ≤ 1) (x : E) :
    Sum (s (i*t) x) (s t x) (s (((i:ℝ)+1)*t) x) := by
  rw [add_mul,one_mul] at h ⊢
  exact s_add ⟨mul_nonneg (Nat.cast_nonneg _) ht.1, by linarith [ht.1]⟩ ht h x

lemma repeat_le (ht : Valid t) (p : le (s t x) (s t y)) (k : ℕ) (h : (k:ℝ)*t ≤ 1) :
    le (s (k*t) x) (s (k*t) y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ] at h ⊢
    exact (step ht h y).mono (step ht h x) (ih (by nlinarith [ht.1])) p

lemma repeat_range (ht : Valid t) (p : le x (s t y)) (k : ℕ) (h : (k:ℝ)*t ≤ 1) :
    ∃ z, le z (s (k*t) y) ∧ s t z = s (k*t) x := by
  induction k with
  | zero => exact ⟨0, EffectAlgebra.zero_le _, by simp [s_null ht]⟩
  | succ k ih =>
    rw [Nat.cast_succ] at h ⊢
    obtain ⟨z,hz,e⟩ := ih (by nlinarith [ht.1])
    obtain ⟨w,g,l⟩ := (step ht h y).down hz p
    refine ⟨w,l,?_⟩
    have u := g.sc ht
    rw [e] at u
    exact u.uniq (step ht h x)

lemma fraction (k : ℕ) (hk : 0 < k) : Valid (1/(k:ℝ)) ∧ (k:ℝ)*(1/(k:ℝ)) = 1 := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  exact ⟨split zero_le_one (by linarith) h, by field_simp⟩
theorem reflect_int (k : ℕ) (hk : 0 < k) (h : le (s (1/k) x) (s (1/k) y)) : le x y := by
  obtain ⟨v,e⟩ := fraction k hk
  simpa only [e,s_one] using repeat_le v h k e.le

lemma small (hr : 0 < r) : ∃ k : ℕ, 0 < k ∧ 1/(k:ℝ) ≤ r := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/r)
  have hp : (0:ℝ) < k := lt_trans (by positivity) hk
  exact ⟨k,by exact_mod_cast hp,(div_le_iff₀ hp).mpr (by rw [mul_comm]; exact (div_le_iff₀ hr).mp hk.le)⟩
lemma shrink (hr : Valid r) (p : 0 < r) (q : 0 ≤ t) (h : t ≤ r) (x : E) :
    s (t/r) (s r x) = s t x := by
  rw [s_mul (split q p h) hr,div_mul_cancel₀ _ p.ne']
theorem reflect (hr : Valid r) (p : 0 < r) (h : le (s r x) (s r y)) : le x y := by
  obtain ⟨k,hk,hkr⟩ := small p
  have q := (fraction k hk).1.1
  apply reflect_int k hk
  simpa only [shrink hr p q hkr] using s_mono (split q p hkr) h
theorem inject (hr : Valid r) (p : 0 < r) : Function.Injective (s (E:=E) r) := by
  intro x y h
  exact EffectAlgebra.le_antisymm (reflect hr p (by rw [h]; exact EffectAlgebra.le_refl _))
    (reflect hr p (by rw [h]; exact EffectAlgebra.le_refl _))
theorem reflect_sum (hr : Valid r) (p : 0 < r)
    (h : Sum (s r x) (s r y) (s r z)) : Sum x y z := by
  obtain ⟨w,hw⟩ := reflect hr p h.left
  have he := inject hr p (h.cancel (Sum.sc hw hr))
  exact he.symm ▸ (show Sum x w z from hw)
theorem reflect_sum_int (k : ℕ) (hk : 0 < k)
    (h : Sum (s (1/k) x) (s (1/k) y) (s (1/k) z)) : Sum x y z :=
  reflect_sum (fraction k hk).1 (by positivity) h

theorem onto (hr : Valid r) (p : 0 < r) (h : le x (s r y)) :
    ∃ z, le z y ∧ s r z = x := by
  obtain ⟨k,hk,hkr⟩ := small p
  obtain ⟨v,e⟩ := fraction k hk
  have u := s_mono (split v.1 p hkr) h
  rw [shrink hr p v.1 hkr] at u
  obtain ⟨z,hz,eq⟩ := repeat_range v u k e.le
  rw [e,s_one] at hz eq
  refine ⟨z,hz,inject (split v.1 p hkr) (by positivity) ?_⟩
  rw [shrink hr p v.1 hkr,eq]

attribute [local instance] TauCeti.EffectAlgebra.toPartialOrder
def scaledIso (hr : Valid r) (p : 0 < r) : E ≃o Set.Iic (s r (1:E)) :=
  { Equiv.ofBijective (fun x => (⟨s r x,s_mono hr (le_one x)⟩ : Set.Iic (s r (1:E))))
      ⟨fun _ _ h => inject hr p (congrArg Subtype.val h), fun a => by
        obtain ⟨x,_,e⟩ := onto hr p a.property
        exact ⟨x,Subtype.ext e⟩⟩ with
    map_rel_iff' := fun {x y} => ⟨reflect hr p,s_mono hr⟩ }
end Bridge
