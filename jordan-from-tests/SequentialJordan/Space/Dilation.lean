/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import SequentialJordan.Space.Mass

/-!
# Nonnegative scalars on the cone

Every element of `Mass E` is `r` times an effect, for some `r > 0` (`represent`).
-/

@[expose] public section

universe uOct
open TauCeti TauCeti.EffectAlgebra Filter
noncomputable section
namespace Bridge.Mass
variable {E : Type uOct} [EffectAlgebra E] [Action E] {r t : ℝ}

lemma ray (x : E) (h : 0 ≤ r) : ∃ a : Mass E, ∀ᶠ B in atTop, a.get B = s (r/B) x := by
  obtain ⟨n,p⟩ := exists_nat_gt r
  have q := h.trans_lt p
  let a : Label E := ⟨n,by exact_mod_cast q,s (r/n) x⟩
  refine ⟨put a,?_⟩
  filter_upwards [get_put a,eventually_ge_atTop (n:ℝ)] with B i k
  exact i.trans (rescale x h q p.le k)

def dil (r : ℝ) (a : Mass E) : Mass E :=
  if h : 0 < r then (ray a.rep.x (mul_nonneg h.le a.rep.hp.le)).choose else 0

lemma coord (p : 0 ≤ r) (a : Mass E) :
    ∀ᶠ B in atTop, (dil r a).get B = s (r*a.rep.n/B) a.rep.x := by
  rcases p.eq_or_lt with u|u
  · subst r
    simpa [dil] using (get_zero (E:=E))
  · rw [dil,dite_eq_left u]
    exact (ray a.rep.x (mul_nonneg u.le a.rep.hp.le)).choose_spec
lemma shift (p : 0 < r) (a : Mass E) :
    ∀ᶠ B in atTop, (dil r a).get B = a.get (B/r) := by
  filter_upwards [coord p.le a,eventually_gt_atTop (0:ℝ)] with B i q
  rw [i,get,Label.eval,div_div_eq_mul_div, mul_comm r]
lemma later {P : ℝ → Prop} (p : 0 < r) (h : ∀ᶠ B in atTop, P B) :
    ∀ᶠ B in atTop, P (B/r) := by
  obtain ⟨C,k⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (C*r)] with B b using k _ ((le_div_iff₀ p).mpr b)

@[simp] lemma dil_zero (a : Mass E) : dil 0 a = 0 := by simp [dil]
lemma dil_one (a : Mass E) : dil 1 a = a := by
  apply ext
  simpa using shift zero_lt_one a
lemma dil_plus (p : 0 ≤ r) (a b : Mass E) : dil r (a+b) = dil r a + dil r b := by
  rcases p.eq_or_lt with u|u
  · subst r; simp
  apply ext
  filter_upwards [shift u (a+b),shift u a,shift u b,later u (get_add a b),
    get_add (dil r a) (dil r b)] with B h i j k l
  rw [i,j] at l
  exact h.trans (k.uniq l)
lemma dil_mul (p : 0 ≤ r) (q : 0 ≤ t) (a : Mass E) :
    dil (r*t) a = dil r (dil t a) := by
  rcases p.eq_or_lt with u|u
  · subst r; simp
  apply ext
  filter_upwards [coord (mul_nonneg p q) a,shift u (dil t a),later u (coord q a)]
    with B i j k
  rw [i,j,k,div_div_eq_mul_div]
  ring_nf
lemma dil_add (p : 0 ≤ r) (q : 0 ≤ t) (a : Mass E) :
    dil (r+t) a = dil r a + dil t a := by
  apply ext
  filter_upwards [coord p a,coord q a,coord (add_nonneg p q) a,
    get_add (dil r a) (dil t a),eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop ((r+t)*a.rep.n)] with B i j k l h g
  rw [i,j] at l
  rw [k,add_mul,add_div]
  have f : r*a.rep.n/B + t*a.rep.n/B ≤ 1 := by
    rw [← add_div,← add_mul]; exact (div_le_one h).mpr g
  have v : 0 ≤ r*a.rep.n/B := by positivity
  have w : 0 ≤ t*a.rep.n/B := by positivity
  exact (s_add ⟨v,by linarith⟩ ⟨w,by linarith⟩ f _).uniq l
lemma dil_inc (hr : Valid r) (x : E) : dil r (inc x) = inc (s r x) := by
  rcases hr.1.eq_or_lt with u|u
  · subst r; rw [dil_zero,s_zero]; rfl
  apply ext
  filter_upwards [shift u (inc x), later u (get_inc x),get_inc (s r x),
    eventually_ge_atTop (1:ℝ)] with B i j k h
  rw [i,j,k,s_mul (split zero_le_one (zero_lt_one.trans_le h) h) hr,
    div_div_eq_mul_div,one_mul,one_div,inv_mul_eq_div]
lemma represent (a : Mass E) : ∃ (r : ℝ) (x : E), 0 < r ∧ a = dil r (inc x) := by
  refine ⟨↑a.rep.n,a.rep.x,a.rep.hp,?_⟩
  apply ext
  filter_upwards [shift a.rep.hp (inc a.rep.x),later a.rep.hp (get_inc a.rep.x)] with B i j
  rw [i,j,div_div_eq_mul_div,one_mul]
  rfl

end Bridge.Mass
