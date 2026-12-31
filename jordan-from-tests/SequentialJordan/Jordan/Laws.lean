/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import SequentialJordan.Jordan.Product

/-!
# The laws of a JB-algebra

The Jordan identity and the norm laws hold on finite sums of orthogonal sharp effects and pass to limits.
-/

@[expose] public section

universe uOct

open Filter Topology Sequential Sequential.Reconstruction
noncomputable section
namespace RedC
attribute [local instance] ordered scaled
variable {V : Type uOct} [OrderUnitSpace V]
local notation "U" => orderUnit V
local notation "E" => orderEffect
open Base
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace JP
variable {S : Base V} {a b p q x y : V} {t s : ℝ} {m : V →ₗ[ℝ] V →ₗ[ℝ] V}

/-- What `SequentialJordan.Jordan.Product` delivers. -/
structure Prod (S : Base V) (m : V →ₗ[ℝ] V →ₗ[ℝ] V) : Prop where
  comm : ∀ a b, m a b = m b a
  unit : ∀ a, m U a = a
  bound : ∀ a b, ‖m a b‖ ≤ 10*‖a‖*‖b‖
  sharp : ∀ p, S.Sharp p → ∀ x, m p x = Ts S p x

/-- What `SequentialJordan.Jordan.Spectral` delivers. -/
structure Simple (S : Base V) : Prop where
  b2 : B2 S
  b4 : B4 S
  b5 : B5 S
  c7 : C7 S

/-! ## Lists -/
lemma topVal (P : Prod S m) : ∀ l, Orth S l → ∀ x, m (val l) x = Top S l x := by
  intro l
  induction l with
  | nil =>
    intro _ x
    show m 0 x = (0 : V →ₗ[ℝ] V) x
    simp
  | cons c l ih =>
    intro h x
    have h' : S.Sharp c.2 ∧ c.2 + tot l ≤ U ∧ Orth S l := h
    show m (c.1 • c.2 + val l) x = (c.1 • Ts S c.2 + Top S l) x
    rw [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,P.sharp _ h'.1,ih h'.2.2]
    rfl

lemma valSqr : ∀ l : List (ℝ × V), val (sqr l) = sq l := by
  intro l
  induction l with
  | nil => rfl
  | cons c l ih =>
    show (c.1*c.1) • c.2 + val (sqr l) = (c.1*c.1) • c.2 + sq l
    rw [ih]

lemma totSqr : ∀ l : List (ℝ × V), tot (sqr l) = tot l := by
  intro l
  induction l with
  | nil => rfl
  | cons c l ih =>
    show c.2 + tot (sqr l) = c.2 + tot l
    rw [ih]

lemma orthSqr : ∀ l, Orth S l → Orth S (sqr l) := by
  intro l
  induction l with
  | nil => exact fun h => h
  | cons c l ih =>
    intro h
    have h' : S.Sharp c.2 ∧ c.2 + tot l ≤ U ∧ Orth S l := h
    show S.Sharp c.2 ∧ c.2 + tot (sqr l) ≤ U ∧ Orth S (sqr l)
    rw [totSqr]
    exact ⟨h'.1,h'.2.1,ih h'.2.2⟩

lemma sqSimple (P : Prod S m) (X : Simple S) {l : List (ℝ × V)} (hl : Orth S l) :
    m (val l) (val l) = sq l := by
  rw [topVal P l hl]
  exact (X.b4 l hl).1

lemma jordanSimple (P : Prod S m) (X : Simple S) {l : List (ℝ × V)} (hl : Orth S l) (b : V) :
    m (val l) (m (m (val l) (val l)) b) = m (m (val l) (val l)) (m (val l) b) := by
  have e1 : ∀ x, m (val l) x = Top S l x := topVal P l hl
  have e2 : ∀ x, m (sq l) x = Top S (sqr l) x := fun x => by
    rw [← valSqr]
    exact topVal P _ (orthSqr l hl) x
  rw [sqSimple P X hl]
  simp only [e1,e2]
  exact (X.b4 l hl).2 b

/-! ## Continuity and density -/
def Mc (P : Prod S m) : V →L[ℝ] V →L[ℝ] V := m.mkContinuous₂ 10 P.bound

lemma cm (P : Prod S m) {f g : V → V} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun a => m (f a) (g a) := by
  have h := (Mc P).continuous₂.comp (hf.prodMk hg)
  refine h.congr fun a => ?_
  simp [Mc]

lemma approxSeq (X : Simple S) (x : V) :
    ∃ r : ℕ → List (ℝ × V), (∀ n, Part S (r n)) ∧ Tendsto (fun n => val (r n)) atTop (𝓝 x) := by
  choose r hr using fun n : ℕ => X.b2 x (1/((n:ℝ)+1)) (by positivity)
  refine ⟨r,fun n => (hr n).1,?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [norm_sub_rev]
  exact (hr n).2

lemma limEq (X : Simple S) {W : Type*} [TopologicalSpace W] [T2Space W] {F G : V → W}
    (hF : Continuous F) (hG : Continuous G) (h : ∀ l, Part S l → F (val l) = G (val l)) (x : V) :
    F x = G x := by
  obtain ⟨r,hr,t⟩ := approxSeq X x
  have h1 := (hF.tendsto x).comp t
  have h2 := (hG.tendsto x).comp t
  have e : (F ∘ fun n => val (r n)) = (G ∘ fun n => val (r n)) := funext fun n => h _ (hr n)
  rw [e] at h1
  exact tendsto_nhds_unique h1 h2

/-! ## The laws -/
theorem jordan (P : Prod S m) (X : Simple S) (a b : V) :
    m a (m (m a a) b) = m (m a a) (m a b) :=
  limEq X (F := fun a => m a (m (m a a) b)) (G := fun a => m (m a a) (m a b))
    (cm P continuous_id (cm P (cm P continuous_id continuous_id) continuous_const))
    (cm P (cm P continuous_id continuous_id) (cm P continuous_id continuous_const))
    (fun l hl => jordanSimple P X hl.1 b) a

theorem normSq (P : Prod S m) (X : Simple S) (a : V) : ‖m a a‖ = ‖a‖^2 :=
  limEq X (F := fun a => ‖m a a‖) (G := fun a => ‖a‖^2)
    (continuous_norm.comp (cm P continuous_id continuous_id)) (continuous_norm.pow 2)
    (fun l hl => by
      show ‖m (val l) (val l)‖ = ‖val l‖^2
      rw [sqSimple P X hl.1]
      exact (X.b5 l hl).2) a

theorem sqPos (P : Prod S m) (X : Simple S) (a : V) : 0 ≤ m a a := by
  obtain ⟨r,hr,t⟩ := approxSeq X a
  have h1 := ((cm P continuous_id continuous_id).tendsto a).comp t
  refine S.leftLimit h1 (Filter.Eventually.of_forall fun n => ?_)
  show 0 ≤ m (val (r n)) (val (r n))
  rw [sqSimple P X (hr n).1]
  exact (X.b5 _ (hr n)).1

lemma sqLe (P : Prod S m) (X : Simple S) (x : V) : m x x ≤ (‖x‖^2) • U := by
  have h := S.le_norm (m x x)
  rwa [normSq P X] at h

lemma polar (P : Prod S m) (a b : V) :
    m a b = (4:ℝ)⁻¹ • (m (a+b) (a+b) - m (a-b) (a-b)) := by
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,P.comm b a]
  module

lemma sqLe4 (P : Prod S m) (X : Simple S) {x : V} (h : ‖x‖ ≤ 2) : m x x ≤ (4:ℝ) • U := by
  have h4 : ‖x‖^2 ≤ 4 := by
    calc ‖x‖^2 ≤ 2^2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = 4 := by norm_num
  exact (sqLe P X x).trans
    (OrderUnitSpace.smul_le_smul_of_le_of_nonneg h4 OrderUnitSpace.ousUnit_nonneg)

lemma unitBall (P : Prod S m) (X : Simple S) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖m a b‖ ≤ 1 := by
  have p1 := sqLe4 P X (x := a+b) (by linarith [norm_add_le a b])
  have p2 := sqLe4 P X (x := a-b) (by linarith [norm_sub_le a b])
  have q1 := sqPos P X (a+b)
  have q2 := sqPos P X (a-b)
  refine (S.order_norm _ _ zero_le_one).mpr ⟨?_,?_⟩
  · rw [← sub_nonneg]
    have id : m a b - -((1:ℝ) • U) =
        (4:ℝ)⁻¹ • m (a+b) (a+b) + (4:ℝ)⁻¹ • ((4:ℝ) • U - m (a-b) (a-b)) := by
      rw [polar P a b]
      module
    rw [id]
    exact add_nonneg (smul_nonneg (by norm_num) q1) (smul_nonneg (by norm_num) (sub_nonneg.mpr p2))
  · rw [← sub_nonneg]
    have id : (1:ℝ) • U - m a b =
        (4:ℝ)⁻¹ • ((4:ℝ) • U - m (a+b) (a+b)) + (4:ℝ)⁻¹ • m (a-b) (a-b) := by
      rw [polar P a b]
      module
    rw [id]
    exact add_nonneg (smul_nonneg (by norm_num) (sub_nonneg.mpr p1)) (smul_nonneg (by norm_num) q2)

lemma smul2 (m : V →ₗ[ℝ] V →ₗ[ℝ] V) (t s : ℝ) (a b : V) :
    m (t • a) (s • b) = (t*s) • m a b := by
  simp only [map_smul,LinearMap.smul_apply]
  module

lemma unitize (x : V) (hx : x ≠ 0) : ∃ x', x = ‖x‖ • x' ∧ ‖x'‖ ≤ 1 := by
  have n0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine ⟨‖x‖⁻¹ • x,(smul_inv_smul₀ n0.ne' x).symm,?_⟩
  rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ n0.ne']

theorem mulBound (P : Prod S m) (X : Simple S) (a b : V) : ‖m a b‖ ≤ ‖a‖*‖b‖ := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  obtain ⟨a',ea,na⟩ := unitize a ha
  obtain ⟨b',eb,nb⟩ := unitize b hb
  have k : ‖m (‖a‖ • a') (‖b‖ • b')‖ ≤ ‖a‖*‖b‖ := by
    rw [smul2,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (unitBall P X na nb)
  rwa [← ea,← eb] at k

theorem root (P : Prod S m) (X : Simple S) (hx : 0 ≤ x) : ∃ y, m y y = x := by
  have hc : 0 < ‖x‖+1 := by positivity
  have hx1 : x ≤ (‖x‖+1) • U := (S.le_norm x).trans
    (OrderUnitSpace.smul_le_smul_of_le_of_nonneg (by linarith) OrderUnitSpace.ousUnit_nonneg)
  have he : E ((‖x‖+1)⁻¹ • x) := ⟨smul_nonneg (inv_pos.mpr hc).le hx, by
    simpa only [inv_smul_smul₀ hc.ne'] using smul_le_smul_of_nonneg_left hx1 (inv_pos.mpr hc).le⟩
  obtain ⟨r,y,hr,ty,ts⟩ := X.c7 _ he
  have h1 := ((cm P continuous_id continuous_id).tendsto y).comp ty
  have e2 : ((fun a => m (id a) (id a)) ∘ fun n => val (r n)) = fun n => sq (r n) :=
    funext fun n => sqSimple P X (hr n).1
  rw [e2] at h1
  have hy : m y y = (‖x‖+1)⁻¹ • x := tendsto_nhds_unique h1 ts
  refine ⟨Real.sqrt (‖x‖+1) • y,?_⟩
  rw [smul2,Real.mul_self_sqrt hc.le,hy,smul_inv_smul₀ hc.ne']

/-- The product, with the statements about binary digits, makes `V` a JB-algebra. -/
theorem jbOf (H : Hyp S) (X : Simple S) : JB V := by
  obtain ⟨m,c,u,bd,sh⟩ := productA H
  have P : Prod S m := ⟨c,u,bd,sh⟩
  exact ⟨S.complete,m,c,u,jordan P X,mulBound P X,normSq P X,
    fun a b => S.nmono (sqPos P X a) (le_add_of_nonneg_right (sqPos P X b)),
    fun x => ⟨fun hx => root P X hx,fun ⟨y,hy⟩ => hy ▸ sqPos P X y⟩⟩

/-- For a setting, the identity on sharp effects and the statements about binary digits give a JB-algebra. -/
theorem jb_of_identity (S : Setting V) (I : Identity S.Sharp S.L) (X : Simple S.toBase) :
    JB V := jbOf (hyp_of_setting S I) X

end JP
end RedC
end
