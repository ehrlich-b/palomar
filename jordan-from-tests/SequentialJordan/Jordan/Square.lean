/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import SequentialJordan.Jordan.Tied

/-!
# The Jordan square is the given square

`common_product` collects all formulas for one and the same Jordan product.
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
namespace JP
open Base
variable {S : Base V} {a : V} {δ : ℝ} {l : List (ℝ × V)} {m : V →ₗ[ℝ] V →ₗ[ℝ] V}

/-- On a list of sharps that commute with `a` and pin `a` between `c.1` and `c.1+δ`,
`L a` of the simple element is the simple element of squares, up to `δ`. -/
lemma sqSand (ha : E a) (hδ : 0 ≤ δ)
    (h : ∀ c ∈ l, S.Sharp c.2 ∧ S.Comm a c.2 ∧ 0 ≤ c.1 ∧ c.1 ≤ 1 ∧
      c.1 • c.2 ≤ S.L c.2 a ∧ S.L c.2 a ≤ (c.1+δ) • c.2) :
    sq l ≤ S.L a (val l) ∧ S.L a (val l) ≤ sq l + δ • tot l := by
  induction l with
  | nil => simp
  | cons c l ih =>
    obtain ⟨i,j⟩ := ih fun c' mc => h c' (List.mem_cons_of_mem _ mc)
    obtain ⟨hp,cm,c0,c1,lo,hi⟩ := h c List.mem_cons_self
    have e : S.L a c.2 = S.L c.2 a := cm
    have p0 : 0 ≤ c.2 := hp.1.1
    have l1 := smul_le_smul_of_nonneg_left lo c0
    have h1 := smul_le_smul_of_nonneg_left hi c0
    rw [smul_smul] at l1 h1
    have h2 : (c.1*(c.1+δ)) • c.2 ≤ (c.1*c.1+δ) • c.2 :=
      sm p0 (by nlinarith [mul_nonneg (sub_nonneg.mpr c1) hδ])
    simp only [val_cons,tot_cons,sq_cons,map_add,map_smul,e]
    refine ⟨add_le_add l1 i,(add_le_add (h1.trans h2) j).trans_eq ?_⟩
    module

/-- For every effect, the Jordan square is the given product of the effect with itself. -/
theorem square (P : Prod S m) (X : Simple S) (sc : SupportC.SeqComplete U) (cc : S.ClosedComm)
    (ha : E a) : m a a = S.L a a := by
  have hδ : ∀ n : ℕ, (0:ℝ) ≤ 2⁻¹^n := fun n => by positivity
  have t0 : Tendsto (fun n : ℕ => (2:ℝ)⁻¹^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have t1 : Tendsto (fun n => val (tree S a n)) atTop (𝓝 a) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) t0
    rw [norm_sub_rev]
    exact approx_norm sc cc ha n
  have t2 : Tendsto (fun n => sq (tree S a n)) atTop (𝓝 (m a a)) := by
    have h := ((cm P continuous_id continuous_id).tendsto a).comp t1
    refine Tendsto.congr (fun n => ?_) h
    exact sqSimple P X (tree_good sc cc ha n).1.1
  have t3 : Tendsto (fun n => sq (tree S a n)) atTop (𝓝 (S.L a a)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have t4 : Tendsto (fun n : ℕ => 2 * (2:ℝ)⁻¹^n) atTop (𝓝 0) := by
      simpa using t0.const_mul 2
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) t4
    obtain ⟨⟨_,ht⟩,hg⟩ := tree_good sc cc ha n
    obtain ⟨lo,hi⟩ := approx sc cc ha n
    obtain ⟨i,j⟩ := sqSand (δ := (2:ℝ)⁻¹^n) ha (hδ n) fun c mc =>
      ⟨(hg c mc).1,(hg c mc).2.1,(hg c mc).2.2.1,
        by have k1 := (hg c mc).2.2.2.1; have k2 := hδ n; linarith,
        (hg c mc).2.2.2.2.1,(hg c mc).2.2.2.2.2⟩
    rw [ht] at j
    have k1 : sq (tree S a n) ≤ S.L a a := i.trans (S.mono ha lo)
    have k2 : S.L a a ≤ sq (tree S a n) + (2 * (2:ℝ)⁻¹^n) • U := by
      have k := S.mono ha hi
      rw [map_add,map_smul,S.unit ha] at k
      have k3 : (2:ℝ)⁻¹^n • a ≤ (2:ℝ)⁻¹^n • U := smul_le_smul_of_nonneg_left ha.2 (hδ n)
      refine (k.trans (add_le_add j k3)).trans_eq ?_
      module
    rw [norm_sub_rev]
    exact S.norm_le (sub_nonneg.mpr k1) (by positivity) (sub_le_iff_le_add'.mpr k2)
  exact tendsto_nhds_unique t2 t3

/-- The product is the only bilinear map that is `Ts S p` on sharps and bounded on effects
in the first slot. -/
theorem uniqueM (P : Prod S m) (sc : SupportC.SeqComplete U) (cc : S.ClosedComm)
    (m' : V →ₗ[ℝ] V →ₗ[ℝ] V) (sh : ∀ p, S.Sharp p → ∀ x, m' p x = Ts S p x)
    (bd : ∀ x, ∃ K : ℝ, ∀ a, E a → ‖m' a x‖ ≤ K) : m' = m := by
  refine LinearMap.ext fun y => LinearMap.ext fun x => ?_
  obtain ⟨K,hK⟩ := bd x
  have k := uniq (S := S) (fun a ha => digit sc cc ha) (m'.flip x) (m.flip x) K (10*‖x‖) hK
    (fun a ha => by
      have n1 : ‖a‖ ≤ 1 := S.norm_le ha.1 zero_le_one (by simpa using ha.2)
      have n2 := P.bound a x
      have n3 := mul_le_mul_of_nonneg_right n1 (norm_nonneg x)
      show ‖m a x‖ ≤ 10*‖x‖
      linarith)
    (fun q hq => by
      show m' q x = m q x
      rw [sh q hq,P.sharp q hq])
  exact congrArg (fun F : V →ₗ[ℝ] V => F y) k

theorem tied2 (S : Setting V) (I : Identity S.Sharp S.L) (X : Simple S.toBase) :
    ∃ m : V →ₗ[ℝ] V →ₗ[ℝ] V,
    ((∀ a b, m a b = m b a) ∧ (∀ a, m U a = a) ∧
      (∀ a b, m a (m (m a a) b) = m (m a a) (m a b)) ∧
      (∀ a b, ‖m a b‖ ≤ ‖a‖ * ‖b‖) ∧ (∀ a, ‖m a a‖ = ‖a‖^2) ∧
      (∀ a b, ‖m a a‖ ≤ ‖m a a + m b b‖) ∧ (∀ x, 0 ≤ x ↔ ∃ y, m y y = x)) ∧
    (∀ p, S.Sharp p → ∀ x, m p x = (2:ℝ)⁻¹ • (x + S.L p x - S.L (U-p) x)) ∧
    (∀ a, E a → m a a = S.L a a) ∧
    (∀ m' : V →ₗ[ℝ] V →ₗ[ℝ] V,
      (∀ p, S.Sharp p → ∀ x, m' p x = (2:ℝ)⁻¹ • (x + S.L p x - S.L (U-p) x)) →
      (∀ x, ∃ K : ℝ, ∀ a, E a → ‖m' a x‖ ≤ K) → m' = m) := by
  obtain ⟨m,c,u,bd,sh⟩ := productA (hyp_of_setting S I)
  have P : Prod S.toBase m := ⟨c,u,bd,sh⟩
  refine ⟨m,⟨c,u,jordan P X,mulBound P X,normSq P X,
    fun a b => S.nmono (sqPos P X a) (le_add_of_nonneg_right (sqPos P X b)),
    fun x => ⟨fun hx => root P X hx,fun ⟨y,hy⟩ => hy ▸ sqPos P X y⟩⟩,?_,?_,?_⟩
  · intro p hp x
    rw [sh p hp]; rfl
  · intro a ha
    exact square P X S.SC S.CC ha
  · intro m' h1 h2
    exact uniqueM P S.SC S.CC m' (fun p hp x => h1 p hp x) h2

end JP
end RedC
end

namespace Whole3
variable {V : Type uOct} [OrderUnitSpace V]

/-- Every Setting carries a JB product whose squares of effects are the given squares,
and which is determined by the given product on sharps. -/
theorem jb_square (S : RedC.Setting V) :
    ∃ m : V →ₗ[ℝ] V →ₗ[ℝ] V,
    ((∀ a b, m a b = m b a) ∧ (∀ a, m (orderUnit V) a = a) ∧
      (∀ a b, m a (m (m a a) b) = m (m a a) (m a b)) ∧
      (∀ a b, ‖m a b‖ ≤ ‖a‖ * ‖b‖) ∧ (∀ a, ‖m a a‖ = ‖a‖^2) ∧
      (∀ a b, ‖m a a‖ ≤ ‖m a a + m b b‖) ∧ (∀ x, 0 ≤ x ↔ ∃ y, m y y = x)) ∧
    (∀ p, S.Sharp p → ∀ x,
      m p x = (2:ℝ)⁻¹ • (x + S.L p x - S.L (orderUnit V - p) x)) ∧
    (∀ a, orderEffect a → m a a = S.L a a) ∧
    (∀ m' : V →ₗ[ℝ] V →ₗ[ℝ] V,
      (∀ p, S.Sharp p → ∀ x,
        m' p x = (2:ℝ)⁻¹ • (x + S.L p x - S.L (orderUnit V - p) x)) →
      (∀ x, ∃ K : ℝ, ∀ a, orderEffect a → ‖m' a x‖ ≤ K) → m' = m) :=
  RedC.JP.tied2 S
    (RedC.Facts.identity (S := S.toBase) ⟨S.SC,S.CC,Whole2.sharp_norm_symmetry V S⟩)
    ⟨RedC.JP.b2 S.toBase S.SC S.CC,RedC.JP.b4 S.toBase,RedC.JP.b5 S.toBase,
      RedC.JP.c7 S.toBase S.SC S.CC⟩

end Whole3

namespace Whole3

open Sequential
attribute [local instance] RedC.ordered RedC.scaled
variable {V : Type uOct} [OrderUnitSpace V]

/-- The sharp formulas and the square formula refer to the same product. -/
theorem common_product (S : RedC.Setting V) :
    ∃ m : V →ₗ[ℝ] V →ₗ[ℝ] V,
    ((∀ a b, m a b = m b a) ∧ (∀ a, m (orderUnit V) a = a) ∧
      (∀ a b, m a (m (m a a) b) = m (m a a) (m a b)) ∧
      (∀ a b, ‖m a b‖ ≤ ‖a‖ * ‖b‖) ∧ (∀ a, ‖m a a‖ = ‖a‖^2) ∧
      (∀ a b, ‖m a a‖ ≤ ‖m a a + m b b‖) ∧ (∀ x, 0 ≤ x ↔ ∃ y, m y y = x)) ∧
    (∀ p, S.Sharp p ↔ m p p = p) ∧
    (∀ p, S.Sharp p → ∀ x,
      m p x = (2:ℝ)⁻¹ • (x + S.L p x - S.L (orderUnit V - p) x)) ∧
    (∀ p, S.Sharp p → ∀ x, S.L p x = (2:ℝ) • m p (m p x) - m p x) ∧
    (∀ a, orderEffect a → m a a = S.sp a a) ∧
    (∀ m' : V →ₗ[ℝ] V →ₗ[ℝ] V,
      (∀ p, S.Sharp p → ∀ x,
        m' p x = (2:ℝ)⁻¹ • (x + S.L p x - S.L (orderUnit V - p) x)) →
      (∀ x, ∃ K : ℝ, ∀ a, orderEffect a → ‖m' a x‖ ≤ K) → m' = m) := by
  obtain ⟨m, laws, sharpFormula, sq, unique⟩ := jb_square S
  obtain ⟨n, nLaws, nIdem, nSharp, nQuad⟩ := Whole2.jb_tied S
  have hn : n = m := unique n nSharp fun x =>
    ⟨‖x‖, fun a ha => (nLaws.2.2.2.1 a x).trans (by
      have h : ‖a‖ ≤ 1 := S.norm_le ha.1 zero_le_one (by simpa using ha.2)
      simpa using mul_le_mul_of_nonneg_right h (norm_nonneg x))⟩
  subst n
  refine ⟨m, laws, ?_, sharpFormula, nQuad,
    fun a ha => (sq a ha).trans (S.onE ha ha), unique⟩
  intro p
  refine ⟨nIdem p, fun hp => ?_⟩
  have positiveSquare (x : V) : 0 ≤ m x x :=
    (laws.2.2.2.2.2.2 (m x x)).mpr ⟨x, rfl⟩
  have p0 : 0 ≤ p := hp ▸ positiveSquare p
  have unit := laws.2.1
  have comm := laws.1
  have hc : m (orderUnit V - p) (orderUnit V - p) = orderUnit V - p := by
    rw [map_sub m, LinearMap.sub_apply]
    simp only [map_sub, unit, comm p (orderUnit V), hp, sub_self, sub_zero]
  have pe : orderEffect p := ⟨p0, sub_nonneg.mp (hc ▸ positiveSquare (orderUnit V - p))⟩
  exact ⟨pe, (sq p pe).symm.trans hp⟩

end Whole3
