module

public import TwoCopies.Lib.Established
public import TwoCopies.Lib.Geometry
public import TwoCopies.Split.Foundation.Frames

@[expose] public section

noncomputable section
open scoped BigOperators
open EuclideanJordan
namespace TwoCopies.ProofReady

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

-- The sole atom is 1 and spans J, so transport its scalar coefficient to a one-by-one matrix.
theorem rank_one_model (F : JordanFrame J 1) : Nonempty (RealModel J 1) := by
  classical
  have hp : F.p 0 = (1 : J) := by simpa using F.complete
  have hsets : ({x | ∃ i : Fin 1, x = F.p i} ∪
      {x | ∃ i j : Fin 1, i ≠ j ∧ x ∈ Block F i j}) = ({(1 : J)} : Set J) := by
    ext x
    constructor
    · rintro (⟨i, hi⟩ | ⟨i, j, hij, hx⟩)
      · have hi' : i = 0 := by fin_cases i; rfl
        subst i
        rw [hp] at hi
        simp [hi]
      · have hij' : i = j := by fin_cases i; fin_cases j; rfl
        exact (hij hij').elim
    · simp only [Set.mem_singleton_iff]
      intro hx
      subst x
      exact Or.inl ⟨0, hp.symm⟩
  have hspan : Submodule.span ℝ ({(1 : J)} : Set J) = ⊤ := by
    simpa only [hsets] using (frame_peirce_span F)
  have hpne : F.p (0 : Fin 1) ≠ 0 := (F.primitive 0).2.1
  have hone : (1 : J) ≠ 0 := by simpa [hp] using hpne
  let S : Submodule ℝ J := {
    carrier := {x | ∃ r : ℝ, x = r • (1 : J)}
    zero_mem' := ⟨0, by simp⟩
    add_mem' := by
      rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨a + b, by rw [add_smul]⟩
    smul_mem' := by
      intro r x hx
      rcases hx with ⟨a, rfl⟩
      exact ⟨r * a, by rw [smul_smul]⟩
  }
  have hS : Submodule.span ℝ ({(1 : J)} : Set J) ≤ S :=
    Submodule.span_le.mpr (by
      rintro x rfl
      exact ⟨1, by simp⟩)
  have hcoeff (x : J) : ∃ r : ℝ, x = r • (1 : J) := by
    have hx : x ∈ Submodule.span ℝ ({(1 : J)} : Set J) := by
      rw [hspan]
      exact Submodule.mem_top
    exact hS hx
  let c : J → ℝ := fun x => Classical.choose (hcoeff x)
  have hc (x : J) : x = c x • (1 : J) := Classical.choose_spec (hcoeff x)
  have c_unique {a b : ℝ} (hab : a • (1 : J) = b • (1 : J)) : a = b := by
    have hz : (a - b) • (1 : J) = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.mpr hab
    rcases smul_eq_zero.mp hz with hab' | hzero
    · linarith
    · exact (hone hzero).elim
  let l : J →ₗ[ℝ] ℝ := {
    toFun := c
    map_add' := by
      intro x y
      apply c_unique
      calc
        c (x + y) • (1 : J) = x + y := (hc (x + y)).symm
        _ = c x • (1 : J) + c y • (1 : J) := by rw [← hc x, ← hc y]
        _ = (c x + c y) • (1 : J) := by rw [add_smul]
    map_smul' := by
      intro r x
      apply c_unique
      calc
        c (r • x) • (1 : J) = r • x := (hc (r • x)).symm
        _ = r • (c x • (1 : J)) := congrArg (fun z : J => r • z) (hc x)
        _ = (r * c x) • (1 : J) := by rw [smul_smul]
  }
  have honeL : l (1 : J) = 1 := by
    apply c_unique
    calc
      l 1 • (1 : J) = (1 : J) := (hc 1).symm
      _ = (1 : ℝ) • (1 : J) := (one_smul ℝ (1 : J)).symm
  let f : J →ₗ[ℝ] Matrix (Fin 1) (Fin 1) ℝ := {
    toFun := fun x _ _ => l x
    map_add' := by intro x y; ext i j; exact l.map_add x y
    map_smul' := by intro r x; ext i j; exact l.map_smul r x
  }
  have hf (x : J) : f x 0 0 = l x := by rfl
  have hmul (x y : J) : l (x * y) = l x * l y := by
    apply c_unique
    calc
      l (x * y) • (1 : J) = x * y := (hc (x * y)).symm
      _ = (l x • (1 : J)) * (l y • (1 : J)) :=
        congrArg₂ (fun a b : J => a * b) (hc x) (hc y)
      _ = (l x * l y) • (1 : J) := by
        simp [smul_mul_assoc, smul_smul, EuclideanJordanAlgebra.one_mul]
  refine ⟨{
    map := f
    injective := by
      intro x y h
      have hxy : l x = l y := by
        have hh := congrArg (fun m : Matrix (Fin 1) (Fin 1) ℝ => m 0 0) h
        change l x = l y at hh
        exact hh
      calc
        x = l x • (1 : J) := hc x
        _ = l y • (1 : J) := by rw [hxy]
        _ = y := (hc y).symm
    range := by
      intro a
      constructor
      · intro _ i j
        fin_cases i
        fin_cases j
        rfl
      · intro _
        refine ⟨a 0 0 • (1 : J), ?_⟩
        ext i j
        fin_cases i
        fin_cases j
        change l (a 0 0 • (1 : J)) = a 0 0
        rw [l.map_smul, honeL]
        simp
    unit := by
      intro i j
      fin_cases i
      fin_cases j
      change l (1 : J) = _
      rw [honeL]
      simp
    product := by
      intro x y
      ext i j
      fin_cases i
      fin_cases j
      change l (x * y) = _
      rw [hmul]
      simp [rawMatMul, hf]
      ring
  }⟩

def scalarComplement : Submodule ℝ J := (ℝ ∙ (1 : J))ᗮ

-- The sum of atom lines and edges in a graph component is an ideal by the four Peirce multiplication rules. Simplicity forces connectivity.
theorem peirce_connected (hJ : Simple J) {n : ℕ} (F : JordanFrame J n) :
    ∀ i j, Relation.ReflTransGen (fun a b => a ≠ b ∧
      ∃ x : frameBlockRaw F a b, (x : J) ≠ 0) i j := by
  classical
  intro i j
  let E : Fin n → Fin n → Prop := fun a b =>
    a ≠ b ∧ ∃ x : frameBlockRaw F a b, (x : J) ≠ 0
  let C : Fin n → Prop := fun k => Relation.ReflTransGen E i k
  by_contra hnot
  let lam : Fin n → ℝ := fun k => if C k then 1 else 0
  let q : J := ∑ k, lam k • F.p k
  have hCi : C i := Relation.ReflTransGen.refl
  have hCedge {a b : Fin n} (ha : C a) (hab : E a b) : C b :=
    Relation.ReflTransGen.tail ha hab
  have hlam (k : Fin n) : lam k * lam k = lam k := by
    by_cases hk : C k <;> simp [lam, hk]
  have hq2 : q * q = q := by
    have hsum : q * q = ∑ k, (lam k * lam k) • F.p k := by
      dsimp [q]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mul_sum]
      rw [Finset.sum_eq_single k]
      · simp [smul_mul_assoc, mul_smul_comm, F.orthIdem.idem k, smul_smul]
      · intro b hb hbk
        simp [smul_mul_assoc, mul_smul_comm,
          F.orthIdem.orth k b (Ne.symm hbk)]
      · simp
    rw [hsum]
    dsimp [q]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hlam k]
  have hqpk (k : Fin n) : q * F.p k = lam k • F.p k := by
    dsimp [q]
    rw [Finset.sum_mul, Finset.sum_eq_single k]
    · simp [smul_mul_assoc, F.orthIdem.idem k]
    · intro b hb hbk
      simp [smul_mul_assoc, F.orthIdem.orth b k hbk]
    · simp
  have hqblock {a b : Fin n} (hab : a ≠ b) (x : J)
      (hx : x ∈ Block F a b) :
      q * x = ((lam a + lam b) / 2) • x := by
    have ha := hx.1
    have hb := hx.2
    have hz (k : Fin n) (hka : k ≠ a) (hkb : k ≠ b) : F.p k * x = 0 :=
      frame_mul_eq_zero_of_eigen_half F hab hka hkb
        (by simpa [one_div] using ha) (by simpa [one_div] using hb)
    dsimp [q]
    rw [Finset.sum_mul]
    simp only [smul_mul_assoc]
    rw [← Finset.sum_subset (s₂ := Finset.univ) (s₁ := {a, b}) (by simp)
      (by intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [hz k hk.1 hk.2])]
    simp [hab, ha, hb, smul_smul, ← add_smul]
    congr 1; ring
  have hatom (k : Fin n) : q * (q * F.p k) = q * F.p k := by
    calc
      q * (q * F.p k) = q * (lam k • F.p k) :=
        congrArg (fun z : J => q * z) (hqpk k)
      _ = lam k • (q * F.p k) := mul_smul_comm _ _ _
      _ = lam k • (lam k • F.p k) :=
        congrArg (fun z : J => lam k • z) (hqpk k)
      _ = (lam k * lam k) • F.p k := smul_smul _ _ _
      _ = lam k • F.p k := congrArg (fun r : ℝ => r • F.p k) (hlam k)
      _ = q * F.p k := (hqpk k).symm
  have hblock {a b : Fin n} (hab : a ≠ b) (x : J)
      (hx : x ∈ Block F a b) : q * (q * x) = q * x := by
    by_cases ha : C a
    · by_cases hb : C b
      · have hc :
          ((lam a + lam b) / 2) * ((lam a + lam b) / 2) =
            (lam a + lam b) / 2 := by
          norm_num [lam, ha, hb]
        have hcalc : q * (q * x) =
            (((lam a + lam b) / 2) * ((lam a + lam b) / 2)) • x := by
          rw [hqblock hab x hx, mul_smul_comm, hqblock hab x hx, smul_smul]
        calc
          q * (q * x) =
              (((lam a + lam b) / 2) * ((lam a + lam b) / 2)) • x := hcalc
          _ = ((lam a + lam b) / 2) • x := by rw [hc]
          _ = q * x := (hqblock hab x hx).symm
      · have hxzero : x = 0 := by
          by_contra hxne
          have hraw : x ∈ frameBlockRaw F a b :=
            (mem_frameBlockRaw_off hab).mpr (by simpa [Block, one_div] using hx)
          have hedge : E a b := ⟨hab, ⟨⟨x, hraw⟩, hxne⟩⟩
          exact hb (hCedge ha hedge)
        simp [hxzero]
    · by_cases hb : C b
      · have hx' : x ∈ Block F b a := ⟨hx.2, hx.1⟩
        have hxzero : x = 0 := by
          by_contra hxne
          have hraw : x ∈ frameBlockRaw F b a :=
            (mem_frameBlockRaw_off (Ne.symm hab)).mpr
              (by simpa [Block, one_div] using hx')
          have hedge : E b a := ⟨Ne.symm hab, ⟨⟨x, hraw⟩, hxne⟩⟩
          exact ha (hCedge hb hedge)
        simp [hxzero]
      · have hc :
          ((lam a + lam b) / 2) * ((lam a + lam b) / 2) =
            (lam a + lam b) / 2 := by
          norm_num [lam, ha, hb]
        have hcalc : q * (q * x) =
            (((lam a + lam b) / 2) * ((lam a + lam b) / 2)) • x := by
          rw [hqblock hab x hx, mul_smul_comm, hqblock hab x hx, smul_smul]
        calc
          q * (q * x) =
              (((lam a + lam b) / 2) * ((lam a + lam b) / 2)) • x := hcalc
          _ = ((lam a + lam b) / 2) • x := by rw [hc]
          _ = q * x := (hqblock hab x hx).symm
  let T : Submodule ℝ J := {
    carrier := {x | q * (q * x) = q * x}
    zero_mem' := by simp
    add_mem' := by
      intro x y hx hy
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      rw [mul_add, mul_add, hx, hy]
    smul_mem' := by
      intro r x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [mul_smul_comm, mul_smul_comm, hx]
  }
  have hgen :
      ({x | ∃ k, x = F.p k} ∪
        {x | ∃ a b, a ≠ b ∧ x ∈ Block F a b}) ⊆ T := by
    rintro x (⟨k, rfl⟩ | ⟨a, b, hab, hx⟩)
    · exact hatom k
    · exact hblock hab x hx
  have hTtop : T = ⊤ := by
    apply top_unique
    have hle : Submodule.span ℝ
        ({x | ∃ k, x = F.p k} ∪
          {x | ∃ a b, a ≠ b ∧ x ∈ Block F a b}) ≤ T :=
      Submodule.span_le.mpr hgen
    rw [TwoCopies.frame_peirce_span F] at hle
    exact hle
  have hproj (x : J) : q * (q * x) = q * x := by
    have hx : x ∈ T := by rw [hTtop]; exact Submodule.mem_top
    change q * (q * x) = q * x at hx
    exact hx
  have hSidem : q * q = q := hq2
  let S : Submodule ℝ J := peirceOneSub hSidem
  have hSideal : Ideal S := by
    intro x y hy
    obtain ⟨x0, xh, x1, hdecomp, hx0, hxh, hx1⟩ :=
      TwoCopies.peirce_decomposition q hSidem x
    have hxhzero : xh = 0 := by
      have hh := hproj xh
      change q * xh = (1 / 2 : ℝ) • xh at hxh
      rw [hxh, mul_smul_comm, hxh, smul_smul] at hh
      norm_num at hh
      have hz : ((1 / 4 : ℝ) - (1 / 2 : ℝ)) • xh = 0 := by
        rw [sub_smul]
        exact sub_eq_zero.mpr hh
      rcases smul_eq_zero.mp hz with hzero | hzero
      · norm_num at hzero
      · exact hzero
    change q * y = y at hy
    have hx1' : q * x1 = x1 := by simpa [Peirce] using hx1
    have hyP : y ∈ Peirce q 1 := by simpa [Peirce] using hy
    have hdecomp' : x = x0 + x1 := by simpa [hxhzero] using hdecomp
    have hz : x0 * y = 0 := by
      rw [mul_comm]
      exact TwoCopies.peirce_zero_product q y x0 hSidem hyP hx0
    have hmem : x1 * y ∈ S := by
      change q * (x1 * y) = x1 * y
      let z : ↥S := (instMulPeirceOneSub hSidem).mul
        (⟨x1, hx1'⟩ : ↥S) (⟨y, hy⟩ : ↥S)
      exact z.property
    have heq : x * y = x1 * y := by
      rw [hdecomp', add_mul, hz, zero_add]
    rw [heq]
    exact hmem
  have hqne : q ≠ 0 := by
    intro hq0
    have hp : F.p i = 0 := by
      have hiq := hqpk i
      rw [hq0] at hiq
      simpa [lam, hCi] using hiq.symm
    exact (F.primitive i).ne_zero hp
  have hSnebot : S ≠ ⊥ := by
    intro hbot
    have hqmem : q ∈ S := hSidem
    have hqbot : q ∈ (⊥ : Submodule ℝ J) := by rw [← hbot]; exact hqmem
    exact hqne (by simpa using hqbot)
  have hjnot : ¬ C j := by
    intro hc
    apply hnot
    simpa [C, E] using hc
  have hnotmem : F.p j ∉ S := by
    intro hpj
    change q * F.p j = F.p j at hpj
    have hlamj : lam j = 0 := by simp [lam, hjnot]
    have hz : q * F.p j = 0 := by
      rw [hqpk j, hlamj]
      simp
    rw [hz] at hpj
    exact (F.primitive j).ne_zero hpj.symm
  have hSneTop : S ≠ ⊤ := by
    intro htop
    apply hnotmem
    rw [htop]
    exact Submodule.mem_top
  rcases hJ.2 S hSideal with hbot | htop
  · exact (hSnebot hbot).elim
  · exact (hSneTop htop).elim

-- The traceless complement contains two independent vectors, an atom difference and a normalized off-diagonal link.
theorem rank_two_dimension (F : JordanFrame J 2)
    (hbalanced : inner ℝ (F.p 0) (F.p 0) = inner ℝ (F.p 1) (F.p 1))
    (u : frameBlockRaw F 0 1) (hu : (u : J) * u = F.p 0 + F.p 1) :
    2 ≤ Module.finrank ℝ (scalarComplement (J := J)) := by
  let p : J := F.p 0
  let q : J := F.p 1
  let a : J := p - q
  have hsum : p + q = (1 : J) := by
    simpa [p, q] using F.complete
  have hpId : p * p = p := by
    exact F.orthIdem.idem 0
  have hqId : q * q = q := by
    exact F.orthIdem.idem 1
  have hpq : p * q = 0 := by
    exact F.orthIdem.orth 0 1 (by decide)
  have hpqInner : inner ℝ p q = 0 := by
    have h := EuclideanJordanAlgebra.inner_assoc p p q
    rw [hpId, hpq, inner_zero_right] at h
    exact h
  have hcoef : blockCoef (0 : Fin 2) (1 : Fin 2) ≠ (1 : ℝ) := by
    norm_num [blockCoef]
  have hpu : inner ℝ p (u : J) = 0 := by
    have h := EuclideanJordanAlgebra.inner_assoc p p (u : J)
    rw [hpId, u.property.1, real_inner_smul_right] at h
    have hm : (1 - blockCoef (0 : Fin 2) (1 : Fin 2)) * inner ℝ p (u : J) = 0 := by
      nlinarith [h]
    rcases mul_eq_zero.mp hm with hz | hz
    · exact (hcoef (by linarith)).elim
    · exact hz
  have hqu : inner ℝ q (u : J) = 0 := by
    have h := EuclideanJordanAlgebra.inner_assoc q q (u : J)
    rw [hqId, u.property.2, real_inner_smul_right] at h
    have hm : (1 - blockCoef (0 : Fin 2) (1 : Fin 2)) * inner ℝ q (u : J) = 0 := by
      nlinarith [h]
    rcases mul_eq_zero.mp hm with hz | hz
    · exact (hcoef (by linarith)).elim
    · exact hz
  have haUnit : inner ℝ (1 : J) a = 0 := by
    rw [← hsum, inner_add_left, inner_sub_right, inner_sub_right]
    simp only [hpqInner, real_inner_comm, sub_zero]
    rw [hbalanced]
    ring
  have huUnit : inner ℝ (1 : J) (u : J) = 0 := by
    rw [← hsum, inner_add_left, hpu, hqu, zero_add]
  have haMem : a ∈ scalarComplement (J := J) :=
    (Submodule.mem_orthogonal_singleton_iff_inner_right).2 haUnit
  have huMem : (u : J) ∈ scalarComplement (J := J) :=
    (Submodule.mem_orthogonal_singleton_iff_inner_right).2 huUnit
  have hp_ne : p ≠ q := by
    intro heq
    have hzero : p = 0 := by
      calc
        p = p * p := hpId.symm
        _ = p * q := by rw [heq]
        _ = 0 := hpq
    exact (F.primitive 0).ne_zero hzero
  have ha_ne : a ≠ 0 := by
    exact sub_ne_zero.mpr hp_ne
  have hone : (1 : J) ≠ 0 := by
    intro hz
    have h := EuclideanJordanAlgebra.one_mul p
    rw [hz, zero_mul] at h
    exact (F.primitive 0).ne_zero h.symm
  have hu_ne : (u : J) ≠ 0 := by
    intro hz
    apply hone
    calc
      (1 : J) = p + q := hsum.symm
      _ = (u : J) * (u : J) := hu.symm
      _ = 0 := by simp [hz]
  have hau : inner ℝ a (u : J) = 0 := by
    dsimp [a]
    rw [inner_sub_left, hpu, hqu, sub_self]
  have hau' : inner ℝ (u : J) a = 0 := by
    rw [real_inner_comm, hau]
  have haNorm : inner ℝ a a ≠ 0 := inner_self_ne_zero.mpr ha_ne
  have huNorm : inner ℝ (u : J) (u : J) ≠ 0 := inner_self_ne_zero.mpr hu_ne
  let b : Fin 2 → scalarComplement (J := J) := fun i =>
    if i = 0 then ⟨a, haMem⟩ else ⟨(u : J), huMem⟩
  have hli : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have heq : c 0 • a + c 1 • (u : J) = 0 := by
      have h := congrArg (fun z : scalarComplement (J := J) => (z : J)) hc
      simpa [b, Fin.sum_univ_two] using h
    have hc0eq : c 0 * inner ℝ a a = 0 := by
      have h := congrArg (fun z : J => inner ℝ z a) heq
      simpa [inner_add_left, real_inner_smul_left, hau'] using h
    have hc0 : c 0 = 0 := (mul_eq_zero.mp hc0eq).resolve_right haNorm
    have hc1eq : c 1 * inner ℝ (u : J) (u : J) = 0 := by
      have h := congrArg (fun z : J => inner ℝ z (u : J)) heq
      simpa [inner_add_left, real_inner_smul_left, hau, hc0] using h
    have hc1 : c 1 = 0 := (mul_eq_zero.mp hc1eq).resolve_right huNorm
    fin_cases i <;> assumption
  have := hli.fintype_card_le_finrank
  simpa using this

def first {n : ℕ} (hn : 3 ≤ n) : Fin n := ⟨0, by omega⟩
def second {n : ℕ} (hn : 3 ≤ n) : Fin n := ⟨1, by omega⟩
def third {n : ℕ} (hn : 3 ≤ n) : Fin n := ⟨2, by omega⟩

abbrev Coeff {n : ℕ} (hn : 3 ≤ n) (F : JordanFrame J n) :=
  ↥(frameBlockRaw F (first hn) (second hn))

structure Spokes {n : ℕ} (hn : 3 ≤ n) (F : JordanFrame J n) where
  link : ∀ j, j ≠ first hn → frameBlockRaw F (first hn) j
  square : ∀ j (hj : j ≠ first hn), (link j hj : J) * link j hj = F.p (first hn) + F.p j

def baseUnit {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n}
    (U : Spokes hn F) : Coeff hn F :=
  U.link (second hn) (by intro h; exact Nat.one_ne_zero (congrArg Fin.val h))

def coeffPair {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n}
    (x y : Coeff hn F) : ℝ :=
  inner ℝ (x : J) (y : J) / (2 * inner ℝ (F.p (first hn)) (F.p (first hn)))

def coeffConj {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n}
    (U : Spokes hn F) (x : Coeff hn F) : Coeff hn F :=
  (2 * coeffPair x (baseUnit U)) • baseUnit U - x

def spokeSlot {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n}
    (U : Spokes hn F) (j : Fin n) (hj : j ≠ first hn) (x : Coeff hn F) : J :=
  if j = second hn then x else
    (2 : ℝ) • ((x : J) * ((2 : ℝ) • ((baseUnit U : J) * (U.link j hj : J))))

def orderedSlot {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n}
    (U : Spokes hn F) (i j : Fin n) (h : i < j) (x : Coeff hn F) : J :=
  have hj : j ≠ first hn := by intro he; subst j; exact Nat.not_lt_zero _ h
  if hi : i = first hn then spokeSlot U j hj x else
    (2 : ℝ) • ((U.link i hi : J) * spokeSlot U j hj x)

structure Slots {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} (U : Spokes hn F) where
  upper : ∀ i j (_ : i < j), Coeff hn F ≃ₗ[ℝ] frameBlockRaw F i j
  formula : ∀ i j h x, (upper i j h x : J) = orderedSlot U i j h x

def slot {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} {U : Spokes hn F}
    (S : Slots U) (i j : Fin n) (h : i ≠ j) (x : Coeff hn F) : J :=
  if hij : i < j then S.upper i j hij x
  else S.upper j i (lt_of_le_of_ne (le_of_not_gt hij) h.symm) (coeffConj U x)

def coeffMul {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} {U : Spokes hn F}
    (S : Slots U) (x y : Coeff hn F) : Coeff hn F := by
  let i := first hn
  let j := second hn
  let k := third hn
  have hij : i < j := by change 0 < 1; decide
  have hjk : j < k := by change 1 < 2; decide
  have hik : i < k := by change 0 < 2; decide
  let a := S.upper i j hij x
  let b := S.upper j k hjk y
  exact (S.upper i k hik).symm
    ⟨(2 : ℝ) • ((a : J) * b), (frameBlockRaw F i k).smul_mem 2
      (frameBlockRaw_mul_middle F hij.ne hjk.ne hik.ne a.property b.property)⟩

structure ScalarAlgebra (K : Type) where
  mul : K → K → K
  star : K → K
  one : K

def double {K : Type} [AddCommGroup K] (A : ScalarAlgebra K) : ScalarAlgebra (K × K) where
  mul x y := (A.mul x.1 y.1 - A.mul (A.star y.2) x.2, A.mul y.2 x.1 + A.mul x.2 (A.star y.1))
  star x := (A.star x.1, -x.2)
  one := (A.one, 0)

def realAlg : ScalarAlgebra ℝ := ⟨(· * ·), id, 1⟩
def complexAlg : ScalarAlgebra ℂ := ⟨(· * ·), star, 1⟩
def quaternionAlg : ScalarAlgebra (Quaternion ℝ) := ⟨(· * ·), star, 1⟩
def octAlg : ScalarAlgebra Oct := double quaternionAlg

structure AlgebraEmbedding {K L : Type} [AddCommGroup K] [Module ℝ K]
    [AddCommGroup L] [Module ℝ L] (A : ScalarAlgebra K) (B : ScalarAlgebra L) where
  linear : K →ₗ[ℝ] L
  injective : Function.Injective linear
  mul : ∀ x y, linear (A.mul x y) = B.mul (linear x) (linear y)
  star : ∀ x, linear (A.star x) = B.star (linear x)
  one : linear A.one = B.one

def coefficients {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} {U : Spokes hn F}
    (S : Slots U) : ScalarAlgebra (Coeff hn F) :=
  ⟨coeffMul S, coeffConj U, baseUnit U⟩

structure NormComposition {K : Type} [AddCommGroup K] [Module ℝ K]
    (A : ScalarAlgebra K) (q : K → K → ℝ) : Prop where
  bilinear : ∃ m : K →ₗ[ℝ] K →ₗ[ℝ] K, ∀ x y, m x y = A.mul x y
  unit : ∀ x, A.mul A.one x = x ∧ A.mul x A.one = x
  oneNorm : q A.one A.one = 1
  compose : ∀ x y, q (A.mul x y) (A.mul x y) = q x x * q y y
  conj : ∀ x, A.star x = (2 * q x A.one) • A.one - x

-- Take the orthogonal complement of the image and normalize a nonzero vector in it.
theorem perpendicular_unit {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} {U : Spokes hn F}
    (S : Slots U) {K : Type} [AddCommGroup K] [Module ℝ K] {A : ScalarAlgebra K}
    (E : AlgebraEmbedding A (coefficients S)) (h : ¬ Function.Surjective E.linear) :
    ∃ u, coeffPair u u = 1 ∧ ∀ x, coeffPair (E.linear x) u = 0 := by
  let W : Submodule ℝ (Coeff hn F) := LinearMap.range E.linear
  have hW : W ≠ ⊤ := by
    intro htop
    apply h
    exact LinearMap.range_eq_top.mp (by simpa [W] using htop)
  have hdim : Module.finrank ℝ W + Module.finrank ℝ (Wᗮ) =
      Module.finrank ℝ (Coeff hn F) := Submodule.finrank_add_finrank_orthogonal W
  have hlt : Module.finrank ℝ W < Module.finrank ℝ (Coeff hn F) :=
    Submodule.finrank_lt hW
  have hpos : 0 < Module.finrank ℝ (Wᗮ) := by omega
  have : Nontrivial (Wᗮ) := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨v, hv⟩ := exists_ne (0 : Wᗮ)
  have hvV : (v : Coeff hn F) ≠ 0 := by
    intro hv0
    apply hv
    exact Subtype.ext hv0
  let z : J := (v : Coeff hn F)
  have hz : z ≠ 0 := by
    intro hz0
    apply hvV
    exact Subtype.ext hz0
  let q : ℝ := inner ℝ z z
  have hq : 0 < q := by dsimp [q]; exact real_inner_self_pos.mpr hz
  have hp : 0 < inner ℝ (F.p (first hn)) (F.p (first hn)) :=
    real_inner_self_pos.mpr (F.primitive (first hn)).ne_zero
  let c : ℝ := 2 * inner ℝ (F.p (first hn)) (F.p (first hn))
  have hc : 0 < c := by dsimp [c]; positivity
  let r : ℝ := Real.sqrt (c / q)
  let u : Coeff hn F := r • (v : Coeff hn F)
  have hsq : r * r = c / q := by
    dsimp [r]
    rw [← sq]
    exact Real.sq_sqrt (le_of_lt (div_pos hc hq))
  have hu : inner ℝ (u : J) (u : J) = c := by
    change inner ℝ (r • z) (r • z) = c
    rw [real_inner_smul_left, real_inner_smul_right]
    change r * (r * q) = c
    calc
      r * (r * q) = (r * r) * q := by ring
      _ = (c / q) * q := by rw [hsq]
      _ = c := div_mul_cancel₀ c hq.ne'
  refine ⟨u, ?_, ?_⟩
  · change inner ℝ (u : J) (u : J) / c = 1
    rw [hu]
    exact div_self hc.ne'
  · intro x
    have hx : inner ℝ (E.linear x : Coeff hn F) (v : Coeff hn F) = 0 :=
      Submodule.inner_right_of_mem_orthogonal
        (LinearMap.mem_range.mpr ⟨x, rfl⟩) v.property
    change inner ℝ ((E.linear x : Coeff hn F) : J) (u : J) / c = 0
    change inner ℝ ((E.linear x : Coeff hn F) : J) (r • z) / c = 0
    rw [real_inner_smul_right]
    have hxJ : inner ℝ ((E.linear x : Coeff hn F) : J) z = 0 := by
      simpa [z] using hx
    rw [hxJ]
    simp

-- Evaluate the associator on quaternion i, quaternion j, and the doubling unit using octMul.
theorem octonion_nonassoc : ∃ x y z : Oct,
    octAlg.mul (octAlg.mul x y) z ≠ octAlg.mul x (octAlg.mul y z) := by
  let qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  let qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩
  refine ⟨(qi, 0), (qj, 0), (0, 1), ?_⟩
  intro h
  have hk := congrArg QuaternionAlgebra.imK (congrArg Prod.snd h)
  simp [octAlg, double, quaternionAlg] at hk
  norm_num [qi, qj] at hk

theorem peirce_square {n : ℕ} (F : JordanFrame J n) {i j : Fin n} (hij : i ≠ j)
    (x : frameBlockRaw F i j) :
    (x : J) * x = (inner ℝ (x : J) (x : J) / (2 * inner ℝ (F.p i) (F.p i))) •
      (F.p i + F.p j) := by
  by_cases hx0 : (x : J) = 0
  · simp [hx0]
  have hx := (mem_frameBlockRaw_off hij).mp x.property
  obtain ⟨y, hy, z, hz, hsum⟩ := Submodule.mem_sup.mp
    (frameBlockRaw_mul_self_mem_sup F hij x.property x.property)
  rw [frameBlockRaw_self_eq_span] at hy hz
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hz
  have hpi : ((x : J) * x) * F.p i = a • F.p i := by
    simp only [← hsum, add_mul, smul_mul_assoc, F.orthIdem.idem,
      F.orthIdem.orth j i hij.symm, smul_zero, add_zero]
  have hxi : (x : J) * F.p i = (2 : ℝ)⁻¹ • (x : J) :=
    (EuclideanJordanAlgebra.mul_comm _ _).trans hx.1
  have hab : a = b := by
    have h := EuclideanJordanAlgebra.jordan (x : J) (F.p i)
    rw [hpi, hxi] at h
    simp only [mul_smul_comm, hxi, ← hsum, add_mul, smul_mul_assoc, hx.1, hx.2,
      smul_smul, ← add_smul] at h
    linear_combination 4 * (smul_left_injective ℝ hx0 h)
  have ha : a = inner ℝ (x : J) (x : J) / (2 * inner ℝ (F.p i) (F.p i)) := by
    have h := congrArg (fun y : J => inner ℝ y (F.p i)) hpi
    rw [EuclideanJordanAlgebra.inner_assoc', F.orthIdem.idem,
      EuclideanJordanAlgebra.inner_assoc, hxi, real_inner_smul_right, real_inner_smul_left] at h
    apply (eq_div_iff (mul_ne_zero two_ne_zero
      (inner_self_ne_zero.mpr (F.primitive i).ne_zero))).2
    linear_combination -2 * h
  rw [← hsum, ← hab, ← smul_add, ha]

theorem peirce_link_inverse {n : ℕ} (F : JordanFrame J n)
    {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (u : frameBlockRaw F i j) (hu : (u : J) * u = F.p i + F.p j)
    (x : frameBlockRaw F j k) :
    (2 : ℝ) • ((u : J) * ((2 : ℝ) • ((u : J) * x))) = (x : J) := by
  obtain ⟨hui, huj⟩ := (mem_frameBlockRaw_off hij).mp u.property
  obtain ⟨hxj, hxk⟩ := (mem_frameBlockRaw_off hjk).mp x.property
  have huk : F.p k * (u : J) = 0 :=
    frame_mul_eq_zero_of_eigen_half F hij hik.symm hjk.symm hui huj
  have hxi : F.p i * (x : J) = 0 :=
    frame_mul_eq_zero_of_eigen_half F hjk hij hik hxj hxk
  -- Finite dimensionality lets us apply the product rule to Jordan multiplication.
  let B : J →L[ℝ] J →L[ℝ] J :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp (jmulₗ J))
  have hprod {f g : ℝ → J} {v w : J}
      (hf : HasDerivAt f v 0) (hg : HasDerivAt g w 0) :
      HasDerivAt (fun t => f t * g t) (f 0 * w + v * g 0) 0 :=
    B.hasDerivAt_of_bilinear (fun _ => hf) (fun _ => hg)
  -- Differentiate the Jordan identity along `a + t • b` at `t = 0`.
  have hlin (a b c : J) :
      (b * c) * (a * a) + (2 : ℝ) • ((a * c) * (a * b)) =
        b * (c * (a * a)) + (2 : ℝ) • (a * (c * (a * b))) := by
    let f (t : ℝ) := a + t • b
    have hf : HasDerivAt f b 0 := by
      simpa only [f, id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
    have hc : HasDerivAt (fun _ : ℝ => c) 0 0 := hasDerivAt_const 0 c
    have hs := hprod hf hf
    have hleft := hprod (hprod hf hc) hs
    have hright := hprod hf (hprod hc hs)
    have heq : (fun t => (f t * c) * (f t * f t)) = (fun t => f t * (c * (f t * f t))) :=
      funext fun t => jmulₗ_jordan (J := J) (f t) c
    rw [heq] at hleft
    simpa only [f, zero_smul, add_zero, zero_add, mul_zero, zero_mul,
      EuclideanJordanAlgebra.mul_comm b a, ← two_smul ℝ,
      smul_mul_assoc, mul_smul_comm, add_comm] using hleft.unique hright
  have huxk : F.p k * ((u : J) * (x : J)) = (2⁻¹ : ℝ) • ((u : J) * (x : J)) := by
    simpa only [F.orthIdem.idem k, huk, mul_zero, smul_zero, add_zero,
      EuclideanJordanAlgebra.mul_comm ((u : J) * (x : J)) (F.p k),
      EuclideanJordanAlgebra.mul_comm (x : J) (F.p k), hxk, mul_smul_comm] using
      hlin (F.p k) (u : J) (x : J)
  have h := hlin (u : J) (x : J) (F.p k)
  simp only [hu, EuclideanJordanAlgebra.mul_comm (u : J) (F.p k), huk,
    EuclideanJordanAlgebra.mul_comm (x : J) (F.p k), hxk,
    mul_add, F.orthIdem.orth k i hik.symm, F.orthIdem.orth k j hjk.symm,
    smul_mul_assoc, mul_smul_comm, zero_mul, mul_zero, smul_zero, zero_add, add_zero,
    EuclideanJordanAlgebra.mul_comm (x : J) (F.p i), hxi,
    EuclideanJordanAlgebra.mul_comm (x : J) (F.p j), hxj, huxk] at h
  rw [mul_smul_comm]
  linear_combination (norm := module) (-4 : ℝ) • h

theorem normalize_link {n : ℕ} (F : JordanFrame J n) {i j : Fin n} (hij : i ≠ j)
    (x : frameBlockRaw F i j) (hx : (x : J) ≠ 0) :
    ∃ u : frameBlockRaw F i j, (u : J) * u = F.p i + F.p j := by
  obtain ⟨hi, hj⟩ := (mem_frameBlockRaw_off hij).mp x.property
  have hsq := frameBlockRaw_mul_self_mem_sup F hij x.property x.property
  rw [frameBlockRaw_self_eq_span, frameBlockRaw_self_eq_span] at hsq
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hsq
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hz
  have hpi : ((x : J) * x) * F.p i = a • F.p i := by
    rw [EuclideanJordanAlgebra.mul_comm _ (F.p i), ← hyz]
    simp only [mul_add, mul_smul_comm, F.orthIdem.idem i, F.orthIdem.orth i j hij,
      smul_zero, add_zero]
  have he := EuclideanJordanAlgebra.jordan (x : J) (F.p i)
  rw [hpi, ← hyz] at he
  simp only [mul_smul_comm, EuclideanJordanAlgebra.mul_comm (x : J) (F.p i),
    hi, add_mul, smul_mul_assoc, hj, smul_smul, ← add_smul, smul_left_inj hx] at he
  have hab : a = b := by linarith
  have hsquare : (x : J) * x = a • (F.p i + F.p j) := by
    rw [← hyz, ← hab, smul_add]
  have hfix : (F.p i + F.p j) * (x : J) = x := by
    rw [add_mul, hi, hj, ← add_smul]
    norm_num
  have ha : 0 < a := by
    have h := EuclideanJordanAlgebra.inner_assoc (x : J) (x : J) (F.p i + F.p j)
    rw [hsquare, real_inner_smul_left, EuclideanJordanAlgebra.mul_comm (x : J) (F.p i + F.p j),
      hfix] at h
    have hpos := real_inner_self_pos.mpr hx
    rw [← h] at hpos
    exact pos_of_mul_pos_left hpos real_inner_self_nonneg
  refine ⟨(Real.sqrt a)⁻¹ • x, ?_⟩
  change ((Real.sqrt a)⁻¹ • (x : J)) * ((Real.sqrt a)⁻¹ • (x : J)) = _
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, hsquare, smul_smul,
    ← mul_inv_rev, Real.mul_self_sqrt ha.le, inv_mul_cancel₀ ha.ne', one_smul]

theorem rank_two_atom_norm (hJ : Simple J) (F : JordanFrame J 2) :
    inner ℝ (F.p 0) (F.p 0) = inner ℝ (F.p 1) (F.p 1) := by
  classical
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have horth01 := F.orthIdem.orth 0 1 h01
  have horth10 := F.orthIdem.orth 1 0 h01.symm
  -- If the off-diagonal block vanishes, the first atom spans a proper nonzero ideal.
  obtain ⟨u, hu, hnu⟩ : ∃ u ∈ Block F 0 1, u ≠ 0 := by
    by_contra! hn
    let S : Submodule ℝ J := ℝ ∙ F.p 0
    have hp0 : F.p 0 ∈ S := Submodule.mem_span_singleton_self _
    have hmap : S.comap (jmulₗ J (F.p 0)) = ⊤ := by
      apply top_unique
      rw [← frame_peirce_span F]
      apply Submodule.span_le.mpr
      rintro x (⟨i, rfl⟩ | ⟨i, j, hij, hx⟩)
      · suffices ∀ k : Fin 2, F.p 0 * F.p k ∈ S from this i
        rw [Fin.forall_fin_two, F.orthIdem.idem, horth01]
        exact ⟨hp0, S.zero_mem⟩
      · have hx' : x ∈ Block F 0 1 := by
          fin_cases i <;> fin_cases j
          · exact (hij rfl).elim
          · exact hx
          · exact ⟨hx.2, hx.1⟩
          · exact (hij rfl).elim
        rw [hn x hx']
        exact Submodule.zero_mem _
    have hi : Ideal S := by
      intro x y hy
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [mul_smul_comm, EuclideanJordanAlgebra.mul_comm x (F.p 0)]
      have hx : x ∈ S.comap (jmulₗ J (F.p 0)) := hmap.symm ▸ Submodule.mem_top
      exact S.smul_mem r hx
    rcases hJ.2 S hi with hbot | htop
    · exact (F.primitive 0).ne_zero (by simpa only [hbot, Submodule.mem_bot] using hp0)
    · have hp1 : F.p 1 ∈ S := htop.symm ▸ Submodule.mem_top
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hp1
      have hz : F.p 1 * (r • F.p 0) = F.p 1 * F.p 1 := congrArg (fun z => F.p 1 * z) hr
      rw [mul_smul_comm, horth10, smul_zero, F.orthIdem.idem] at hz
      exact (F.primitive 1).ne_zero hz.symm
  have hu0 : u * F.p 0 = (1 / 2 : ℝ) • u := (EuclideanJordanAlgebra.mul_comm _ _).trans hu.1
  have hu1 : u * F.p 1 = (1 / 2 : ℝ) • u := (EuclideanJordanAlgebra.mul_comm _ _).trans hu.2
  have hur : u ∈ frameBlockRaw F 0 1 :=
    (mem_frameBlockRaw_off h01).mpr (by simpa only [Block, Set.mem_ofPred_eq, one_div] using hu)
  have hsq := frameBlockRaw_mul_self_mem_sup F h01 hur hur
  rw [frameBlockRaw_self_eq_span, frameBlockRaw_self_eq_span] at hsq
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hsq
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hz
  have hs : u * u = a • F.p 0 + b • F.p 1 := hyz.symm
  -- Apply the Jordan identity to u and the difference of the atoms to get a = b.
  have hd : u * (F.p 0 - F.p 1) = 0 := by rw [mul_sub, hu0, hu1, sub_self]
  have hm : (u * u) * (F.p 0 - F.p 1) = a • F.p 0 - b • F.p 1 := by
    rw [hs, add_mul, smul_mul_assoc, smul_mul_assoc]
    simp only [mul_sub, F.orthIdem.idem, horth01, horth10, sub_zero, zero_sub, smul_neg,
      ← sub_eq_add_neg]
  have hj := EuclideanJordanAlgebra.jordan u (F.p 0 - F.p 1)
  rw [hd, mul_zero, hm, mul_sub, mul_smul_comm, mul_smul_comm, hu0, hu1, ← sub_smul] at hj
  have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hab : a = b := sub_eq_zero.mp ((smul_eq_zero.mp hj).resolve_right (smul_ne_zero hhalf hnu))
  rw [← hab, ← smul_add] at hs
  have hpair : inner ℝ (u * u) (F.p 0) = inner ℝ (u * u) (F.p 1) := by
    simp only [EuclideanJordanAlgebra.inner_assoc, hu0, hu1]
  rw [hs, real_inner_smul_left, real_inner_smul_left] at hpair
  have hna : a ≠ 0 := by
    intro ha
    have hz := EuclideanJordanAlgebra.inner_assoc u u (1 : J)
    rw [hs, ha, zero_smul, inner_zero_left, EuclideanJordanAlgebra.mul_one'] at hz
    exact hnu (inner_self_eq_zero.mp hz.symm)
  have heq := mul_left_cancel₀ hna hpair
  rw [inner_add_left, inner_add_left, real_inner_comm (F.p 0) (F.p 1)] at heq
  linarith only [heq]

theorem rank_two_spin_model (F : JordanFrame J 2)
    (hsq : ∀ x : scalarComplement (J := J),
      (x : J) * x = (inner ℝ (x : J) (x : J) / inner ℝ (1 : J) 1) • (1 : J)) :
    Nonempty (SpinModel J (Module.finrank ℝ (scalarComplement (J := J)))) := by
  have hone : (1 : J) ≠ 0 := by
    intro h
    have hp := EuclideanJordanAlgebra.one_mul (F.p 0)
    rw [h, zero_mul] at hp
    exact (F.primitive 0).ne_zero hp.symm
  let S := scalarComplement (J := J)
  let d := Module.finrank ℝ S
  have hpolar (x y : S) :
      (x : J) * y = (inner ℝ (x : J) y / inner ℝ (1 : J) 1) • (1 : J) := by
    have hexp : ((x : J) + y) * ((x : J) + y) =
        (x : J) * x + (y : J) * y + (2 : ℝ) • ((x : J) * y) := by
      rw [add_mul, mul_add, mul_add, EuclideanJordanAlgebra.mul_comm (y : J) x, two_smul]
      abel
    have hcoef : inner ℝ ((x : J) + y) ((x : J) + y) / inner ℝ (1 : J) 1 =
        inner ℝ (x : J) x / inner ℝ (1 : J) 1 + inner ℝ (y : J) y / inner ℝ (1 : J) 1 +
        2 * (inner ℝ (x : J) y / inner ℝ (1 : J) 1) := by
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm (x : J) y]
      ring
    have h := hsq (x + y)
    simp only [Submodule.coe_add] at h
    rw [hexp, hsq x, hsq y, hcoef, add_smul, add_smul, ← smul_smul] at h
    exact smul_right_injective J two_ne_zero (add_left_cancel h)
  have hn : ‖(1 : J)‖ ≠ 0 := norm_ne_zero_iff.mpr hone
  let e : Vec d ≃ₗᵢ[ℝ] S := (stdOrthonormalBasis ℝ S).repr.symm
  let q : Vec d ≃ₗ[ℝ] S := e.toLinearEquiv.trans (LinearEquiv.smulOfNeZero ℝ S _ hn)
  have hq (u v : Vec d) : (q u : J) * (q v : J) = inner ℝ u v • (1 : J) := by
    have hinner : inner ℝ (e u : J) (e v : J) = inner ℝ u v := e.inner_map_map u v
    change (‖(1 : J)‖ • (e u : J)) * (‖(1 : J)‖ • (e v : J)) = _
    rw [smul_mul_assoc, mul_smul_comm, hpolar (e u) (e v), hinner, smul_smul, smul_smul,
      ← pow_two ‖(1 : J)‖, real_inner_self_eq_norm_sq, mul_div_cancel₀ _ (pow_ne_zero 2 hn)]
  let T : Spin d ≃ₗ[ℝ] J :=
    ((LinearEquiv.toSpanNonzeroSingleton ℝ J (1 : J) hone).prodCongr q).trans
      (Submodule.prodEquivOfIsCompl (ℝ ∙ (1 : J)) S (Submodule.isCompl_orthogonal _))
  have hT (a : Spin d) : T a = a.1 • (1 : J) + (q a.2 : J) := rfl
  have hTmul (a b : Spin d) : T (spinMul a b) = T a * T b := by
    simp only [hT, spinMul, map_add, map_smul, Submodule.coe_add, Submodule.coe_smul,
      add_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      EuclideanJordanAlgebra.one_mul, EuclideanJordanAlgebra.mul_one', smul_add, smul_smul, hq,
      _root_.mul_comm b.1 a.1]
    abel
  refine ⟨⟨T.symm, ?_, ?_⟩⟩
  · apply T.injective
    rw [LinearEquiv.apply_symm_apply, hT]
    simp [spinUnit]
  · intro x y
    apply T.injective
    simpa only [LinearEquiv.apply_symm_apply] using (hTmul (T.symm x) (T.symm y)).symm

theorem coeff_norm {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} {U : Spokes hn F}
    (S : Slots U) (x y : Coeff hn F) :
    coeffPair (coeffMul S x y) (coeffMul S x y) =
      coeffPair x x * coeffPair y y := by
  let N (z : J) := inner ℝ z z
  have hc := EuclideanJordanAlgebra.mul_comm (J := J)
  have hlin (a b c : J) :
      (a * a) * (b * c) + (2 : ℝ) • ((a * b) * (a * c)) =
        b * ((a * a) * c) + (2 : ℝ) • (a * ((a * b) * c)) := by
    have hp := EuclideanJordanAlgebra.jordan (a + b) c
    have hm := EuclideanJordanAlgebra.jordan (a - b) c
    have hb := EuclideanJordanAlgebra.jordan b c
    simp only [mul_add, add_mul, mul_sub, hc] at hp hm hb ⊢
    linear_combination (norm := module) (-(1 / 2 : ℝ)) • hp + (1 / 2 : ℝ) • hm + hb
  have den_ne (a : Fin n) : 2 * N (F.p a) ≠ 0 :=
    mul_ne_zero (by norm_num) (fun h => F.p_ne_zero a (inner_self_eq_zero.mp h))
  have hp_orth {a b : Fin n} (hab : a ≠ b) : inner ℝ (F.p a) (F.p b) = 0 := by
    calc
      inner ℝ (F.p a) (F.p b) = inner ℝ (F.p a * F.p a) (F.p b) := by
        rw [F.orthIdem.idem a]
      _ = 0 := by
        rw [EuclideanJordanAlgebra.inner_assoc, F.orthIdem.orth a b hab, inner_zero_right]
  have hpair (v : J) (a : Fin n) (ha : F.p a * v = (2 : ℝ)⁻¹ • v) :
      inner ℝ (v * v) (F.p a) = (2 : ℝ)⁻¹ * N v := by
    rw [EuclideanJordanAlgebra.inner_assoc, hc v (F.p a), ha, real_inner_smul_right]
  have hlink {a b : Fin n} (hab : a ≠ b) (v : frameBlockRaw F a b)
      (hv : (v : J) * v = F.p a + F.p b) :
      N (v : J) = 2 * N (F.p a) ∧ N (v : J) = 2 * N (F.p b) := by
    obtain ⟨ha, hb⟩ := (mem_frameBlockRaw_off hab).mp v.property
    have ea := hpair v a ha
    have eb := hpair v b hb
    rw [hv, inner_add_left, hp_orth hab.symm, add_zero] at ea
    rw [hv, inner_add_left, hp_orth hab, zero_add] at eb
    change N (F.p a) = _ at ea
    change N (F.p b) = _ at eb
    exact ⟨by linarith only [ea], by linarith only [eb]⟩
  -- A middle product has a squared-norm formula with the shared atom in the denominator.
  have hmiddle {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
      {v w : J} (hv : v ∈ frameBlockRaw F a b) (hw : w ∈ frameBlockRaw F b c) :
      N ((2 : ℝ) • (v * w)) = N v * N w / (2 * N (F.p b)) := by
    obtain ⟨hva, hvb⟩ := (mem_frameBlockRaw_off hab).mp hv
    obtain ⟨hwb, hwc⟩ := (mem_frameBlockRaw_off hbc).mp hw
    have hprod := ((mem_frameBlockRaw_off hac).mp (frameBlockRaw_mul_middle F hab hbc hac hv hw)).2
    have hvz := frame_mul_eq_zero_of_eigen_half F hab hac.symm hbc.symm hva hvb
    have hwz := frame_mul_eq_zero_of_eigen_half F hbc hab hac hwb hwc
    obtain ⟨u, hu, z, hz, hsq⟩ := Submodule.mem_sup.mp (frameBlockRaw_mul_self_mem_sup F hab hv hv)
    rw [frameBlockRaw_self_eq_span, Submodule.mem_span_singleton] at hu hz
    obtain ⟨r, rfl⟩ := hu
    obtain ⟨s, rfl⟩ := hz
    have hsqz : F.p c * (v * v) = 0 := by
      simp only [← hsq, mul_add, mul_smul_comm, F.orthIdem.orth c a hac.symm,
        F.orthIdem.orth c b hbc.symm, smul_zero, add_zero]
    have hl := hlin v w (F.p c)
    simp only [hc w (F.p c), hwc, hc v (F.p c), hvz, mul_zero, smul_zero, add_zero,
      hc (v * v) (F.p c), hsqz, zero_add, hc (v * w) (F.p c), hprod, mul_smul_comm,
      smul_smul] at hl
    norm_num at hl
    rw [← hsq] at hl
    simp only [add_mul, smul_mul_assoc, hwz, hwb, smul_zero, zero_add, smul_smul] at hl
    have hs : s = N v / (2 * N (F.p b)) := by
      have e := hpair v b hvb
      rw [← hsq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        hp_orth hab, mul_zero, zero_add] at e
      change s * N (F.p b) = _ at e
      apply (eq_div_iff (den_ne b)).2
      linarith only [e]
    calc
      N ((2 : ℝ) • (v * w)) = s * N w := by
        dsimp only [N]
        rw [real_inner_smul_left, real_inner_smul_right, EuclideanJordanAlgebra.inner_assoc,
          ← hl, real_inner_smul_right]
        ring
      _ = _ := by rw [hs, div_mul_eq_mul_div]
  let i := first hn
  let j := second hn
  let k := third hn
  have hij : i < j := by change 0 < 1; decide
  have hjk : j < k := by change 1 < 2; decide
  have hik : i < k := by change 0 < 2; decide
  let u := baseUnit U
  let v := U.link k hik.ne.symm
  have hu : (u : J) * u = F.p i + F.p j := U.square j hij.ne.symm
  have hv : (v : J) * v = F.p i + F.p k := U.square k hik.ne.symm
  have u_rev : (u : J) ∈ frameBlockRaw F j i := by
    rw [frameBlockRaw_comm F j i]
    exact u.property
  let m : J := (2 : ℝ) • ((u : J) * (v : J))
  have m_mem : m ∈ frameBlockRaw F j k := (frameBlockRaw F j k).smul_mem _
    (frameBlockRaw_mul_middle F hij.ne.symm hik.ne hjk.ne u_rev v.property)
  have nm : N m = 2 * N (F.p j) := by
    change N ((2 : ℝ) • ((u : J) * (v : J))) = _
    rw [hmiddle hij.ne.symm hik.ne hjk.ne u_rev v.property,
      (hlink hik.ne v hv).1, mul_div_cancel_right₀ _ (den_ne i), (hlink hij.ne u hu).2]
  -- The slots on the reference triangle preserve the ambient squared norm.
  have slotij_eq (z : Coeff hn F) : (S.upper i j hij z : J) = (z : J) := by
    rw [S.formula, orderedSlot, dif_pos (show i = first hn from rfl), spokeSlot,
      if_pos (show j = second hn from rfl)]
  have slotik_eq (z : Coeff hn F) :
      (S.upper i k hik z : J) = (2 : ℝ) • ((z : J) * m) := by
    rw [S.formula, orderedSlot, dif_pos (show i = first hn from rfl), spokeSlot,
      if_neg (show k ≠ second hn from hjk.ne.symm)]
  have norm_ik (z : Coeff hn F) : N (S.upper i k hik z : J) = N (z : J) := by
    rw [slotik_eq, hmiddle hij.ne hjk.ne hik.ne z.property m_mem,
      nm, mul_div_cancel_right₀ _ (den_ne j)]
  have slotjk_eq (z : Coeff hn F) :
      (S.upper j k hjk z : J) = (2 : ℝ) • ((u : J) * (S.upper i k hik z : J)) := by
    rw [slotik_eq, S.formula, orderedSlot, dif_neg (show j ≠ first hn from hij.ne.symm),
      spokeSlot, if_neg (show k ≠ second hn from hjk.ne.symm)]
    rfl
  have norm_jk (z : Coeff hn F) : N (S.upper j k hjk z : J) = N (z : J) := by
    rw [slotjk_eq, hmiddle hij.ne.symm hik.ne hjk.ne u_rev (S.upper i k hik z).property,
      (hlink hij.ne u hu).1, mul_comm (2 * N (F.p i)), mul_div_cancel_right₀ _ (den_ne i),
      norm_ik]
  have hmul : (S.upper i k hik (coeffMul S x y) : J) =
      (2 : ℝ) • ((S.upper i j hij x : J) * (S.upper j k hjk y : J)) := by
    simp only [coeffMul, i, j, k, LinearEquiv.apply_symm_apply]
  change N (coeffMul S x y : J) / (2 * N (F.p i)) =
    N (x : J) / (2 * N (F.p i)) * (N (y : J) / (2 * N (F.p i)))
  rw [← norm_ik (coeffMul S x y), hmul,
    hmiddle hij.ne hjk.ne hik.ne (S.upper i j hij x).property (S.upper j k hjk y).property,
    slotij_eq, norm_jk, ← (hlink hij.ne u hu).2, (hlink hij.ne u hu).1, div_div, div_mul_div_comm]

theorem coeff_bilinear {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} {U : Spokes hn F}
    (S : Slots U) :
    ∃ m : Coeff hn F →ₗ[ℝ] Coeff hn F →ₗ[ℝ] Coeff hn F, ∀ x y, m x y = coeffMul S x y := by
  let i := first hn
  let j := second hn
  let k := third hn
  have hij : i < j := by change 0 < 1; decide
  have hjk : j < k := by change 1 < 2; decide
  have hik : i < k := by change 0 < 2; decide
  let f : Coeff hn F →ₗ[ℝ] Coeff hn F →ₗ[ℝ] J :=
    (2 : ℝ) • (jmulₗ J).compl₁₂
      ((frameBlockRaw F i j).subtype.comp (S.upper i j hij).toLinearMap)
      ((frameBlockRaw F j k).subtype.comp (S.upper j k hjk).toLinearMap)
  let B := frameBlockRaw F i k
  let c : J →ₗ[ℝ] Coeff hn F :=
    (S.upper i k hik).symm.toLinearMap.comp B.orthogonalProjectionOnto.toLinearMap
  refine ⟨f.compr₂ c, fun x y => ?_⟩
  let z : B := ⟨f x y, B.smul_mem 2 (frameBlockRaw_mul_middle F hij.ne hjk.ne hik.ne
    (S.upper i j hij x).property (S.upper j k hjk y).property)⟩
  exact congrArg (S.upper i k hik).symm (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self z)

theorem base_triangle {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} {U : Spokes hn F}
    (S : Slots U) (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hbase : i = first hn ∨ j = first hn ∨ k = first hn) (x y : Coeff hn F) :
    (2 : ℝ) • (slot S i j hij x * slot S j k hjk y) =
      slot S i k hik (coeffMul S x y) := by
  classical
  -- Use twice the Jordan product on the off-diagonal blocks.
  let t (a b : J) : J := (2 : ℝ) • (a * b)
  have tc (a b : J) : t a b = t b a := by
    exact congrArg (fun z : J => (2 : ℝ) • z) (EuclideanJordanAlgebra.mul_comm a b)
  have ta (a b c : J) : t (a + b) c = t a c + t b c := by
    simp only [t, add_mul, smul_add]
  have at' (a b c : J) : t a (b + c) = t a b + t a c := by
    rw [tc a _, ta, tc b a, tc c a]
  have ts (r : ℝ) (a b : J) : t (r • a) b = r • t a b := by
    simp only [t, smul_mul_assoc, smul_smul, mul_comm (2 : ℝ) r]
  have st (r : ℝ) (a b : J) : t a (r • b) = r • t a b := by
    rw [tc a _, ts, tc b a]
  have tz (a : J) : t a 0 = 0 := by simp [t]
  have zt (a : J) : t 0 a = 0 := by rw [tc, tz]
  have td (a b c : J) : t (a - b) c = t a c - t b c := by
    simp only [t, sub_mul, smul_sub]
  have dt (a b c : J) : t a (b - c) = t a b - t a c := by
    rw [tc a _, td, tc b a, tc c a]
  have polar (a b c d : J) :
      t a (t (t b c) d) + t b (t (t a c) d) + t c (t (t a b) d) =
      t (t b c) (t a d) + t (t a c) (t b d) + t (t a b) (t c d) := by
    let E (v : J) := t v (t (t v v) d) - t (t v v) (t v d)
    have h (v : J) : E v = 0 := by
      simp only [E, t, mul_smul_comm, smul_mul_assoc, EuclideanJordanAlgebra.jordan, sub_self]
    have he : E (a + b + c) - E (a + b) - E (b + c) - E (c + a) + E a + E b + E c = 0 := by
      simp only [h, sub_self, add_zero]
    have hc : E (a + b + c) - E (a + b) - E (b + c) - E (c + a) + E a + E b + E c =
        (2 : ℝ) • ((t a (t (t b c) d) + t b (t (t a c) d) + t c (t (t a b) d)) -
          (t (t b c) (t a d) + t (t a c) (t b d) + t (t a b) (t c d))) := by
      rw [two_smul]
      simp only [E, ta, at', tc b a, tc c a, tc c b]
      abel
    rw [hc] at he
    exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left (by norm_num))
  have flip {a b : Fin n} {v : J} (h : v ∈ frameBlockRaw F a b) :
      v ∈ frameBlockRaw F b a := by simpa only [frameBlockRaw_comm F b a] using h
  have middle {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) {v w : J}
      (hv : v ∈ frameBlockRaw F a b) (hw : w ∈ frameBlockRaw F b c) :
      t v w ∈ frameBlockRaw F a c :=
    (frameBlockRaw F a c).smul_mem 2 (frameBlockRaw_mul_middle F hab hbc hac hv hw)
  have half {a b : Fin n} (hab : a ≠ b) {v : J} (hv : v ∈ frameBlockRaw F a b) :
      t (F.p a) v = v := by
    simp only [t, ((mem_frameBlockRaw_off hab).mp hv).1, smul_smul,
      mul_inv_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num), one_smul]
  have outside {a b c : Fin n} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) {v : J}
      (hv : v ∈ frameBlockRaw F a b) : t (F.p c) v = 0 := by
    obtain ⟨h₁, h₂⟩ := (mem_frameBlockRaw_off hab).mp hv
    simp only [t, frame_mul_eq_zero_of_eigen_half F hab hca hcb h₁ h₂, smul_zero]
  have path {a b c d : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d)
      (hac : a ≠ c) (hbd : b ≠ d) (had : a ≠ d) {v w z : J}
      (hv : v ∈ frameBlockRaw F a b) (hw : w ∈ frameBlockRaw F b c)
      (hz : z ∈ frameBlockRaw F c d) : t (t v w) z = t v (t w z) := by
    have h := polar v w z (F.p a)
    have hd : t v z = 0 := by
      simp only [t, frameBlockRaw_mul_disjoint F hac had hbc hbd hv hz, smul_zero]
    rw [tc (t w z) _, outside hbd hab had (middle hbc hcd hbd hw hz),
      hd, zt, tz, tz, tc (t v w) _, half hac (middle hab hbc hac hv hw),
      tc v (F.p a), half hab hv, tc w (F.p a), outside hbc hab hac hw,
      tc z (F.p a), outside hcd hac had hz] at h
    simpa only [tz, zero_add, add_zero, tc z (t v w), tc (t w z) v] using h
  have adj (a b c : J) : inner ℝ (t a b) c = inner ℝ b (t a c) := by
    simp only [t, real_inner_smul_left, real_inner_smul_right, EuclideanJordanAlgebra.inner_assoc]
  have orth {a b : Fin n} (hab : a ≠ b) : inner ℝ (F.p a) (F.p b) = 0 := by
    calc
      _ = inner ℝ (F.p a * F.p a) (F.p b) := by rw [F.orthIdem.idem a]
      _ = 0 := by rw [EuclideanJordanAlgebra.inner_assoc, F.orthIdem.orth a b hab, inner_zero_right]
  let pn (a : Fin n) := inner ℝ (F.p a) (F.p a)
  have pn_ne (a : Fin n) : pn a ≠ 0 := by
    exact fun h => (F.primitive a).2.1 (inner_self_eq_zero.mp h)
  have pairAt {a b : Fin n} (hab : a ≠ b) {v w : J} (hw : w ∈ frameBlockRaw F a b) :
      inner ℝ (v * w) (F.p a) = (2 : ℝ)⁻¹ * inner ℝ v w := by
    rw [EuclideanJordanAlgebra.mul_comm v w, EuclideanJordanAlgebra.inner_assoc,
      EuclideanJordanAlgebra.mul_comm w (F.p a), ((mem_frameBlockRaw_off hab).mp hw).1,
      real_inner_smul_right]
  have decomp {a b : Fin n} (hab : a ≠ b) {v w : J}
      (hv : v ∈ frameBlockRaw F a b) (hw : w ∈ frameBlockRaw F a b) :
      v * w = ((2 : ℝ)⁻¹ * inner ℝ v w / pn a) • F.p a +
        ((2 : ℝ)⁻¹ * inner ℝ v w / pn b) • F.p b := by
    obtain ⟨r, hr, s, hs, hrs⟩ := Submodule.mem_sup.mp (frameBlockRaw_mul_self_mem_sup F hab hv hw)
    rw [frameBlockRaw_self_eq_span F a, Submodule.mem_span_singleton] at hr
    rw [frameBlockRaw_self_eq_span F b, Submodule.mem_span_singleton] at hs
    obtain ⟨α, rfl⟩ := hr
    obtain ⟨β, rfl⟩ := hs
    have hα := congrArg (fun z : J => inner ℝ z (F.p a)) hrs
    have hβ := congrArg (fun z : J => inner ℝ z (F.p b)) hrs
    simp only [inner_add_left, real_inner_smul_left, orth hab, orth hab.symm,
      mul_zero, zero_add, add_zero, pairAt hab hw, pairAt hab.symm (flip hw)] at hα hβ
    rw [← (eq_div_iff (pn_ne a)).mpr hα, ← (eq_div_iff (pn_ne b)).mpr hβ]
    exact hrs.symm
  have unit_norm {a b : Fin n} (hab : a ≠ b) {u : J} (hu : u ∈ frameBlockRaw F a b)
      (hsq : u * u = F.p a + F.p b) : inner ℝ u u = 2 * pn a := by
    have h := pairAt hab hu (v := u)
    rw [hsq, inner_add_left, orth hab.symm, add_zero] at h
    change pn a = (2 : ℝ)⁻¹ * inner ℝ u u at h
    linarith
  have mix {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) {v w z : J}
      (hv : v ∈ frameBlockRaw F a b) (hw : w ∈ frameBlockRaw F a b)
      (hz : z ∈ frameBlockRaw F b c) :
      t v (t w z) + t w (t v z) = (inner ℝ v w / pn b) • z := by
    let α := (2 : ℝ)⁻¹ * inner ℝ v w / pn a
    let β := (2 : ℝ)⁻¹ * inner ℝ v w / pn b
    have hde : t v w = (2 : ℝ) • (α • F.p a + β • F.p b) :=
      congrArg (fun z : J => (2 : ℝ) • z) (decomp hab hv hw)
    have h := polar v w z (F.p b)
    rw [tc (t w z) _, outside hac hab.symm hbc (middle hab hbc hac hw hz),
      tc (t v z) _, outside hac hab.symm hbc (middle hab hbc hac hv hz),
      tz, tz, zero_add, zero_add, tc v (F.p b), tc w (F.p b), tc z (F.p b),
      half hab.symm (flip hv), half hab.symm (flip hw), half hbc hz,
      tc (t w z) v, tc (t v z) w] at h
    have h₁ : t (t v w) z = (2 * β : ℝ) • z := by
      rw [hde, ts, ta, ts, ts, outside hbc hab hac hz, half hbc hz]
      simp only [smul_zero, zero_add, smul_smul]
    have h₂ : t (t v w) (F.p b) = (4 * β : ℝ) • F.p b := by
      rw [hde, ts, ta, ts, ts]
      simp only [t, F.orthIdem.orth a b hab, F.orthIdem.idem b,
        smul_zero, zero_add, smul_smul]
      congr 1
      ring
    rw [h₁, h₂, st, tc z _, half hbc hz] at h
    have hb : 2 * β = inner ℝ v w / pn b := by dsimp [β]; ring
    rw [← hb]
    calc
      _ = (4 * β : ℝ) • z - (2 * β : ℝ) • z := eq_sub_of_add_eq h.symm
      _ = _ := by module
  -- Normalized links give involutive transports, and polarization gives the reflection rule.
  let wt (u v : J) : ℝ := 2 * inner ℝ v u / inner ℝ u u
  let R (u v : J) : J := wt u v • u - v
  have inverse {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) {u z : J}
      (hu : u ∈ frameBlockRaw F a b) (hsq : u * u = F.p a + F.p b)
      (hz : z ∈ frameBlockRaw F b c) : t u (t u z) = z := by
    have h := mix hab hbc hac hu hu hz
    rw [unit_norm hab.symm (flip hu) (by simpa only [add_comm] using hsq),
      mul_div_cancel_right₀ _ (pn_ne b), ← two_smul ℝ] at h
    exact (smul_right_injective J (show (2 : ℝ) ≠ 0 by norm_num)) h
  have iso {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) {u v w : J}
      (hu : u ∈ frameBlockRaw F a b) (hsq : u * u = F.p a + F.p b)
      (hw : w ∈ frameBlockRaw F b c) : inner ℝ (t u v) (t u w) = inner ℝ v w := by
    rw [adj, inverse hab hbc hac hu hsq hw]
  have unit_middle {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) {u v : J}
      (hu : u ∈ frameBlockRaw F a b) (hv : v ∈ frameBlockRaw F b c)
      (huq : u * u = F.p a + F.p b) (hvq : v * v = F.p b + F.p c) :
      t u v * t u v = F.p a + F.p c := by
    have hm := middle hab hbc hac hu hv
    have ha : inner ℝ (t u v) (t u v) = 2 * pn a := by
      rw [tc u v, iso hbc.symm hab.symm hac.symm (flip hv) (by simpa only [add_comm] using hvq)
        (flip hu), unit_norm hab hu huq]
    have hc : inner ℝ (t u v) (t u v) = 2 * pn c := by
      rw [iso hab hbc hac hu huq hv, unit_norm hbc.symm (flip hv) (by simpa only [add_comm] using hvq)]
    rw [decomp hac hm hm]
    have he (r : Fin n) : (2 : ℝ)⁻¹ * (2 * pn r) / pn r = 1 := by
      field_simp [pn_ne r]
    rw [ha, he]
    have hpn : pn a = pn c := by linarith [ha.symm.trans hc]
    rw [hpn, he, one_smul, one_smul]
  have twist {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) {u v z : J}
      (hu : u ∈ frameBlockRaw F a b) (hsq : u * u = F.p a + F.p b)
      (hv : v ∈ frameBlockRaw F a b) (hz : z ∈ frameBlockRaw F b c) :
      t u (t v z) = t (R u v) (t u z) ∧ t v (t u z) = t u (t (R u v) z) := by
    have hs := mix hab hbc hac hv hu hz
    have hm : wt u v = inner ℝ v u / pn b := by
      dsimp only [wt]
      rw [unit_norm hab.symm (flip hu) (by simpa only [add_comm] using hsq)]
      field_simp [pn_ne b]
    rw [← hm] at hs
    constructor
    · rw [show R u v = wt u v • u - v from rfl, td, ts, inverse hab hbc hac hu hsq hz]
      exact eq_sub_of_add_eq (by rwa [add_comm])
    · rw [show R u v = wt u v • u - v from rfl, td, ts,
        dt u (wt u v • t u z) (t v z), st (wt u v) u (t u z), inverse hab hbc hac hu hsq hz]
      exact eq_sub_of_add_eq hs
  have iso_R {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) {l u v : J}
      (hl : l ∈ frameBlockRaw F a b) (hlq : l * l = F.p a + F.p b)
      (hu : u ∈ frameBlockRaw F b c) : t l (R u v) = R (t l u) (t l v) := by
    simp only [R, dt, st, wt, iso hab hbc hac hl hlq hu]
  -- A is the spoke coordinate, and D is the directed coordinate between two spokes.
  let o := first hn
  let r := second hn
  let q := third hn
  have hor : o < r := by change (0 : ℕ) < 1; decide
  have hrq : r < q := by change (1 : ℕ) < 2; decide
  have hoq : o < q := hor.trans hrq
  have ol (a : Fin n) (ha : a ≠ o) : o < a := by
    have hz : a.val ≠ 0 := fun h => ha (Fin.ext h)
    change 0 < a.val
    omega
  let e : Coeff hn F := baseUnit U
  let u (a : Fin n) (ha : a ≠ o) : J := U.link a ha
  let v (a : Fin n) (ha : a ≠ o) : J := t (e : J) (u a ha)
  let A (a : Fin n) (ha : a ≠ o) (z : Coeff hn F) : J :=
    if a = r then (z : J) else t (z : J) (v a ha)
  let D (a : Fin n) (ha : a ≠ o) (b : Fin n) (hb : b ≠ o) (z : Coeff hn F) : J :=
    t (u a ha) (A b hb z)
  let m := coeffMul S
  let bar := coeffConj U
  have u_mem (a : Fin n) (ha : a ≠ o) : u a ha ∈ frameBlockRaw F o a := (U.link a ha).property
  have u_sq (a : Fin n) (ha : a ≠ o) : u a ha * u a ha = F.p o + F.p a := U.square a ha
  have e_sq : (e : J) * (e : J) = F.p o + F.p r := u_sq r hor.ne.symm
  have en : inner ℝ (e : J) (e : J) = 2 * pn o := unit_norm hor.ne e.property e_sq
  have v_mem {a : Fin n} (ha : a ≠ o) (har : a ≠ r) : v a ha ∈ frameBlockRaw F r a :=
    middle hor.ne.symm ha.symm har.symm (flip e.property) (u_mem a ha)
  have v_sq {a : Fin n} (ha : a ≠ o) (har : a ≠ r) : v a ha * v a ha = F.p r + F.p a :=
    unit_middle hor.ne.symm ha.symm har.symm (flip e.property) (u_mem a ha)
      (by simpa only [add_comm] using e_sq) (u_sq a ha)
  have ev {a : Fin n} (ha : a ≠ o) (har : a ≠ r) : t (e : J) (v a ha) = u a ha :=
    inverse hor.ne.symm ha.symm har.symm (flip e.property) (by simpa only [add_comm] using e_sq) (u_mem a ha)
  have Ar (ha : r ≠ o) (z : Coeff hn F) : A r ha z = (z : J) := by simp only [A, if_pos rfl]
  have An {a : Fin n} (ha : a ≠ o) (har : a ≠ r) (z : Coeff hn F) :
      A a ha z = t (z : J) (v a ha) := by simp only [A, if_neg har]
  have A_mem (a : Fin n) (ha : a ≠ o) (z : Coeff hn F) : A a ha z ∈ frameBlockRaw F o a := by
    by_cases har : a = r
    · subst a; rw [Ar]; exact z.property
    · rw [An ha har]; exact middle hor.ne (Ne.symm har) ha.symm z.property (v_mem ha har)
  have bar_val (z : Coeff hn F) : (bar z : J) = R (e : J) (z : J) := by
    simp only [bar, coeffConj, coeffPair, Submodule.coe_sub, Submodule.coe_smul_of_tower,
      R, wt, en, mul_div_assoc, e, pn, o]
  have bar_bar (z : Coeff hn F) : bar (bar z) = z := by
    apply Subtype.ext
    rw [bar_val, bar_val]
    have hne : inner ℝ (e : J) (e : J) ≠ 0 := by
      rw [en]; exact mul_ne_zero (by norm_num) (pn_ne o)
    have h : wt (e : J) (R (e : J) (z : J)) = wt (e : J) (z : J) := by
      simp only [wt, R, inner_sub_left, real_inner_smul_left]
      field_simp [hne]
      ring
    change wt (e : J) (R (e : J) (z : J)) • (e : J) - (wt (e : J) (z : J) • (e : J) - (z : J)) = _
    rw [h, sub_sub_cancel]
  have A_reflect (a : Fin n) (ha : a ≠ o) (z : Coeff hn F) :
      A a ha (bar z) = R (u a ha) (A a ha z) := by
    by_cases har : a = r
    · subst a; simpa only [Ar, show u r ha = (e : J) from rfl] using bar_val z
    · rw [An ha har, An ha har, bar_val, tc _ (v a ha), tc (z : J) (v a ha),
        iso_R har hor.ne.symm ha (flip (v_mem ha har))
          (by simpa only [add_comm] using v_sq ha har) (flip e.property), tc (v a ha) (e : J), ev ha har]
  have upper_A (a : Fin n) (ha : a ≠ o) (h : o < a) (z : Coeff hn F) :
      (S.upper o a h z : J) = A a ha z := by
    simpa only [orderedSlot, o, dif_pos rfl, spokeSlot, A, u, v, t, e, r] using S.formula o a h z
  have upper_D {a b : Fin n} (ha : a ≠ o) (hb : b ≠ o) (h : a < b) (z : Coeff hn F) :
      (S.upper a b h z : J) = D a ha b hb z := by
    have ha' : a ≠ first hn := ha
    simpa only [orderedSlot, dif_neg ha', spokeSlot, D, A, u, v, t, e, r] using S.formula a b h z
  have ref (z w : Coeff hn F) : t (z : J) (D r hor.ne.symm q hoq.ne.symm w) = A q hoq.ne.symm (m z w) := by
    let v0 : frameBlockRaw F o q :=
      ⟨t (S.upper o r hor z : J) (S.upper r q hrq w : J),
        middle hor.ne hrq.ne hoq.ne (S.upper o r hor z).property (S.upper r q hrq w).property⟩
    have h : (S.upper o q hoq (m z w) : J) = t (S.upper o r hor z : J) (S.upper r q hrq w : J) :=
      congrArg (fun s : frameBlockRaw F o q => (s : J)) ((S.upper o q hoq).apply_symm_apply v0)
    rw [upper_A q hoq.ne.symm, upper_A r hor.ne.symm, Ar, upper_D hor.ne.symm hoq.ne.symm] at h
    exact h.symm
  have D_mem {a b : Fin n} (ha : a ≠ o) (hb : b ≠ o) (hab : a ≠ b) (z : Coeff hn F) :
      D a ha b hb z ∈ frameBlockRaw F a b :=
    middle ha hb.symm hab (flip (u_mem a ha)) (A_mem b hb z)
  have D_path {a b : Fin n} (ha : a ≠ o) (hb : b ≠ o) (har : a ≠ r) (hbr : b ≠ r)
      (hab : a ≠ b) (z : Coeff hn F) : D a ha b hb z = t (t (u a ha) (z : J)) (v b hb) := by
    change t (u a ha) (A b hb z) = _
    rw [An hb hbr, path ha hor.ne hbr.symm har hb.symm hab (flip (u_mem a ha)) z.property (v_mem hb hbr)]
  have reorient {a : Fin n} (ha : a ≠ o) (har : a ≠ r) (z : Coeff hn F) :
      t (u a ha) (z : J) = D r hor.ne.symm a ha (bar z) := by
    calc
      _ = t (z : J) (t (e : J) (v a ha)) := by rw [ev ha har, tc (z : J) (u a ha)]
      _ = t (e : J) (t (R (e : J) (z : J)) (v a ha)) :=
        (twist hor.ne har.symm ha.symm e.property e_sq z.property (v_mem ha har)).2
      _ = _ := by rw [← bar_val, ← An ha har]; rfl
  have D_rev {a b : Fin n} (ha : a ≠ o) (hb : b ≠ o) (hab : a ≠ b) (z : Coeff hn F) :
      D b hb a ha (bar z) = D a ha b hb z := by
    by_cases har : a = r
    · subst a
      change t (u b hb) (A r ha (bar z)) = _
      rw [Ar, reorient hb hab.symm, bar_bar]
    · by_cases hbr : b = r
      · subst b
        change D r hb a ha (bar z) = t (u a ha) (A r hb z)
        rw [Ar, reorient ha har]
      · rw [D_path hb ha hbr har hab.symm, reorient hb hbr, bar_bar]
        change t (t (e : J) (A b hb z)) (v a ha) = t (u a ha) (A b hb z)
        have h := path hb hor.ne (Ne.symm har) hbr ha.symm hab.symm
          (flip (A_mem b hb z)) e.property (v_mem ha har)
        rw [tc (A b hb z) (e : J), ev ha har, tc (A b hb z) (u a ha)] at h
        exact h
  -- Transport the reference product to every triangle with the reference spoke.
  have ref_any {b : Fin n} (hb : b ≠ o) (hbr : b ≠ r) (z w : Coeff hn F) :
      t (z : J) (D r hor.ne.symm b hb w) = A b hb (m z w) := by
    by_cases hbq : b = q
    · subst b; exact ref z w
    let c := t (u q hoq.ne.symm) (u b hb)
    have cm : c ∈ frameBlockRaw F q b :=
      middle hoq.ne.symm hb.symm (Ne.symm hbq) (flip (u_mem q hoq.ne.symm)) (u_mem b hb)
    have qc : t (u q hoq.ne.symm) c = u b hb :=
      inverse hoq.ne.symm hb.symm (Ne.symm hbq) (flip (u_mem q hoq.ne.symm))
        (by simpa only [add_comm] using u_sq q hoq.ne.symm) (u_mem b hb)
    have vc : t (v q hoq.ne.symm) c = v b hb :=
      (path hor.ne.symm hoq.ne (Ne.symm hbq) hrq.ne hb.symm hbr.symm
        (flip e.property) (u_mem q hoq.ne.symm) cm).trans (congrArg (t (e : J)) qc)
    have Ac (s : Coeff hn F) : t (A q hoq.ne.symm s) c = A b hb s := by
      rw [An hoq.ne.symm hrq.ne.symm, An hb hbr,
        path hor.ne hrq.ne (Ne.symm hbq) hoq.ne hbr.symm hb.symm s.property
          (v_mem hoq.ne.symm hrq.ne.symm) cm, vc]
    have Dc : t (D r hor.ne.symm q hoq.ne.symm w) c = D r hor.ne.symm b hb w := by
      change t (t (e : J) (A q hoq.ne.symm w)) c = t (e : J) (A b hb w)
      rw [path hor.ne.symm hoq.ne (Ne.symm hbq) hrq.ne hb.symm hbr.symm
        (flip e.property) (A_mem q hoq.ne.symm w) cm, Ac]
    calc
      _ = t (z : J) (t (D r hor.ne.symm q hoq.ne.symm w) c) := by rw [Dc]
      _ = t (t (z : J) (D r hor.ne.symm q hoq.ne.symm w)) c :=
        (path hor.ne hrq.ne (Ne.symm hbq) hoq.ne hbr.symm hb.symm z.property
          (D_mem hor.ne.symm hoq.ne.symm hrq.ne w) cm).symm
      _ = _ := by rw [ref, Ac]
  have D_reflect_r {a : Fin n} (ha : a ≠ o) (har : a ≠ r) (z : Coeff hn F) :
      R (v a ha) (D r hor.ne.symm a ha z) = D r hor.ne.symm a ha (bar z) := by
    change R (t (e : J) (u a ha)) (t (e : J) (A a ha z)) = t (e : J) (A a ha (bar z))
    rw [A_reflect, iso_R hor.ne.symm ha.symm har.symm (flip e.property)
      (by simpa only [add_comm] using e_sq) (u_mem a ha)]
  have prod_r {a : Fin n} (ha : a ≠ o) (har : a ≠ r) (z w : Coeff hn F) :
      t (A a ha z) (D a ha r hor.ne.symm w) = (m z w : J) := by
    let d := D r hor.ne.symm a ha (bar w)
    have hd : d = D a ha r hor.ne.symm w := D_rev ha hor.ne.symm har w
    have hd' : R (v a ha) d = D r hor.ne.symm a ha w := by
      change R (v a ha) (D r hor.ne.symm a ha (bar w)) = _
      rw [D_reflect_r ha har, bar_bar]
    have dm : d ∈ frameBlockRaw F r a := D_mem hor.ne.symm ha har.symm (bar w)
    calc
      _ = t d (t (v a ha) (z : J)) := by
        rw [← hd, tc (A a ha z) d, An ha har, tc (z : J) (v a ha)]
      _ = t (v a ha) (t (R (v a ha) d) (z : J)) :=
        (twist har hor.ne.symm ha (flip (v_mem ha har)) (by simpa only [add_comm] using v_sq ha har)
          (flip dm) (flip z.property)).2
      _ = _ := by
        rw [hd', tc (D r hor.ne.symm a ha w) (z : J), ref_any ha har,
          An ha har, tc (m z w : J) (v a ha),
          inverse har hor.ne.symm ha (flip (v_mem ha har))
            (by simpa only [add_comm] using v_sq ha har) (flip (m z w).property)]
  have prod {a b : Fin n} (ha : a ≠ o) (hb : b ≠ o) (hab : a ≠ b) (z w : Coeff hn F) :
      t (A a ha z) (D a ha b hb w) = A b hb (m z w) := by
    by_cases har : a = r
    · subst a; rw [Ar]; exact ref_any hb hab.symm z w
    · by_cases hbr : b = r
      · subst b; rw [Ar]; exact prod_r ha har z w
      · have hD : D a ha r hor.ne.symm w = t (u a ha) (w : J) := by
          change t (u a ha) (A r hor.ne.symm w) = _
          rw [Ar]
        rw [D_path ha hb har hbr hab,
          ← path ha.symm har (Ne.symm hbr) hor.ne hab hb.symm (A_mem a ha z)
            (middle ha hor.ne har (flip (u_mem a ha)) w.property) (v_mem hb hbr),
          ← hD, prod_r ha har, An hb hbr]
  -- Rotate the triangle by reflecting in the unit of an edge.
  have prod_mid {a b : Fin n} (ha : a ≠ o) (hb : b ≠ o) (hab : a ≠ b) (z w : Coeff hn F) :
      t (A a ha (bar z)) (A b hb w) = D a ha b hb (m z w) := by
    have h := (twist ha.symm hab hb.symm (u_mem a ha) (u_sq a ha)
      (A_mem a ha z) (D_mem ha hb hab w)).1
    have hD : t (u a ha) (D a ha b hb w) = A b hb w :=
      inverse ha hb.symm hab (flip (u_mem a ha)) (by simpa only [add_comm] using u_sq a ha) (A_mem b hb w)
    rw [prod ha hb hab z w, ← A_reflect, hD] at h
    exact h.symm
  have D_inj {a b : Fin n} (ha : a ≠ o) (hb : b ≠ o) (hab : a ≠ b) :
      Function.Injective (D a ha b hb) := by
    intro z w h
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact (S.upper a b hlt).injective (Subtype.ext (by simpa only [upper_D ha hb hlt] using h))
    · have h' : bar z = bar w := (S.upper b a hgt).injective
        (Subtype.ext (by simpa only [upper_D hb ha hgt, D_rev ha hb hab] using h))
      simpa only [bar_bar] using congrArg bar h'
  have anti {a b : Fin n} (ha : a ≠ o) (hb : b ≠ o) (hab : a ≠ b) (z w : Coeff hn F) :
      bar (m z w) = m (bar w) (bar z) := by
    apply D_inj hb ha hab.symm
    rw [D_rev ha hb hab, ← prod_mid ha hb hab z w,
      ← prod_mid hb ha hab.symm (bar w) (bar z), bar_bar]
    exact tc _ _
  have slot_A (a : Fin n) (ha : a ≠ o) (z : Coeff hn F) :
      slot S o a ha.symm z = A a ha z := by
    rw [slot, dif_pos (ol a ha)]
    exact upper_A a ha _ z
  have slot_A_rev (a : Fin n) (ha : a ≠ o) (z : Coeff hn F) :
      slot S a o ha z = A a ha (bar z) := by
    rw [slot, dif_neg (not_lt_of_gt (ol a ha))]
    exact upper_A a ha _ (bar z)
  have slot_D {a b : Fin n} (ha : a ≠ o) (hb : b ≠ o) (hab : a ≠ b) (z : Coeff hn F) :
      slot S a b hab z = D a ha b hb z := by
    unfold slot
    split
    · rename_i h
      exact upper_D ha hb h z
    · rw [upper_D hb ha, D_rev ha hb hab]
  change t (slot S i j hij x) (slot S j k hjk y) = slot S i k hik (m x y)
  rcases hbase with h | h | h
  · subst i
    rw [slot_A j hij.symm, slot_D hij.symm hik.symm hjk, slot_A k hik.symm]
    exact prod hij.symm hik.symm hjk x y
  · subst j
    rw [slot_A_rev i hij, slot_A k hjk.symm, slot_D hij hjk.symm hik]
    exact prod_mid hij hjk.symm hik x y
  · subst k
    rw [slot_D hik hjk hij, slot_A_rev j hjk, slot_A_rev i hik, anti hik hjk hij x y,
      ← D_rev hik hjk hij x, tc (D j hjk i hik (bar x)) (A j hjk (bar y))]
    exact prod hjk hik hij.symm (bar y) (bar x)

theorem other_triangles {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} {U : Spokes hn F}
    (S : Slots U) (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi : i ≠ first hn) (hj : j ≠ first hn) (hk : k ≠ first hn) (x y : Coeff hn F) :
    (2 : ℝ) • (slot S i j hij x * slot S j k hjk y) =
      slot S i k hik (coeffMul S x y) := by
  have lin (a b d : J) :
      b * ((a * a) * d) + (2 : ℝ) • (a * ((a * b) * d)) =
        (a * a) * (b * d) + (2 : ℝ) • ((a * b) * (a * d)) := by
    have hp := EuclideanJordanAlgebra.jordan (a + b) d
    have hm := EuclideanJordanAlgebra.jordan (a - b) d
    have hb := EuclideanJordanAlgebra.jordan b d
    simp only [add_mul, mul_add, mul_sub, EuclideanJordanAlgebra.mul_comm]
      at hp hm hb ⊢
    linear_combination (norm := module) (1 / 2 : ℝ) • (hp - hm) - hb
  have polar (a b c d : J) :
      c * ((a * b) * d) + a * ((b * c) * d) + b * ((a * c) * d) =
        (a * b) * (c * d) + (b * c) * (a * d) + (a * c) * (b * d) := by
    have hs := lin (a + b) c d
    have ha := lin a c d
    have hb := lin b c d
    simp only [add_mul, mul_add, smul_add, EuclideanJordanAlgebra.mul_comm] at hs ha hb ⊢
    linear_combination (norm := module) (1 / 2 : ℝ) • (hs - ha - hb)
  let twice (u v : J) := (2 : ℝ) • (u * v)
  have symmProd (u v : J) : twice u v = twice v u := by
    dsimp [twice]
    rw [EuclideanJordanAlgebra.mul_comm u v]
  have flip {a b : Fin n} {u : J} (hu : u ∈ frameBlockRaw F a b) :
      u ∈ frameBlockRaw F b a := by
    rwa [frameBlockRaw_comm F b a]
  have half {a b : Fin n} {u : J} (hab : a ≠ b) (hu : u ∈ frameBlockRaw F a b) :=
    (mem_frameBlockRaw_off hab).mp hu
  have off {a b c : Fin n} {u : J} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
      (hu : u ∈ frameBlockRaw F a b) : F.p c * u = 0 :=
    frame_mul_eq_zero_of_eigen_half F hab hca hcb (half hab hu).1 (half hab hu).2
  have halfRight {a b : Fin n} {u : J} (hab : a ≠ b) (hu : u ∈ frameBlockRaw F a b) :
      u * F.p b = (2 : ℝ)⁻¹ • u := by
    rw [EuclideanJordanAlgebra.mul_comm u (F.p b), (half hab hu).2]
  have offRight {a b c : Fin n} {u : J} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
      (hu : u ∈ frameBlockRaw F a b) : u * F.p c = 0 := by
    rw [EuclideanJordanAlgebra.mul_comm u (F.p c), off hab hca hcb hu]
  have mid {a b c : Fin n} {u v : J} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
      (hu : u ∈ frameBlockRaw F a b) (hv : v ∈ frameBlockRaw F b c) :
      twice u v ∈ frameBlockRaw F a c :=
    (frameBlockRaw F a c).smul_mem _ (frameBlockRaw_mul_middle F hab hbc hac hu hv)
  -- Along a chain of four distinct atoms, the mixed terms vanish on polarization.
  have chain {a b c d : Fin n} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
      (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) {u v w : J}
      (hu : u ∈ frameBlockRaw F a b) (hv : v ∈ frameBlockRaw F b c)
      (hw : w ∈ frameBlockRaw F c d) :
      twice (twice u v) w = twice u (twice v w) := by
    have h := polar u v w (F.p d)
    simp only [offRight hac had.symm hcd.symm (frameBlockRaw_mul_middle F hab hbc hac hu hv),
      halfRight hbd (frameBlockRaw_mul_middle F hbc hcd hbd hv hw),
      frameBlockRaw_mul_disjoint F hac had hbc hbd hu hw,
      halfRight hcd hw, offRight hab had.symm hbd.symm hu, mul_zero, zero_mul,
      zero_add, add_zero, mul_smul_comm] at h
    dsimp [twice]
    simp only [smul_mul_assoc, mul_smul_comm]
    linear_combination (norm := module) (-8 : ℝ) • h
  have cross {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      {u v w : J} (hu : u ∈ frameBlockRaw F a b) (hv : v ∈ frameBlockRaw F a b)
      (hw : w ∈ frameBlockRaw F a c) :
      u * (v * w) + v * (u * w) = (u * v) * w := by
    have hzero : (u * v) * F.p c = 0 := by
      rw [EuclideanJordanAlgebra.mul_comm (u * v) (F.p c)]
      exact eigen_zero_mul_zero (F.orthIdem.idem c) (off hab hac.symm hbc.symm hu)
        (off hab hac.symm hbc.symm hv)
    have h := polar u v w (F.p c)
    simp only [hzero, halfRight hbc (frameBlockRaw_mul_middle F hab.symm hac hbc (flip hv) hw),
      halfRight hbc (frameBlockRaw_mul_middle F hab.symm hac hbc (flip hu) hw),
      halfRight hac hw, offRight hab hac.symm hbc.symm hu, offRight hab hac.symm hbc.symm hv,
      mul_zero, zero_add, add_zero, mul_smul_comm] at h
    linear_combination (norm := module) (2 : ℝ) • h
  have undo {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      {u w : J} (hu : u ∈ frameBlockRaw F a b) (hw : w ∈ frameBlockRaw F a c)
      (hu2 : u * u = F.p a + F.p b) : twice u (twice u w) = w := by
    have h := cross hab hac hbc hu hu hw
    rw [hu2, add_mul, (half hac hw).1, off hac hab.symm hbc hw, add_zero] at h
    dsimp [twice]
    rw [mul_smul_comm]
    linear_combination (norm := module) (2 : ℝ) • h
  have diag {a : Fin n} {u v : J} (hu : F.p a * u = (2 : ℝ)⁻¹ • u)
      (hv : F.p a * v = (2 : ℝ)⁻¹ • v) :
      F.p a * (u * v) = (inner ℝ u v / (2 * inner ℝ (F.p a) (F.p a))) • F.p a := by
    have he := eigen_half_mul_half (F.orthIdem.idem a) hu hv
    have hmem : F.p a * (u * v) ∈ frameBlockRaw F a a := by
      simp [frameBlockRaw, blockCoef, he]
    rw [frameBlockRaw_self_eq_span] at hmem
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
    have hm : inner ℝ (F.p a * (u * v)) (F.p a) = (2 : ℝ)⁻¹ * inner ℝ u v := by
      rw [EuclideanJordanAlgebra.inner_assoc, F.orthIdem.idem a,
        EuclideanJordanAlgebra.mul_comm u v, EuclideanJordanAlgebra.inner_assoc,
        EuclideanJordanAlgebra.mul_comm v (F.p a), hv, real_inner_smul_right]
    rw [← hr, real_inner_smul_left] at hm
    have hp : 0 < inner ℝ (F.p a) (F.p a) := real_inner_self_pos.mpr (F.primitive a).ne_zero
    rw [← hr]
    congr 1
    apply (eq_div_iff (by positivity)).mpr
    linarith only [hm]
  have anti {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      {u v w : J} (hu : u ∈ frameBlockRaw F a b) (hv : v ∈ frameBlockRaw F a b)
      (hw : w ∈ frameBlockRaw F a c) :
      twice u (twice v w) + twice v (twice u w) =
        (2 * (inner ℝ u v / (2 * inner ℝ (F.p a) (F.p a)))) • w := by
    have he : (F.p a + F.p b) * (u * v) = u * v := by
      apply eigen_one_mul_one
      · simp only [add_mul, mul_add, F.orthIdem.idem a, F.orthIdem.idem b,
          F.orthIdem.orth a b hab, F.orthIdem.orth b a hab.symm, zero_add, add_zero]
      · rw [add_mul, (half hab hu).1, (half hab hu).2]
        module
      · rw [add_mul, (half hab hv).1, (half hab hv).2]
        module
    have hm := cross hab hac hbc hu hv hw
    rw [← he, add_mul, diag (half hab hu).1 (half hab hv).1,
      diag (half hab hu).2 (half hab hv).2, add_mul, smul_mul_assoc, smul_mul_assoc,
      (half hac hw).1, off hac hab.symm hbc hw, smul_zero, add_zero] at hm
    dsimp [twice]
    simp only [mul_smul_comm]
    linear_combination (norm := module) (4 : ℝ) • hm
  let a := first hn
  let b := second hn
  let c := third hn
  have ab : a < b := by change 0 < 1; decide
  have bc : b < c := by change 1 < 2; decide
  have hb : b ≠ a := ab.ne.symm
  have hc : c ≠ a := (ab.trans bc).ne.symm
  have hcb : c ≠ b := bc.ne.symm
  have ltFirst {p : Fin n} (hp : p ≠ a) : a < p := by
    have hval : p.val ≠ 0 := fun h => hp (Fin.ext h)
    change 0 < p.val
    omega
  let u (p : Fin n) (hp : p ≠ a) := (U.link p hp : J)
  let e := (baseUnit U : J)
  let v (p : Fin n) (hp : p ≠ a) := twice e (u p hp)
  let W (p : Fin n) (hp : p ≠ a) (t : Coeff hn F) := spokeSlot U p hp t
  have eu : u b hb = e := rfl
  have emem : e ∈ frameBlockRaw F a b := (baseUnit U).property
  have esq : e * e = F.p a + F.p b := U.square b hb
  have umem {p : Fin n} (hp : p ≠ a) : u p hp ∈ frameBlockRaw F a p := (U.link p hp).property
  have vmem {p : Fin n} (hp : p ≠ a) (hpb : p ≠ b) : v p hp ∈ frameBlockRaw F b p :=
    mid hb hp.symm hpb.symm (flip emem) (umem hp)
  have e_v {p : Fin n} (hp : p ≠ a) (hpb : p ≠ b) : twice e (v p hp) = u p hp :=
    undo hb.symm hp.symm hpb.symm emem (umem hp) esq
  have v_u {p : Fin n} (hp : p ≠ a) (hpb : p ≠ b) : twice (v p hp) (u p hp) = e := by
    rw [symmProd (v p hp)]
    change twice (u p hp) (twice e (u p hp)) = e
    rw [symmProd e (u p hp)]
    exact undo hp.symm hb.symm hpb (umem hp) emem (U.square p hp)
  have W_eq {p : Fin n} (hp : p ≠ a) (t : Coeff hn F) :
      (S.upper a p (ltFirst hp) t : J) = W p hp t := by
    simp only [S.formula, orderedSlot, dif_pos (show a = first hn from rfl), W]
  have upper_eq {p q : Fin n} (hpq : p < q) (hp : p ≠ a) (hq : q ≠ a) (t : Coeff hn F) :
      (S.upper p q hpq t : J) = twice (u p hp) (W q hq t) := by
    simp only [S.formula, orderedSlot, dif_neg (show p ≠ first hn from hp), twice, u, W]
  have Wmem {p : Fin n} (hp : p ≠ a) (t : Coeff hn F) : W p hp t ∈ frameBlockRaw F a p := by
    rw [← W_eq hp]
    exact (S.upper a p (ltFirst hp) t).property
  have W_inj {p : Fin n} (hp : p ≠ a) : Function.Injective (W p hp) := by
    intro s t h
    apply (S.upper a p (ltFirst hp)).injective
    apply Subtype.ext
    simpa only [W_eq hp] using h
  have W_base (t : Coeff hn F) : W b hb t = (t : J) := by
    simp [W, spokeSlot, b]
  have W_step {p : Fin n} (hp : p ≠ a) (hpb : p ≠ b) (t : Coeff hn F) :
      W p hp t = twice (t : J) (v p hp) := by
    simp only [W, spokeSlot, if_neg (show p ≠ second hn from hpb), twice, v, e, u]
  have edgeMem {p q : Fin n} (hp : p ≠ a) (hq : q ≠ a) (hpq : p ≠ q) (t : Coeff hn F) :
      twice (u p hp) (W q hq t) ∈ frameBlockRaw F p q :=
    mid hp hq.symm hpq (flip (umem hp)) (Wmem hq t)
  -- Reflecting in the base unit gives the coordinates for the reversed edge.
  have reflect {p : Fin n} (hp : p ≠ a) (hpb : p ≠ b) (t : Coeff hn F) :
      twice e (W p hp (coeffConj U t)) = twice (t : J) (u p hp) := by
    have ha := anti hb.symm hp.symm hpb.symm t.property emem (umem hp)
    change twice (t : J) (v p hp) + twice e (twice (t : J) (u p hp)) =
      (2 * coeffPair t (baseUnit U)) • u p hp at ha
    have hlin (r : ℝ) (w z : J) : twice (r • e - w) z = r • twice e z - twice w z := by
      simp only [twice, sub_mul, smul_mul_assoc, smul_sub, smul_comm (2 : ℝ) r]
    have h : W p hp (coeffConj U t) = twice e (twice (t : J) (u p hp)) := by
      rw [W_step hp hpb]
      change twice ((2 * coeffPair t (baseUnit U)) • e - (t : J)) (v p hp) = _
      rw [hlin, e_v hp hpb, ← ha, add_sub_cancel_left]
    rw [h]
    exact undo hb hpb.symm hp.symm (flip emem)
      (mid hb hp.symm hpb.symm (flip t.property) (umem hp)) (esq.trans (add_comm _ _))
  have slot_eq {p q : Fin n} (hp : p ≠ a) (hq : q ≠ a) (hpq : p ≠ q) (t : Coeff hn F) :
      slot S p q hpq t = twice (u p hp) (W q hq t) := by
    by_cases hlt : p < q
    · simpa only [slot, dif_pos hlt] using upper_eq hlt hp hq t
    · have hgt : q < p := lt_of_le_of_ne (le_of_not_gt hlt) hpq.symm
      have hpb : p ≠ b := by
        intro h
        have hval : q.val ≠ 0 := fun h' => hq (Fin.ext h')
        rw [h] at hgt
        change q.val < 1 at hgt
        omega
      have hswap : twice (u p hp) (W q hq t) = twice (u q hq) (W p hp (coeffConj U t)) := by
        by_cases hqb : q = b
        · subst q
          rw [W_base, eu, reflect hp hpb, symmProd (u p hp)]
        · calc
            twice (u p hp) (W q hq t) = twice (twice (u p hp) (t : J)) (v q hq) := by
              rw [W_step hq hqb, chain hp hpb hpq hb.symm hq.symm (Ne.symm hqb)
                (flip (umem hp)) t.property (vmem hq hqb)]
            _ = twice (v q hq) (twice e (W p hp (coeffConj U t))) := by
              rw [symmProd (u p hp) (t : J), ← reflect hp hpb, symmProd (twice e _)]
            _ = twice (u q hq) (W p hp (coeffConj U t)) := by
              rw [← chain hqb hq hpq.symm hb hpb.symm hp.symm
                (flip (vmem hq hqb)) (flip emem) (Wmem hp _), symmProd (v q hq) e, e_v hq hqb]
      simpa only [slot, dif_neg hlt] using (upper_eq hgt hq hp (coeffConj U t)).trans hswap.symm
  have refTri : twice (x : J) (twice e (W c hc y)) = W c hc (coeffMul S x y) := by
    rw [← W_eq hc (coeffMul S x y)]
    unfold coeffMul
    rw [LinearEquiv.apply_symm_apply]
    change twice (x : J) (twice e (W c hc y)) =
      twice (S.upper a b ab x : J) (S.upper b c bc y : J)
    rw [W_eq hb, W_base, upper_eq bc hb hc, eu]
  -- Move the terminal vertex of the reference triangle from c to q.
  have refEnd {q : Fin n} (hq : q ≠ a) (hqb : q ≠ b) :
      twice (x : J) (twice e (W q hq y)) = W q hq (coeffMul S x y) := by
    by_cases hqc : q = c
    · subst q
      exact refTri
    let w := twice (u c hc) (u q hq)
    have hw : w ∈ frameBlockRaw F c q := mid hc hq.symm (Ne.symm hqc) (flip (umem hc)) (umem hq)
    have hvw : twice (v c hc) w = v q hq := by
      change twice (v c hc) (twice (u c hc) (u q hq)) = twice e (u q hq)
      rw [← chain hcb.symm hb hqb.symm hc (Ne.symm hqc) hq.symm
        (vmem hc hcb) (flip (umem hc)) (umem hq), v_u hc hcb]
    have hW (t : Coeff hn F) : twice (W c hc t) w = W q hq t := by
      rw [W_step hc hcb, W_step hq hqb, chain hb.symm hc.symm hq.symm hcb.symm hqb.symm (Ne.symm hqc)
        t.property (vmem hc hcb) hw, hvw]
    have hT : twice (twice e (W c hc y)) w = twice e (W q hq y) := by
      rw [chain hb hcb.symm hqb.symm hc.symm hq.symm (Ne.symm hqc) (flip emem) (Wmem hc y) hw, hW]
    have hmem : twice e (W c hc y) ∈ frameBlockRaw F b c :=
      mid hb hc.symm hcb.symm (flip emem) (Wmem hc y)
    rw [← hT, ← chain hb.symm hc.symm hq.symm hcb.symm hqb.symm (Ne.symm hqc) x.property hmem hw,
      refTri, hW]
  have baseNotB {p q : Fin n} (hp : p ≠ a) (hq : q ≠ a) (hpq : p ≠ q) (hqb : q ≠ b) :
      twice (W p hp x) (twice (u p hp) (W q hq y)) = W q hq (coeffMul S x y) := by
    by_cases hpb : p = b
    · subst p
      rw [W_base, eu]
      exact refEnd hq hqb
    · rw [W_step hp hpb, chain hb.symm hp.symm hq.symm (Ne.symm hpb) hqb.symm hpq
          x.property (vmem hp hpb) (edgeMem hp hq hpq y),
        ← chain (Ne.symm hpb) hb hqb.symm hp hpq hq.symm (vmem hp hpb) (flip (umem hp)) (Wmem hq y),
        v_u hp hpb]
      exact refEnd hq hqb
  have baseLaw : twice (W j hj x) (twice (u j hj) (W k hk y)) = W k hk (coeffMul S x y) := by
    by_cases hkb : k = b
    · subst k
      -- Transport through i to test equality in the base coefficient block.
      let t : Coeff hn F :=
        ⟨_, mid hj.symm hjk hb.symm (Wmem hj x) (edgeMem hj hb hjk y)⟩
      have ht : W i hi t = W i hi (coeffMul S x y) := by
        rw [W_step hi hik t]
        change twice (twice (W j hj x) (twice (u j hj) (W b hb y))) (v i hi) = _
        rw [chain hj.symm hb.symm hi.symm hjk hij.symm hik.symm (Wmem hj x) (edgeMem hj hb hjk y)
            (vmem hi hik), W_base y,
          chain hj hjk hij.symm hb.symm hi.symm hik.symm (flip (umem hj)) y.property (vmem hi hik),
          ← W_step hi hik y]
        exact baseNotB hj hi hij.symm hik
      rw [W_base]
      exact congrArg (fun t : Coeff hn F => (t : J)) (W_inj hi ht)
    · exact baseNotB hj hk hjk hkb
  change twice (slot S i j hij x) (slot S j k hjk y) = _
  rw [slot_eq hi hj hij, slot_eq hj hk hjk, slot_eq hi hk hik,
    chain hi hij hik hj.symm hk.symm hjk (flip (umem hi)) (Wmem hj x) (edgeMem hj hk hjk y), baseLaw]

theorem coeff_associative {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} {U : Spokes hn F}
    (S : Slots U) (h4 : 4 ≤ n) (x y z : Coeff hn F) :
    coeffMul S (coeffMul S x y) z = coeffMul S x (coeffMul S y z) := by
  have hc := EuclideanJordanAlgebra.mul_comm (J := J)
  let D (a b c v : J) := (a * b) * (c * v) - c * ((a * b) * v)
  have diag (a v : J) : D a a a v = 0 :=
    sub_eq_zero.mpr (EuclideanJordanAlgebra.jordan a v).symm
  -- Extract the mixed coefficient of the cubic Jordan identity in each coordinate.
  have polar (a b c v : J) : D a b c v + D b c a v + D c a b v = 0 := by
    let basis := Module.finBasis ℝ J
    apply basis.forall_coord_eq_zero_iff.mp
    intro r
    let f := basis.coord r
    change f (D a b c v + D b c a v + D c a b v) = 0
    have h (u : J) : f (D u u u v) = 0 := by rw [diag, map_zero]
    linear_combination (norm := (simp only [D, add_mul, mul_add, hc, map_add, map_sub]; ring))
      (1 / 2 : ℝ) * (h (a + b + c) - h (a + b) - h (b + c) - h (c + a) + h a + h b + h c)
  have half {i j : Fin n} (hij : i ≠ j) {a : J} (ha : a ∈ frameBlockRaw F i j) :
      F.p i * a = (2 : ℝ)⁻¹ • a ∧ F.p j * a = (2 : ℝ)⁻¹ • a :=
    (mem_frameBlockRaw_off hij).mp ha
  have vanish {i j k : Fin n} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
      {a : J} (ha : a ∈ frameBlockRaw F i j) : F.p k * a = 0 :=
    frame_mul_eq_zero_of_eigen_half F hij hki hkj (half hij ha).1 (half hij ha).2
  have disjoint {i j k l : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
      (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
      {a b : J} (ha : a ∈ frameBlockRaw F i j) (hb : b ∈ frameBlockRaw F k l) :
      a * b = 0 := by
    apply eigen_one_mul_zero
      (add_idem_of_orthogonal (F.orthIdem.idem i) (F.orthIdem.idem j) (F.orthIdem.orth i j hij))
    · rw [add_mul, (half hij ha).1, (half hij ha).2]
      module
    · rw [add_mul, vanish hkl hik hil hb, vanish hkl hjk hjl hb, add_zero]
  -- The twice-scaled Peirce product reassociates along a chain of distinct vertices.
  let T (a b : J) : J := (2 : ℝ) • (a * b)
  have chain {i j k l : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
      (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
      {a b c : J} (ha : a ∈ frameBlockRaw F i j) (hb : b ∈ frameBlockRaw F j k)
      (hc' : c ∈ frameBlockRaw F k l) : T (T a b) c = T a (T b c) := by
    have hab := frameBlockRaw_mul_middle F hij hjk hik ha hb
    have hbc := frameBlockRaw_mul_middle F hjk hkl hjl hb hc'
    have h := polar a b c (F.p i)
    simp only [D, hc c (F.p i), hc (a * b) (F.p i), hc a (F.p i), hc (b * c) (F.p i),
      vanish hkl hik hil hc', (half hik hab).1, (half hij ha).1, vanish hjl hij hil hbc,
      hc c a, disjoint hij hik hil hjk hjl hkl ha hc',
      zero_mul, mul_zero, mul_smul_comm, sub_zero, add_zero] at h
    simp only [T, smul_mul_assoc, mul_smul_comm, hc (a * b) c, hc a (b * c)]
    linear_combination (norm := module) (-8 : ℝ) • h
  have commT (a b : J) : T a b = T b a := congrArg ((2 : ℝ) • ·) (hc a b)
  have flip {i j : Fin n} {a : J} (ha : a ∈ frameBlockRaw F i j) : a ∈ frameBlockRaw F j i := by
    rwa [frameBlockRaw_comm F j i]
  have middle {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
      {a b : J} (ha : a ∈ frameBlockRaw F i j) (hb : b ∈ frameBlockRaw F j k) :
      T a b ∈ frameBlockRaw F i k :=
    (frameBlockRaw F i k).smul_mem 2 (frameBlockRaw_mul_middle F hij hjk hik ha hb)
  -- A normalized link gives inverse transports between adjacent blocks.
  have inverse {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      {u a : J} (hu : u ∈ frameBlockRaw F i j) (hsq : u * u = F.p i + F.p j)
      (ha : a ∈ frameBlockRaw F i k) : T u (T u a) = a := by
    have hua := frameBlockRaw_mul_middle F hij.symm hik hjk (flip hu) ha
    have hp : (F.p i + F.p j) * F.p i = F.p i := by
      rw [add_mul, F.orthIdem.idem i, F.orthIdem.orth j i hij.symm, add_zero]
    have hp' : (F.p i + F.p j) * a = (2 : ℝ)⁻¹ • a := by
      rw [add_mul, (half hik ha).1, vanish hik hij.symm hjk ha, add_zero]
    have h := polar u u a (F.p i)
    simp only [D, hsq, hc a (F.p i), hc u (F.p i), hc a u, hp, hp',
      (half hik ha).1, (half hij hu).1, hc (u * a) (F.p i), vanish hjk hij hik hua,
      mul_zero, sub_zero, mul_smul_comm, smul_smul, hc (u * a) u] at h
    simp only [T, mul_smul_comm, smul_smul]
    linear_combination (norm := module) (4 : ℝ) • h
  -- Work on the first four vertices, so all the slot formulas used are upper slots.
  let i := first hn
  let j := second hn
  let k := third hn
  let l : Fin n := ⟨3, by omega⟩
  have hij : i < j := by change 0 < 1; decide
  have hik : i < k := by change 0 < 2; decide
  have hil : i < l := by change 0 < 3; decide
  have hjk : j < k := by change 1 < 2; decide
  have hjl : j < l := by change 1 < 3; decide
  have hkl : k < l := by change 2 < 3; decide
  let A := (baseUnit U : J)
  let B := (U.link k hik.ne.symm : J)
  let C := (U.link l hil.ne.symm : J)
  have hA : A ∈ frameBlockRaw F i j := (baseUnit U).property
  have hB : B ∈ frameBlockRaw F i k := (U.link k hik.ne.symm).property
  have hC : C ∈ frameBlockRaw F i l := (U.link l hil.ne.symm).property
  have hBs : B * B = F.p i + F.p k := U.square k hik.ne.symm
  let s := T A B
  let t := T A C
  let w := T B C
  let X (a : Coeff hn F) := T (a : J) s
  let Y (a : Coeff hn F) := T (a : J) t
  have chain₀ {a b c : J} (ha : a ∈ frameBlockRaw F i j) (hb : b ∈ frameBlockRaw F j k)
      (hc' : c ∈ frameBlockRaw F k l) : T (T a b) c = T a (T b c) :=
    chain hij.ne hik.ne hil.ne hjk.ne hjl.ne hkl.ne ha hb hc'
  have chain₁ {a b c : J} (ha : a ∈ frameBlockRaw F j i) (hb : b ∈ frameBlockRaw F i k)
      (hc' : c ∈ frameBlockRaw F k l) : T (T a b) c = T a (T b c) :=
    chain hij.ne.symm hjk.ne hjl.ne hik.ne hil.ne hkl.ne ha hb hc'
  have f01 (a : Coeff hn F) : (S.upper i j hij a : J) = (a : J) := by
    rw [S.formula, orderedSlot, dif_pos (rfl : i = first hn), spokeSlot, if_pos (rfl : j = second hn)]
  have f02 (a : Coeff hn F) : (S.upper i k hik a : J) = X a := by
    rw [S.formula, orderedSlot, dif_pos (rfl : i = first hn), spokeSlot, if_neg hjk.ne.symm]
  have f03 (a : Coeff hn F) : (S.upper i l hil a : J) = Y a := by
    rw [S.formula, orderedSlot, dif_pos (rfl : i = first hn), spokeSlot, if_neg hjl.ne.symm]
  have f12 (a : Coeff hn F) : (S.upper j k hjk a : J) = T A (X a) := by
    rw [S.formula, orderedSlot, dif_neg hij.ne.symm, spokeSlot, if_neg hjk.ne.symm]
    rfl
  have hs : s ∈ frameBlockRaw F j k := middle hij.ne.symm hik.ne hjk.ne (flip hA) hB
  have hw : w ∈ frameBlockRaw F k l := middle hik.ne.symm hil.ne hkl.ne (flip hB) hC
  have hX (a : Coeff hn F) : X a ∈ frameBlockRaw F i k := f02 a ▸ (S.upper i k hik a).property
  have hY (a : Coeff hn F) : Y a ∈ frameBlockRaw F i l := f03 a ▸ (S.upper i l hil a).property
  have hAX (a : Coeff hn F) : T A (X a) ∈ frameBlockRaw F j k :=
    f12 a ▸ (S.upper j k hjk a).property
  have hBY (a : Coeff hn F) : T B (Y a) ∈ frameBlockRaw F k l :=
    middle hik.ne.symm hil.ne hkl.ne (flip hB) (hY a)
  have prodX (a b : Coeff hn F) : X (coeffMul S a b) = T (a : J) (T A (X b)) := by
    rw [← f02]
    dsimp only [coeffMul]
    rw [LinearEquiv.apply_symm_apply]
    change T (S.upper i j hij a : J) (S.upper j k hjk b : J) = T (a : J) (T A (X b))
    rw [f01, f12]
  -- Move the reference product to the fourth vertex along the edge k–l.
  have move (a : Coeff hn F) : T (X a) w = Y a := by
    have hsw : T s w = t := calc
      T s w = T A (T B w) := chain₁ (flip hA) hB hw
      _ = t := congrArg (T A) (inverse hik.ne hil.ne hkl.ne hB hBs hC)
    change T (T (a : J) s) w = T (a : J) t
    rw [chain₀ a.property hs hw, hsw]
  have prodY (a b : Coeff hn F) : Y (coeffMul S a b) = T (a : J) (T A (Y b)) := by
    rw [← move (coeffMul S a b), prodX, chain₀ a.property (hAX b) hw,
      chain₁ (flip hA) (hX b) hw, move b]
  have prodY' (a b : Coeff hn F) : Y (coeffMul S a b) = T (X a) (T B (Y b)) := by
    have hsB : T s B = A := calc
      T s B = T B (T B A) := (commT s B).trans (congrArg (T B) (commT A B))
      _ = A := inverse hik.ne hij.ne hjk.ne.symm hB hBs hA
    rw [prodY]
    change T (a : J) (T A (Y b)) = T (T (a : J) s) (T B (Y b))
    rw [chain₀ a.property hs (hBY b),
      ← chain hjk.ne hij.ne.symm hjl.ne hik.ne.symm hkl.ne hil.ne hs (flip hB) (hY b), hsB]
  apply (S.upper i l hil).injective
  apply Subtype.ext
  simp only [f03]
  calc
    Y (coeffMul S (coeffMul S x y) z) = T (X (coeffMul S x y)) (T B (Y z)) := prodY' _ _
    _ = T (x : J) (T A (T (X y) (T B (Y z)))) := by
      rw [prodX, chain₀ x.property (hAX y) (hBY z), chain₁ (flip hA) (hX y) (hBY z)]
    _ = Y (coeffMul S x (coeffMul S y z)) := by rw [← prodY' y z, ← prodY]

theorem real_embedding {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} {U : Spokes hn F}
    (S : Slots U) (H : NormComposition (coefficients S) coeffPair) :
    Nonempty (AlgebraEmbedding realAlg (coefficients S)) := by
  let b := Module.finBasis ℝ J
  let e : Coeff hn F := baseUnit U
  have hone : coeffPair e e = 1 := by
    simpa [e, coefficients] using H.oneNorm
  have hden : inner ℝ (e : J) (e : J) ≠ 0 := by
    intro h
    have h0 : coeffPair e e = 0 := by
      rw [coeffPair, h, zero_div]
    rw [hone] at h0
    exact one_ne_zero h0
  have hee : coeffMul S e e = e := by
    have h := (H.unit e).1
    simpa [coefficients, e] using h
  have hpair : ∀ r : ℝ, coeffPair (r • e) e = r := by
    intro r
    calc
      coeffPair (r • e) e = r * coeffPair e e := by
        simp [coeffPair, inner_smul_left, mul_div_assoc]
      _ = r := by rw [hone, mul_one]
  obtain ⟨m, hm⟩ := H.bilinear
  have hmul : ∀ x y, coeffMul S x y = m x y := by
    intro x y
    simpa [coefficients] using (hm x y).symm
  have hme : m e e = e := by
    rw [← hmul e e, hee]
  have hm_smul : ∀ r s : ℝ, m (r • e) (s • e) = (r * s) • m e e := by
    intro r s
    simp only [map_smul, LinearMap.smul_apply, smul_smul]
    rw [mul_comm s r]
  refine ⟨⟨LinearMap.toSpanSingleton ℝ (Coeff hn F) e, ?_, ?_, ?_, ?_⟩⟩
  · intro r s hrs
    change r • e = s • e at hrs
    have hinner := congrArg (fun z : Coeff hn F => inner ℝ (z : J) (e : J)) hrs
    change inner ℝ (r • (e : J)) (e : J) = inner ℝ (s • (e : J)) (e : J) at hinner
    rw [inner_smul_left, inner_smul_left] at hinner
    exact mul_right_cancel₀ hden hinner
  · intro r s
    change (LinearMap.toSpanSingleton ℝ (Coeff hn F) e) (r * s) =
      coeffMul S ((LinearMap.toSpanSingleton ℝ (Coeff hn F) e) r)
        ((LinearMap.toSpanSingleton ℝ (Coeff hn F) e) s)
    simp only [LinearMap.toSpanSingleton_apply]
    calc
      (r * s) • e = (r * s) • m e e := by rw [hme]
      _ = m (r • e) (s • e) := (hm_smul r s).symm
      _ = coeffMul S (r • e) (s • e) := (hmul (r • e) (s • e)).symm
  · intro r
    change (LinearMap.toSpanSingleton ℝ (Coeff hn F) e) (id r) =
      coeffConj U ((LinearMap.toSpanSingleton ℝ (Coeff hn F) e) r)
    simp only [id, LinearMap.toSpanSingleton_apply]
    rw [coeffConj, hpair]
    rw [← sub_smul]
    congr 1
    ring
  · change (LinearMap.toSpanSingleton ℝ (Coeff hn F) e) (1 : ℝ) = baseUnit U
    simp [e]

theorem composition_adjoint {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} {U : Spokes hn F}
    (S : Slots U) (H : NormComposition (coefficients S) coeffPair) (x y z : Coeff hn F) :
    coeffPair (coeffMul S x y) z = coeffPair y (coeffMul S (coeffConj U x) z) ∧
    coeffPair (coeffMul S y x) z = coeffPair y (coeffMul S z (coeffConj U x)) := by
  let d := 2 * inner ℝ (F.p (first hn)) (F.p (first hn))
  let q (a b : Coeff hn F) : ℝ := coeffPair a b
  let e := baseUnit U
  have q_eq (a b : Coeff hn F) : q a b = inner ℝ a b / d := rfl
  have qadd (a b : Coeff hn F) : q (a + b) (a + b) = q a a + 2 * q a b + q b b := by
    simp only [q_eq, real_inner_add_add_self, add_div, mul_div_assoc]
  have he : q e e = 1 := H.oneNorm
  have hd : d ≠ 0 := by
    intro h
    simp [q_eq, h] at he
  have adj (B : Coeff hn F →ₗ[ℝ] Coeff hn F →ₗ[ℝ] Coeff hn F)
      (hunit : ∀ b, B e b = b)
      (hnorm : ∀ a b, q (B a b) (B a b) = q a a * q b b) :
      q (B x y) z = q y (B (coeffConj U x) z) := by
    let T := B x
    have hdiag (b : Coeff hn F) : inner ℝ (T b) b = q x e * inner ℝ b b := by
      apply (div_left_inj' hd).mp
      rw [mul_div_assoc, ← q_eq, ← q_eq]
      have h := hnorm (x + e) b
      simp only [map_add, LinearMap.add_apply, hunit, qadd, he, add_mul, one_mul] at h
      linarith only [h, hnorm x b]
    let D := T.adjoint + T - (2 * q x e) • B e
    have hD : D.IsSymmetric := by
      intro a b
      simp only [D, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, hunit,
        inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right, add_comm]
    have hD0 : D = 0 := hD.inner_map_self_eq_zero.mp fun b => by
      simp only [D, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, hunit,
        inner_sub_left, inner_add_left, real_inner_smul_left, LinearMap.adjoint_inner_left,
        real_inner_comm (T b) b, hdiag, ← two_mul, mul_assoc, sub_self]
    have hconj : T.adjoint = B (coeffConj U x) := by
      rw [show coeffConj U x = (2 * q x e) • e - x from rfl, map_sub, map_smul]
      exact eq_sub_of_add_eq (sub_eq_zero.mp hD0)
    simp only [q_eq, ← hconj, LinearMap.adjoint_inner_right, T]
  obtain ⟨m, hm⟩ := H.bilinear
  change ∀ a b, m a b = coeffMul S a b at hm
  have hm_norm (a b : Coeff hn F) : q (m a b) (m a b) = q a a * q b b := by
    rw [hm]
    exact H.compose a b
  have hleft := adj m (fun b => (hm e b).trans (H.unit b).1) hm_norm
  have hright := adj m.flip (fun b => (hm b e).trans (H.unit b).2) (fun a b => by
    rw [LinearMap.flip_apply, hm_norm, mul_comm])
  simpa only [LinearMap.flip_apply, hm] using And.intro hleft hright

theorem composition_alternative {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} {U : Spokes hn F}
    (S : Slots U) (H : NormComposition (coefficients S) coeffPair) (x y : Coeff hn F) :
    coeffMul S (coeffMul S x x) y = coeffMul S x (coeffMul S x y) ∧
    coeffMul S (coeffMul S y x) x = coeffMul S y (coeffMul S x x) := by
  obtain ⟨m, hm⟩ := H.bilinear
  change ∀ u v, m u v = coeffMul S u v at hm
  simp only [← hm]
  let V := Coeff hn F
  let e : V := baseUnit U
  let d := 2 * inner ℝ (F.p (first hn)) (F.p (first hn))
  have hpair (u v : V) : coeffPair u v = inner ℝ u v / d := rfl
  have he : coeffPair e e = 1 := H.oneNorm
  have hd : d ≠ 0 := by
    intro hz
    have h := he
    rw [hpair, hz, div_zero] at h
    exact zero_ne_one h
  let a := coeffPair x x
  let b := 2 * coeffPair x e
  have hshift : coeffPair (x + e) (x + e) = a + b + 1 := by
    simp only [a, b, hpair, real_inner_add_add_self, add_div, mul_div_assoc]
    rw [← hpair e e, he]
  have alt (M : V →ₗ[ℝ] V →ₗ[ℝ] V)
      (hunit : ∀ u, M e u = u ∧ M u e = u)
      (hcomp : ∀ u v, coeffPair (M u v) (M u v) = coeffPair u u * coeffPair v v) :
      M (M x x) y = M x (M x y) := by
    have hnorm (u v : V) : inner ℝ (M u v) (M u v) = coeffPair u u * inner ℝ v v := by
      have h := hcomp u v
      rw [hpair (M u v), hpair v v, ← mul_div_assoc] at h
      exact (div_left_inj' hd).mp h
    -- The norm law determines the Gram operator of left multiplication.
    have hgram (u : V) : (M u).adjoint * M u = coeffPair u u • (1 : Module.End ℝ V) := by
      rw [← sub_eq_zero]
      refine ((LinearMap.isSymmetric_adjoint_mul_self (M u)).sub
        (LinearMap.IsSymmetric.one.smul rfl)).inner_map_self_eq_zero.mp ?_
      intro v
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
        Module.End.one_apply, inner_sub_left, LinearMap.adjoint_inner_left, real_inner_smul_left,
        hnorm, sub_self]
    have hOne : M e = (1 : Module.End ℝ V) := LinearMap.ext fun v => (hunit v).1
    -- Compare the Gram identities at x and at x + e to get the sum with the adjoint.
    have hsum : (M x).adjoint + M x = b • (1 : Module.End ℝ V) := by
      apply add_left_cancel (a := a • (1 : Module.End ℝ V))
      apply add_right_cancel (b := (1 : Module.End ℝ V))
      simpa only [hshift, map_add, hOne, LinearMap.adjoint_one, add_mul, mul_add, one_mul,
        mul_one, hgram, add_smul, one_smul, a, add_assoc, add_left_comm, add_comm] using
        hgram (x + e)
    -- Left multiplication by x satisfies the same quadratic as x itself.
    have hquad (v : V) : M x (M x v) = b • M x v - a • v := by
      have h := LinearMap.congr_fun hsum (M x v)
      have h' : (M x).adjoint (M x v) = a • v := LinearMap.congr_fun (hgram x) v
      simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, h'] at h
      exact eq_sub_of_add_eq' h
    have hsquare : M x x = b • x - a • e := by
      simpa only [(hunit x).2] using hquad e
    simp only [hquad, hsquare, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
      (hunit y).1]
  have hunit (u : V) : m e u = u ∧ m u e = u := by
    simpa only [hm, coefficients, e] using H.unit u
  have hcomp (u v : V) : coeffPair (m u v) (m u v) = coeffPair u u * coeffPair v v := by
    simpa only [hm, coefficients] using H.compose u v
  -- Apply left alternativity to the opposite product for the right-hand law.
  refine ⟨alt m hunit hcomp, (alt m.flip (fun u => ⟨(hunit u).2, (hunit u).1⟩) ?_).symm⟩
  intro u v
  rw [LinearMap.flip_apply, hcomp, mul_comm]

theorem proper_image_associative {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} {U : Spokes hn F}
    (S : Slots U) (H : NormComposition (coefficients S) coeffPair)
    {K : Type} [AddCommGroup K] [Module ℝ K] {A : ScalarAlgebra K}
    (E : AlgebraEmbedding A (coefficients S)) (h : ¬ Function.Surjective E.linear) :
    ∀ x y z, A.mul (A.mul x y) z = A.mul x (A.mul y z) := by
  let V := Coeff hn F
  let e : V := baseUnit U
  let d := 2 * inner ℝ (F.p (first hn)) (F.p (first hn))
  let q (a b : V) : ℝ := inner ℝ a b / d
  let t (a : V) : ℝ := 2 * q a e
  obtain ⟨m, hm⟩ := H.bilinear
  change ∀ a b, m a b = coeffMul S a b at hm
  have unitL (a : V) : m e a = a := (hm e a).trans (H.unit a).1
  have unitR (a : V) : m a e = a := (hm a e).trans (H.unit a).2
  have hd : d ≠ 0 := by
    intro hz
    have he : q e e = 1 := H.oneNorm
    simp [q, hz] at he
  have qzero (a b : V) : q a b = 0 ↔ inner ℝ a b = 0 := by
    simp [q, div_eq_zero_iff, hd]
  have qsymm (a b : V) : q a b = q b a := by
    simp only [q, real_inner_comm a b]
  have qaddL (a b c : V) : q (a + b) c = q a c + q b c := by
    simp only [q, inner_add_left, add_div]
  have qaddR (a b c : V) : q a (b + c) = q a b + q a c := by
    simp only [q, inner_add_right, add_div]
  have qsmul (r : ℝ) (a b : V) : q (r • a) b = r * q a b := by
    simp only [q, real_inner_smul_left, mul_div_assoc]
  have qsum (a b : V) : q (a + b) (a + b) = q a a + 2 * q a b + q b b := by
    simp only [q, real_inner_add_add_self, add_div, mul_div_assoc]
  have comp (a b : V) : q (m a b) (m a b) = q a a * q b b := by
    rw [hm]
    exact H.compose a b
  -- Polarize norm composition in both arguments.
  have pair_mul (a x y : V) : q (m a x) (m a y) = q a a * q x y := by
    have hh := comp a (x + y)
    rw [map_add, qsum, qsum, comp, comp] at hh
    linarith only [hh]
  have cross (a b x y : V) :
      q (m a x) (m b y) + q (m b x) (m a y) = (2 * q a b) * q x y := by
    have hh := pair_mul (a + b) x y
    rw [qsum] at hh
    simp only [map_add, LinearMap.add_apply, qaddL, qaddR, pair_mul] at hh
    linarith only [hh]
  have left_adj (a x y : V) :
      q (m a x) y + q x (m a y) = t a * q x y := by
    simpa only [unitL, t] using cross a e x y
  have right_adj (a x y : V) :
      q (m x a) y + q x (m y a) = t a * q x y := by
    have hh := cross x y a e
    rw [unitR, unitR, qsymm (m y a) x] at hh
    simpa only [t, mul_right_comm] using hh
  -- Right multiplication by a traceless v orthogonal to a satisfies this anticommutator law.
  have right_orth (a v x : V) (hve : q v e = 0) (hav : q a v = 0) :
      m (m x a) v + m (m x v) a = t a • m x v := by
    apply ext_inner_right ℝ
    intro y
    apply (div_left_inj' hd).mp
    change q (m (m x a) v + m (m x v) a) y = q (t a • m x v) y
    rw [qaddL, qsmul]
    have hcross := cross x y a v
    rw [hav, mul_zero, qsymm (m y a) (m x v)] at hcross
    have h₁ := right_adj v (m x a) y
    simp only [t, hve, mul_zero, zero_mul] at h₁
    have h₂ := right_adj a (m x v) y
    linarith only [h₁, h₂, hcross]
  let W : Submodule ℝ V := LinearMap.range E.linear
  have hW : W ≠ ⊤ := fun hw => h (LinearMap.range_eq_top.mp hw)
  have hu_exists : Wᗮ ≠ ⊥ := fun hw => hW (W.orthogonal_eq_bot_iff.mp hw)
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu_exists
  have eW : e ∈ W := ⟨A.one, E.one⟩
  have mulE (a b : K) : m (E.linear a) (E.linear b) = E.linear (A.mul a b) :=
    (hm _ _).trans (E.mul a b).symm
  have mulW {a b : V} (ha : a ∈ W) (hb : b ∈ W) : m a b ∈ W := by
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp ha
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hb
    exact ⟨A.mul x y, (mulE x y).symm⟩
  have qorth {a v : V} (ha : a ∈ W) (hv : v ∈ Wᗮ) : q a v = 0 :=
    (qzero a v).mpr ((W.mem_orthogonal v).mp hv a ha)
  have mul_perp {a : V} (ha : a ∈ W) : m a u ∈ Wᗮ := by
    rw [W.mem_orthogonal']
    intro b hb
    apply (qzero _ _).mp
    have hh := left_adj a u b
    rw [qsymm u b, qorth hb hu, mul_zero, qsymm u (m a b), qorth (mulW ha hb) hu,
      add_zero] at hh
    exact hh
  have right_perp {a v : V} (ha : a ∈ W) (hv : v ∈ Wᗮ) (x : V) :
      m (m x a) v + m (m x v) a = t a • m x v :=
    right_orth a v x ((qsymm v e).trans (qorth eW hv)) (qorth ha hv)
  -- Transport into the complement reverses the order in the left multiplication action.
  have transport {a b : V} (ha : a ∈ W) (hb : b ∈ W) : m a (m b u) = m (m b a) u := by
    have hh := right_perp ha (mul_perp hb) e
    simp only [unitL] at hh
    exact add_right_cancel (hh.trans (right_perp ha hu b).symm)
  have cancel_u : Function.Injective (fun a : V => m a u) := by
    intro a b hab
    have hh : m (a - b) u = 0 := by
      simpa only [map_sub, LinearMap.sub_apply, sub_eq_zero] using hab
    have qself (v : V) : q v v = 0 ↔ v = 0 := (qzero v v).trans inner_self_eq_zero
    have hc := comp (a - b) u
    rw [hh, (qself 0).mpr rfl] at hc
    exact sub_eq_zero.mp ((qself _).mp ((mul_eq_zero.mp hc.symm).resolve_right
      fun hz => hu0 ((qself u).mp hz)))
  have assoc_image {a b c : V} (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W) :
      m (m a b) c = m a (m b c) := by
    have hh := right_perp hc (mul_perp ha) b
    rw [transport (mulW hb hc) ha, transport hb ha] at hh
    exact cancel_u (add_right_cancel ((right_perp hc hu (m a b)).trans hh.symm))
  intro x y z
  apply E.injective
  simpa only [mulE] using assoc_image (a := E.linear x) (b := E.linear y) (c := E.linear z)
    ⟨x, rfl⟩ ⟨y, rfl⟩ ⟨z, rfl⟩

def diagEntry {K : Type} [Zero K] {n : ℕ} (a : K) (i : Fin n) :
    Matrix (Fin n) (Fin n) K :=
  fun p q => if p = i ∧ q = i then a else 0

def matrixSlot {K : Type} [Zero K] {n : ℕ} (A : ScalarAlgebra K) (i j : Fin n) (x : K) :
    Matrix (Fin n) (Fin n) K :=
  fun p q => if p = i ∧ q = j then x else if p = j ∧ q = i then A.star x else 0

def hermitian {K : Type} {n : ℕ} (A : ScalarAlgebra K) (a : Matrix (Fin n) (Fin n) K) :
    Prop :=
  ∀ i j, A.star (a j i) = a i j

def matrixJordan {K : Type} [AddCommGroup K] [Module ℝ K] {n : ℕ} (A : ScalarAlgebra K)
    (x y : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  (1/2 : ℝ) • (rawMatMul A.mul x y + rawMatMul A.mul y x)

structure MatrixCoords {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} {U : Spokes hn F}
    (S : Slots U) {K : Type} [AddCommGroup K] [Module ℝ K] {A : ScalarAlgebra K}
    (E : AlgebraEmbedding A (coefficients S)) where
  map : J →ₗ[ℝ] Matrix (Fin n) (Fin n) K
  diag : ∀ i, map (F.p i) = diagEntry A.one i
  off : ∀ i j (h : i < j) x, map (slot S i j h.ne (E.linear x)) = matrixSlot A i j x

theorem matrix_coordinate_map {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} {U : Spokes hn F}
    (S : Slots U) (H : NormComposition (coefficients S) coeffPair)
    {K : Type} [AddCommGroup K] [Module ℝ K] {A : ScalarAlgebra K}
    (E : AlgebraEmbedding A (coefficients S)) (hE : Function.Surjective E.linear) :
    Nonempty (MatrixCoords S E) := by
  classical
  let e : K ≃ₗ[ℝ] Coeff hn F := LinearEquiv.ofBijective E.linear ⟨E.injective, hE⟩
  -- The conjugation law makes the lower entry of a matrix slot real-linear.
  let b := (coefficients S).one
  let c : ℝ := 2 * inner ℝ (F.p (first hn)) (F.p (first hn))
  let conjL : Coeff hn F →ₗ[ℝ] Coeff hn F :=
    ((2 / c) • ((innerₛₗ ℝ (b : J)).comp
      (frameBlockRaw F (first hn) (second hn)).subtype)).smulRight b - LinearMap.id
  have hconj (x : Coeff hn F) : conjL x = (coefficients S).star x := by
    rw [H.conj]
    change ((2 / c * inner ℝ (b : J) (x : J)) • b - x) =
      (2 * (inner ℝ (x : J) (b : J) / c)) • b - x
    rw [real_inner_comm (b : J) (x : J), div_mul_eq_mul_div, mul_div_assoc]
  let starL : K →ₗ[ℝ] K := e.symm.toLinearMap ∘ₗ conjL ∘ₗ e.toLinearMap
  have hstar (x : K) : starL x = A.star x := by
    change e.symm (conjL (E.linear x)) = A.star x
    rw [hconj, ← E.star]
    exact e.symm_apply_apply _
  let offL (i j : Fin n) : K →ₗ[ℝ] Matrix (Fin n) (Fin n) K :=
    { toFun := matrixSlot A i j
      map_add' := by
        intro x y
        ext p q
        simp only [matrixSlot, Matrix.add_apply, ← hstar]
        split_ifs <;> simp
      map_smul' := by
        intro r x
        ext p q
        simp only [matrixSlot, Matrix.smul_apply, ← hstar]
        split_ifs <;> simp }
  let diagL (i : Fin n) : J →ₗ[ℝ] Matrix (Fin n) (Fin n) K :=
    ((inner ℝ (F.p i) (F.p i))⁻¹ • (innerₛₗ ℝ (F.p i))).smulRight (diagEntry A.one i)
  have hdiag (i : Fin n) : diagL i (F.p i) = diagEntry A.one i := by
    have hi : inner ℝ (F.p i) (F.p i) ≠ 0 :=
      fun h => (F.primitive i).ne_zero (inner_self_eq_zero.mp h)
    change ((inner ℝ (F.p i) (F.p i))⁻¹ * inner ℝ (F.p i) (F.p i)) • diagEntry A.one i = _
    rw [inv_mul_cancel₀ hi, one_smul]
  -- Use a sorted representative for each unordered pair.
  let ends : Sym2 (Fin n) → Fin n × Fin n :=
    Sym2.lift ⟨fun i j => (min i j, max i j), fun i j => Prod.ext (min_comm i j) (max_comm i j)⟩
  have ends_mk (i j : Fin n) (h : i ≤ j) : ends (Sym2.mk i j) = (i, j) := by
    change (min i j, max i j) = (i, j)
    rw [min_eq_left h, max_eq_right h]
  have mk_ends (s : Sym2 (Fin n)) : Sym2.mk (ends s).1 (ends s).2 = s := by
    induction s using Sym2.ind with
    | _ i j =>
      change Sym2.mk (min i j) (max i j) = Sym2.mk i j
      rcases le_total i j with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h, Sym2.eq_swap (a := j) (b := i)]
  let raw (i j : Fin n) : frameBlockRaw F i j →ₗ[ℝ] Matrix (Fin n) (Fin n) K :=
    if h : i < j then offL i j ∘ₗ e.symm.toLinearMap ∘ₗ (S.upper i j h).symm.toLinearMap
    else diagL i ∘ₗ (frameBlockRaw F i j).subtype
  let castBlock (s : Sym2 (Fin n)) : frameBlock F s ≃ₗ[ℝ] frameBlockRaw F (ends s).1 (ends s).2 :=
    LinearEquiv.ofEq _ _ ((congrArg (frameBlock F) (mk_ends s).symm).trans
      (frameBlock_mk F (ends s).1 (ends s).2))
  let part (s : Sym2 (Fin n)) : frameBlock F s →ₗ[ℝ] Matrix (Fin n) (Fin n) K :=
    raw (ends s).1 (ends s).2 ∘ₗ (castBlock s).toLinearMap
  let decomp := LinearEquiv.ofBijective (DirectSum.coeLinearMap (frameBlock F)) (frameBlock_isInternal F)
  let M : J →ₗ[ℝ] Matrix (Fin n) (Fin n) K :=
    DirectSum.toModule ℝ (Sym2 (Fin n)) (Matrix (Fin n) (Fin n) K) part ∘ₗ decomp.symm.toLinearMap
  have hM (i j : Fin n) (h : i ≤ j) (z : frameBlockRaw F i j) : M (z : J) = raw i j z := by
    let v : frameBlock F (Sym2.mk i j) := (LinearEquiv.ofEq _ _ (frameBlock_mk F i j)).symm z
    have hv : decomp (DirectSum.lof ℝ (Sym2 (Fin n)) (fun s => ↥(frameBlock F s))
        (Sym2.mk i j) v) = (z : J) := DirectSum.coeLinearMap_lof (frameBlock F) (Sym2.mk i j) v
    change DirectSum.toModule ℝ _ _ part (decomp.symm (z : J)) = _
    rw [← hv, LinearEquiv.symm_apply_apply, DirectSum.toModule_lof]
    have eval (p : Fin n × Fin n) (hp : p = (i, j)) (y : frameBlockRaw F p.1 p.2)
        (hy : (y : J) = (z : J)) : raw p.1 p.2 y = raw i j z := by
      subst p
      exact congrArg (raw i j) (Subtype.ext hy)
    exact eval _ (ends_mk i j h) _ rfl
  refine ⟨⟨M, ?_, ?_⟩⟩
  · intro i
    have hi : F.p i ∈ frameBlockRaw F i i := by
      rw [frameBlockRaw_self_eq_span]
      exact Submodule.subset_span (Set.mem_singleton _)
    calc
      M (F.p i) = raw i i ⟨F.p i, hi⟩ := hM i i le_rfl ⟨F.p i, hi⟩
      _ = diagEntry A.one i := by simpa [raw] using hdiag i
  · intro i j hij x
    have he : e.symm (E.linear x) = x := e.symm_apply_apply x
    rw [slot, dif_pos hij, hM i j hij.le]
    simp [raw, hij, offL, he]

theorem matrix_atom_products {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} {U : Spokes hn F}
    (S : Slots U) (H : NormComposition (coefficients S) coeffPair)
    {K : Type} [AddCommGroup K] [Module ℝ K] {A : ScalarAlgebra K}
    (E : AlgebraEmbedding A (coefficients S)) (hE : Function.Surjective E.linear)
    (T : MatrixCoords S E) (i j : Fin n) :
    T.map (F.p i * F.p j) = matrixJordan A (T.map (F.p i)) (T.map (F.p j)) := by
  classical
  let e : K ≃ₗ[ℝ] Coeff hn F := LinearEquiv.ofBijective E.linear ⟨E.injective, hE⟩
  let b := Module.finBasis ℝ (Coeff hn F)
  obtain ⟨m, hm⟩ := H.bilinear
  -- Multiply in the finite coefficient basis, then transfer back to K.
  have hmul (x y : K) :
      A.mul x y = e.symm (∑ t, b.repr (e y) t • m (e x) (b t)) := by
    apply e.injective
    rw [e.apply_symm_apply]
    simp only [← map_smul (m (e x))]
    rw [← map_sum (m (e x)), b.sum_repr, hm]
    exact E.mul x y
  have hzero (x : K) : A.mul 0 x = 0 := by simp [hmul]
  have he : e A.one = (coefficients S).one := E.one
  have hone (x : K) : A.mul A.one x = x := by
    simp only [hmul, he, hm, fun z => (H.unit z).1, b.sum_repr, e.symm_apply_apply]
  have hdiag (a b : Fin n) :
      rawMatMul A.mul (diagEntry A.one a) (diagEntry A.one b) =
        if a = b then diagEntry A.one a else 0 := by
    ext p q
    rw [rawMatMul, Finset.sum_eq_single a]
    · rcases eq_or_ne a b with rfl | hab
      · by_cases hp : p = a <;> simp [diagEntry, hp, hone, hzero]
      · by_cases hp : p = a <;> simp [diagEntry, hab, hp, hone, hzero]
    · intro k _ hka
      simp [diagEntry, hka, hzero]
    · simp
  rw [T.diag, T.diag, matrixJordan, hdiag, hdiag]
  by_cases h : i = j
  · subst j
    rw [F.orthIdem.idem, T.diag, ← two_smul ℝ, smul_smul]
    norm_num
  · simp [h, Ne.symm h, F.orthIdem.orth i j h]

theorem matrix_disjoint_slots {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} {U : Spokes hn F}
    (S : Slots U) (H : NormComposition (coefficients S) coeffPair)
    {K : Type} [AddCommGroup K] [Module ℝ K] {A : ScalarAlgebra K}
    (E : AlgebraEmbedding A (coefficients S)) (hE : Function.Surjective E.linear)
    (T : MatrixCoords S E) (i j k l : Fin n) (hij : i < j) (hkl : k < l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (x y : K) :
    let u := slot S i j hij.ne (E.linear x)
    let v := slot S k l hkl.ne (E.linear y)
    T.map (u*v) = matrixJordan A (T.map u) (T.map v) := by
  intro u v
  have hprod : u * v = 0 := by
    have hu : u ∈ frameBlockRaw F i j := by
      simpa only [u, slot, dif_pos hij] using (S.upper i j hij (E.linear x)).property
    have hv : v ∈ frameBlockRaw F k l := by
      simpa only [v, slot, dif_pos hkl] using (S.upper k l hkl (E.linear y)).property
    obtain ⟨hui, huj⟩ := (mem_frameBlockRaw_off hij.ne).mp hu
    obtain ⟨hvk, hvl⟩ := (mem_frameBlockRaw_off hkl.ne).mp hv
    let e := F.p i + F.p j
    have he : Idempotent e :=
      add_idem_of_orthogonal (F.orthIdem.idem i) (F.orthIdem.idem j) (F.orthIdem.orth i j hij.ne)
    have heu : e * u = u := by
      dsimp only [e]
      rw [add_mul, hui, huj]
      module
    have hev : e * v = 0 := by
      dsimp only [e]
      rw [add_mul, frame_mul_eq_zero_of_eigen_half F hkl.ne hik hil hvk hvl,
        frame_mul_eq_zero_of_eigen_half F hkl.ne hjk hjl hvk hvl, add_zero]
    -- Resolve the first slot in its Peirce-one corner. Every idempotent in the
    -- resolution has a nonnegative multiplication form, and their sum kills v.
    obtain ⟨r, f, lam, hf, _, hsum, hres⟩ := peirce_corner_spectral e u he heu
    have hnneg (t : Fin r) (z : J) : 0 ≤ inner ℝ (f t * z) z := by
      rw [EuclideanJordanAlgebra.mul_comm (f t) z, EuclideanJordanAlgebra.inner_assoc]
      exact (square_cone_selfdual (f t)).mp ⟨f t, hf t⟩ (z * z) ⟨z, rfl⟩
    have htotal : (∑ t, inner ℝ (f t * v) v) = 0 := by
      rw [← sum_inner, ← Finset.sum_mul, hsum, hev, inner_zero_left]
    have hfv (t : Fin r) : f t * v = 0 := by
      have hnull := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => hnneg s v)).mp htotal t
        (Finset.mem_univ t)
      let w := f t * v
      have hpoly (a : ℝ) :
          0 ≤ inner ℝ (f t * w) w * (a * a) + (2 * inner ℝ w w) * a + 0 := by
        have h := hnneg t (v + a • w)
        simp only [mul_add, mul_smul_comm, inner_add_left, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, hnull] at h
        rw [EuclideanJordanAlgebra.inner_assoc (f t) w v, show f t * v = w from rfl] at h
        nlinarith only [h]
      show w = 0
      simpa [discrim] using discrim_le_zero hpoly
    rw [hres, Finset.sum_mul]
    simp only [smul_mul_assoc, hfv, smul_zero, Finset.sum_const_zero]
  obtain ⟨m, hm⟩ := H.bilinear
  let equiv := LinearEquiv.ofBijective E.linear ⟨E.injective, hE⟩
  have hmul (a b : K) : A.mul a b = equiv.symm (m (equiv a) (equiv b)) := by
    apply equiv.injective
    rw [LinearEquiv.apply_symm_apply, hm]
    exact E.mul a b
  have hzero_left (a : K) : A.mul 0 a = 0 := by
    simp only [hmul, map_zero, LinearMap.zero_apply]
  have hzero_right (a : K) : A.mul a 0 = 0 := by
    simp only [hmul, map_zero]
  have hraw (a b c d : Fin n) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
      (z w : K) : rawMatMul A.mul (matrixSlot A a b z) (matrixSlot A c d w) = 0 := by
    ext p q
    change (∑ t : Fin n, A.mul (matrixSlot A a b z p t) (matrixSlot A c d w t q)) = 0
    apply Finset.sum_eq_zero
    intro t _
    by_cases hta : t = a
    · subst t
      simp [matrixSlot, hac, had, hzero_right]
    by_cases htb : t = b
    · subst t
      simp [matrixSlot, hbc, hbd, hzero_right]
    · simp [matrixSlot, hta, htb, hzero_left]
  rw [hprod, map_zero, T.off i j hij, T.off k l hkl, matrixJordan,
    hraw i j k l hik hil hjk hjl, hraw k l i j hik.symm hjk.symm hil.symm hjl.symm,
    add_zero, smul_zero]

theorem matrix_adjacent_slots {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} {U : Spokes hn F}
    (S : Slots U) (H : NormComposition (coefficients S) coeffPair)
    {K : Type} [AddCommGroup K] [Module ℝ K] {A : ScalarAlgebra K}
    (E : AlgebraEmbedding A (coefficients S)) (hE : Function.Surjective E.linear)
    (T : MatrixCoords S E) (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (x y : K)
    (hmul : (2 : ℝ) • (slot S i j hij (E.linear x) * slot S j k hjk (E.linear y)) =
      slot S i k hik (coeffMul S (E.linear x) (E.linear y))) :
    let u := slot S i j hij (E.linear x)
    let v := slot S j k hjk (E.linear y)
    T.map (u*v) = matrixJordan A (T.map u) (T.map v) := by
  classical
  have hEm (a b : K) : E.linear (A.mul a b) = coeffMul S (E.linear a) (E.linear b) := E.mul a b
  have hEs (a : K) : E.linear (A.star a) = coeffConj U (E.linear a) := E.star a
  have hlaws : (∀ a b, A.star (A.mul a b) = A.mul (A.star b) (A.star a)) ∧
      (∀ a, A.star (A.star a) = a) ∧ (∀ a, A.mul 0 a = 0) ∧ (∀ a, A.mul a 0 = 0) := by
    -- Transport the inner product and the bilinear product to K.
    let f : K ≃ₗ[ℝ] Coeff hn F := LinearEquiv.ofBijective E.linear ⟨E.injective, hE⟩
    let : NormedAddCommGroup K := NormedAddCommGroup.induced K (Coeff hn F) f f.injective
    let : InnerProductSpace ℝ K := InnerProductSpace.induced f
    let : FiniteDimensional ℝ K := f.symm.finiteDimensional
    obtain ⟨m₀, hm₀⟩ := H.bilinear
    let m : K →ₗ[ℝ] K →ₗ[ℝ] K := (m₀.compl₁₂ E.linear E.linear).compr₂ f.symm.toLinearMap
    have hm (a b : K) : m a b = A.mul a b := by
      change f.symm (m₀ (E.linear a) (E.linear b)) = A.mul a b
      rw [hm₀, ← E.mul]
      exact f.symm_apply_apply (A.mul a b)
    let e := A.one
    let d := 2 * inner ℝ (F.p (first hn)) (F.p (first hn))
    let q : K →ₗ[ℝ] K →ₗ[ℝ] ℝ := d⁻¹ • innerₗ K
    have hqd (a b : K) : q a b = inner ℝ a b / d := by
      change d⁻¹ * inner ℝ a b = inner ℝ a b / d
      rw [div_eq_mul_inv, mul_comm]
    have hq (a b : K) : q a b = coeffPair (E.linear a) (E.linear b) := hqd a b
    have he : E.linear e = (coefficients S).one := E.one
    have hone : q e e = 1 := by simpa only [hq, he] using H.oneNorm
    have hd : d ≠ 0 := by
      intro h
      simp [hqd, h] at hone
    have hsym (a b : K) : q a b = q b a := by
      rw [hqd, hqd, real_inner_comm a b]
    have hunitL (a : K) : m e a = a := E.injective (by
      simpa only [hm, E.mul, he] using (H.unit (E.linear a)).1)
    have hunitR (a : K) : m a e = a := E.injective (by
      simpa only [hm, E.mul, he] using (H.unit (E.linear a)).2)
    have hstar (a : K) : A.star a = (2 * q a e) • e - a := E.injective (by
      simpa only [map_sub, map_smul, hq, he] using (E.star a).trans (H.conj (E.linear a)))
    have hcomp (a b : K) : q (m a b) (m a b) = q a a * q b b := by
      simpa only [hq, hm, E.mul] using H.compose (E.linear a) (E.linear b)
    -- Polarize first in the second argument, then against the unit in the first.
    have hpolar (L : K →ₗ[ℝ] K) (s : ℝ) (h : ∀ b, q (L b) (L b) = s * q b b) (b c : K) :
        q (L b) (L c) = s * q b c := by
      have hbc := h (b + c)
      simp only [map_add, LinearMap.add_apply, hsym (L c) (L b), hsym c b, h] at hbc
      linarith only [hbc]
    have hskew (M : K →ₗ[ℝ] K →ₗ[ℝ] K) (hu : ∀ b, M e b = b)
        (hc : ∀ a b, q (M a b) (M a b) = q a a * q b b) (a b c : K) :
        q (M a b) c + q (M a c) b = 2 * q a e * q b c := by
      have hh (a : K) := hpolar (M a) (q a a) (hc a) b c
      have ha := hh (a + e)
      simp only [map_add, LinearMap.add_apply, hu, hh a, hsym b (M a c),
        hsym e a, hone, add_mul, one_mul] at ha
      linarith only [ha]
    have hadj (a : K) : m (A.star a) = (m a).adjoint := by
      apply (LinearMap.eq_adjoint_iff _ _).mpr
      intro b c
      apply (div_left_inj' hd).mp
      simp only [← hqd, hstar a, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        hunitL, smul_eq_mul, hsym b (m a c)]
      linarith only [hskew m hunitL hcomp a b c]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b
      rw [← hm a b, ← hm (A.star b) (A.star a)]
      apply ext_inner_right ℝ
      intro c
      have htrace (s t : K) := hskew m hunitL hcomp s t e
      simp only [hunitR] at htrace
      have hright := hskew m.flip hunitR
        (fun s t => by simpa only [LinearMap.flip_apply, mul_comm (q t t)] using hcomp t s) c a b
      simp only [LinearMap.flip_apply] at hright
      apply (div_left_inj' hd).mp
      rw [hadj b, LinearMap.adjoint_inner_left]
      simp only [← hqd, hstar (m a b), hstar a, map_sub, map_smul, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, hsym e c, hsym e (m b c), hsym a (m b c)]
      linear_combination (2 * q c e) * htrace a b - (2 * q a e) * htrace b c -
        hskew m hunitL hcomp a b c + hright
    · intro a
      have h : m (A.star (A.star a)) = m a := by
        rw [hadj, hadj, LinearMap.adjoint_adjoint]
      simpa only [hunitR] using LinearMap.congr_fun h e
    · intro a
      rw [← hm, LinearMap.map_zero₂]
    · intro a
      rw [← hm, map_zero]
  obtain ⟨hstarMul, hstarStar, hzleft, hzright⟩ := hlaws
  have hreverse (a b : Fin n) (hab : a ≠ b) (z : K) :
      matrixSlot A b a (A.star z) = matrixSlot A a b z := by
    apply Matrix.ext
    intro p r
    by_cases hp : p = a ∧ r = b
    · have ht : ¬ (p = b ∧ r = a) := fun h => hab (hp.1.symm.trans h.1)
      simp only [matrixSlot, if_pos hp, if_neg ht, hstarStar]
    · simp only [matrixSlot, if_neg hp]
  have hslotCoord (a b : Fin n) (hab : a ≠ b) (z : K) :
      T.map (slot S a b hab (E.linear z)) = matrixSlot A a b z := by
    by_cases h : a < b
    · exact T.off a b h z
    · have hba : b < a := lt_of_le_of_ne (le_of_not_gt h) hab.symm
      have heq : slot S a b hab (E.linear z) = slot S b a hba.ne (E.linear (A.star z)) := by
        simp only [slot, dif_neg h, dif_pos hba, hEs]
      rw [heq, T.off b a hba, hreverse a b hab]
  -- The intermediate vertex is the only index that can contribute.
  have hraw (a b c : Fin n) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (s t : K) :
      rawMatMul A.mul (matrixSlot A a b s) (matrixSlot A b c t) =
        (fun p r => if p = a ∧ r = c then A.mul s t else 0) := by
    apply Matrix.ext
    intro p r
    unfold rawMatMul
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
    · by_cases hp : p = a <;> by_cases hr : r = c <;>
        simp [matrixSlot, hp, hr, hab.symm, hbc, hzleft, hzright]
    · intro l _ hl
      by_cases hla : l = a
      · simp [matrixSlot, hla, hab, hac, hzright]
      · simp [matrixSlot, hl, hla, hzleft]
  have hrawSum : rawMatMul A.mul (matrixSlot A i j x) (matrixSlot A j k y) +
      rawMatMul A.mul (matrixSlot A j k y) (matrixSlot A i j x) = matrixSlot A i k (A.mul x y) := by
    apply Matrix.ext
    intro p r
    rw [Matrix.add_apply, hraw i j k hij hjk hik, ← hreverse j k hjk y, ← hreverse i j hij x,
      hraw k j i hjk.symm hij.symm hik.symm, ← hstarMul]
    by_cases hp : p = i ∧ r = k
    · have ht : ¬ (p = k ∧ r = i) := fun h => hik (hp.1.symm.trans h.1)
      simp only [matrixSlot, if_pos hp, if_neg ht, add_zero]
    · simp only [matrixSlot, if_neg hp, zero_add]
  dsimp only
  have htwo : (2 : ℝ) • T.map (slot S i j hij (E.linear x) * slot S j k hjk (E.linear y)) =
      matrixSlot A i k (A.mul x y) := by
    rw [← map_smul, hmul, ← hEm, hslotCoord]
  rw [hslotCoord, hslotCoord, matrixJordan, hrawSum, ← htwo, smul_smul]
  norm_num

theorem base_unit_laws {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} {U : Spokes hn F}
    (S : Slots U) (x : Coeff hn F) :
    coeffMul S (baseUnit U) x = x ∧ coeffMul S x (baseUnit U) = x := by
  let i := first hn
  let j := second hn
  let k := third hn
  have hij : i < j := by change 0 < 1; decide
  have hjk : j < k := by change 1 < 2; decide
  have hik := hij.trans hjk
  let u : J := baseUnit U
  let v : J := U.link k hik.ne.symm
  let L (z : J) : J := (2 : ℝ) • (u * z)
  let e := u * u
  let p := (1 : J) - e
  have he : e = F.p i + F.p j := U.square j hij.ne.symm
  have hsu : e * u = u := by
    obtain ⟨hi, hj⟩ := (mem_frameBlockRaw_off hij.ne).mp (baseUnit U).property
    rw [he, add_mul, hi, hj]
    module
  have hei : Idempotent e :=
    (EuclideanJordanAlgebra.jordan u u).symm.trans (congrArg (u * ·) hsu)
  have hep : e * p = 0 := by
    change e * (1 - e) = 0
    rw [mul_sub, EuclideanJordanAlgebra.mul_one', show e * e = e from hei, sub_self]
  have hup : u * p = 0 :=
    TwoCopies.peirce_zero_product e u p hei
      (show e * u = (1 : ℝ) • u by rw [one_smul, hsu])
      (show e * p = (0 : ℝ) • p by rw [zero_smul, hep])
  -- The linearized Jordan identity makes twice multiplication by u an involution
  -- on the half-Peirce space of its square e.
  have hcancel {z : J} (hz : z ∈ frameBlockRaw F i k) : L (L z) = z := by
    obtain ⟨hiz, hkz⟩ := (mem_frameBlockRaw_off hik.ne).mp hz
    have hjz := frame_mul_eq_zero_of_eigen_half F hik.ne hij.ne.symm hjk.ne hiz hkz
    have hez : e * z = (2 : ℝ)⁻¹ • z := by rw [he, add_mul, hiz, hjz, add_zero]
    have heuz : e * (u * z) = (2 : ℝ)⁻¹ • (u * z) := by
      change (u * u) * (u * z) = _
      rw [← EuclideanJordanAlgebra.jordan, show (u * u) * z = _ from hez, mul_smul_comm]
    have hp_mul {w : J} (hw : e * w = (2 : ℝ)⁻¹ • w) : w * p = (2 : ℝ)⁻¹ • w := by
      change w * (1 - e) = _
      rw [mul_sub, EuclideanJordanAlgebra.mul_one', EuclideanJordanAlgebra.mul_comm w e, hw]
      module
    have hl : z * (e * p) + (2 : ℝ) • (u * ((u * z) * p)) =
        e * (z * p) + (2 : ℝ) • ((u * z) * (u * p)) := by
      have hplus := EuclideanJordanAlgebra.jordan (u + z) p
      have hminus := EuclideanJordanAlgebra.jordan (u - z) p
      have hz' := EuclideanJordanAlgebra.jordan z p
      simp only [add_mul, mul_add, sub_mul, mul_sub,
        EuclideanJordanAlgebra.mul_comm z u] at hplus hminus
      linear_combination (norm := module) (1 / 2 : ℝ) • hplus - (1 / 2 : ℝ) • hminus - hz'
    simp only [hep, hup, mul_zero, add_zero, zero_add, smul_zero, hp_mul hez, hp_mul heuz,
      mul_smul_comm, hez] at hl
    simp only [L, mul_smul_comm]
    linear_combination (norm := module) (4 : ℝ) • hl
  have h12 (z : Coeff hn F) : (S.upper i j hij z : J) = z := by
    rw [S.formula]
    simp [orderedSlot, spokeSlot, i, j]
  have h13 (z : Coeff hn F) : (S.upper i k hik z : J) = (2 : ℝ) • ((z : J) * L v) := by
    rw [S.formula]
    simp only [orderedSlot, dif_pos (show i = first hn from rfl), spokeSlot,
      if_neg (show k ≠ second hn from hjk.ne.symm)]
    rfl
  have h23 (z : Coeff hn F) : (S.upper j k hjk z : J) = L (S.upper i k hik z : J) := by
    rw [S.formula, S.formula]
    simp only [orderedSlot, dif_neg (show j ≠ first hn from hij.ne.symm),
      dif_pos (show i = first hn from rfl)]
    rfl
  have hmul (a b : Coeff hn F) : (S.upper i k hik (coeffMul S a b) : J) =
      (2 : ℝ) • ((a : J) * L (S.upper i k hik b : J)) := by
    dsimp only [coeffMul]
    rw [LinearEquiv.apply_symm_apply]
    change (2 : ℝ) • ((S.upper i j hij a : J) * (S.upper j k hjk b : J)) = _
    rw [h12, h23]
  constructor
  · apply (S.upper i k hik).injective
    apply Subtype.ext
    rw [hmul]
    exact hcancel (S.upper i k hik x).property
  · apply (S.upper i k hik).injective
    apply Subtype.ext
    rw [hmul, h13 (baseUnit U), h13 x]
    change (2 : ℝ) • ((x : J) * L (L (L v))) = (2 : ℝ) • ((x : J) * L v)
    rw [hcancel (U.link k hik.ne.symm).property]

theorem composition_moufang {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} {U : Spokes hn F}
    (S : Slots U) (H : NormComposition (coefficients S) coeffPair) (x y z : Coeff hn F) :
    coeffMul S (coeffMul S x y) (coeffMul S z x) =
      coeffMul S (coeffMul S x (coeffMul S y z)) x := by
  let K := Coeff hn F
  let e : K := (coefficients S).one
  let d : ℝ := 2 * inner ℝ (F.p (first hn)) (F.p (first hn))
  let q (a b : K) : ℝ := inner ℝ a b / d
  obtain ⟨m, hm⟩ := H.bilinear
  change ∀ a b : K, m a b = coeffMul S a b at hm
  simp only [← hm]
  have q_one : q e e = 1 := H.oneNorm
  have hd : d ≠ 0 := by
    intro h
    simp only [q, h, div_zero, zero_ne_one] at q_one
  have q_add (a b c : K) : q (a + b) c = q a c + q b c := by
    simp only [q, inner_add_left, add_div]
  have q_add' (a b c : K) : q a (b + c) = q a b + q a c := by
    simp only [q, inner_add_right, add_div]
  have q_sub (a b c : K) : q (a - b) c = q a c - q b c := by
    simp only [q, inner_sub_left, sub_div]
  have q_smul (r : ℝ) (a b : K) : q (r • a) b = r * q a b := by
    simp only [q, real_inner_smul_left, mul_div_assoc]
  have q_sum (a b : K) : q (a + b) (a + b) = q a a + q b b + 2 * q a b := by
    simp only [q, inner_add_left, inner_add_right, real_inner_comm a b]
    ring
  have q_ext (a b : K) (h : ∀ w, q a w = q b w) : a = b :=
    ext_inner_right ℝ fun w => (div_left_inj' hd).mp (h w)
  have q_adj (f : K →ₗ[ℝ] K) (a b : K) : q (f.adjoint a) b = q a (f b) := by
    simp only [q, LinearMap.adjoint_inner_left]
  -- The norm law implies left alternativity for either order of multiplication.
  have left_alt (p : K →ₗ[ℝ] K →ₗ[ℝ] K)
      (heL : ∀ a, p e a = a) (heR : ∀ a, p a e = a)
      (hnorm : ∀ a b, q (p a b) (p a b) = q a a * q b b) (a b : K) :
      p (p a a) b = p a (p a b) := by
    have hsim (u v w : K) : q (p u v) (p u w) = q u u * q v w := by
      have h := hnorm u (v + w)
      rw [map_add, q_sum, q_sum, hnorm u v, hnorm u w] at h
      linear_combination (1 / 2 : ℝ) * h
    have hcomp (u v : K) : (p u).adjoint (p u v) = q u u • v := by
      apply q_ext
      intro w
      rw [q_adj, hsim, q_smul]
    have hadj (u v : K) : (p u).adjoint v = (2 * q u e) • v - p u v := by
      apply q_ext
      intro w
      rw [q_adj, q_sub, q_smul]
      have h := hsim (u + e) v w
      rw [q_sum, q_one] at h
      simp only [map_add, LinearMap.add_apply, heL, q_add, q_add', hsim] at h
      linear_combination h
    have hsq (v : K) : p a (p a v) = (2 * q a e) • p a v - q a a • v := by
      have h := hcomp a v
      rw [hadj] at h
      rw [← h, sub_sub_self]
    have haa := hsq e
    simp only [heR] at haa
    calc
      p (p a a) b = p ((2 * q a e) • a - q a a • e) b := by rw [← haa]
      _ = (2 * q a e) • p a b - q a a • b := by
        simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, heL]
      _ = p a (p a b) := (hsq b).symm
  have hn_m (a b : K) : q (m a b) (m a b) = q a a * q b b := by
    rw [hm]
    exact H.compose a b
  have hml (a : K) : m e a = a := by rw [hm]; exact (H.unit a).1
  have hmr (a : K) : m a e = a := by rw [hm]; exact (H.unit a).2
  have altL := left_alt m hml hmr hn_m
  have altR (a b : K) : m (m b a) a = m b (m a a) := by
    have hf (u v : K) : q (m.flip u v) (m.flip u v) = q u u * q v v :=
      (hn_m v u).trans (mul_comm _ _)
    exact (left_alt m.flip hmr hml hf a b).symm
  -- Polarization makes the associator cyclic and zero on repeated arguments.
  let A (a b c : K) : K := m (m a b) c - m a (m b c)
  have hLL (a c : K) : A a a c = 0 := sub_eq_zero.mpr (altL a c)
  have hRR (a b : K) : A a b b = 0 := sub_eq_zero.mpr (altR b a)
  have swapL (a b c : K) : A a b c = -A b a c := by
    apply eq_neg_of_add_eq_zero_left
    calc
      A a b c + A b a c = A (a + b) (a + b) c - A a a c - A b b c := by
        simp only [A, map_add, LinearMap.add_apply]
        abel
      _ = 0 := by simp only [hLL, sub_zero]
  have swapR (a b c : K) : A a b c = -A a c b := by
    apply eq_neg_of_add_eq_zero_left
    calc
      A a b c + A a c b = A a (b + c) (b + c) - A a b b - A a c c := by
        simp only [A, map_add, LinearMap.add_apply]
        abel
      _ = 0 := by simp only [hRR, sub_zero]
  have cyc (a b c : K) : A a b c = A b c a := by
    rw [swapL a b c, swapR b a c, neg_neg]
  have flex (a b : K) : A a b a = 0 := (cyc a b a).trans (hRR b a)
  have teich (a b c d' : K) :
      A (m a b) c d' - A a (m b c) d' + A a b (m c d') =
        m a (A b c d') + m (A a b c) d' := by
    simp only [A, map_sub, LinearMap.sub_apply]
    abel
  have h₁ : A (m x x) y z - A (m x y) z x = m x (A x y z) := by
    simpa only [hLL, map_zero, LinearMap.zero_apply, add_zero, ← cyc x (m x y) z]
      using teich x x y z
  have h₂ : -A x y (m z x) + A (m x x) y z = m (A x y z) x := by
    simpa only [hRR, map_zero, zero_add, zero_sub, ← cyc x y (m z x),
      ← cyc (m x x) y z, ← cyc x y z] using teich y z x x
  have h₃ : A (m x y) z x + A x y (m z x) = m x (A x y z) + m (A x y z) x := by
    simpa only [flex, sub_zero, ← cyc x y z] using teich x y z x
  have hassoc : A (m x y) z x = m (A x y z) x := by
    apply smul_right_injective K (show (2 : ℝ) ≠ 0 by norm_num)
    simp only [two_smul]
    calc
      _ = (A (m x y) z x + A x y (m z x)) + (-A x y (m z x) + A (m x x) y z) -
          (A (m x x) y z - A (m x y) z x) := by abel
      _ = _ := by rw [h₁, h₂, h₃]; abel
  simp only [A, map_sub, LinearMap.sub_apply, sub_right_inj] at hassoc
  exact hassoc

theorem double_complex {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} {U : Spokes hn F}
    (S : Slots U) (E : AlgebraEmbedding (double complexAlg) (coefficients S)) :
    Nonempty (AlgebraEmbedding quaternionAlg (coefficients S)) := by
  let f : Quaternion ℝ ≃ₗ[ℝ] ℂ × ℂ :=
    { toFun := fun q => (⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩)
      invFun := fun z => ⟨z.1.re, z.1.im, z.2.re, z.2.im⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro r q
        apply Prod.ext <;> apply Complex.ext <;>
          simp only [RingHom.id_apply, Prod.smul_def, Complex.smul_re, Complex.smul_im,
            Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul] }
  have hf (q : Quaternion ℝ) : f q = (⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩) := rfl
  have hmul (x y : Quaternion ℝ) :
      f (quaternionAlg.mul x y) = (double complexAlg).mul (f x) (f y) := by
    apply Prod.ext <;> apply Complex.ext <;>
      simp only [quaternionAlg, double, complexAlg, hf, Quaternion.re_mul, Quaternion.imI_mul,
        Quaternion.imJ_mul, Quaternion.imK_mul, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im] <;> ring
  have hstar (x : Quaternion ℝ) : f (quaternionAlg.star x) = (double complexAlg).star (f x) := by
    apply Prod.ext <;> apply Complex.ext <;>
      simp only [quaternionAlg, double, complexAlg, hf, Quaternion.re_star, Quaternion.imI_star,
        Quaternion.imJ_star, Quaternion.imK_star, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.neg_re, Complex.neg_im]
  have hone : f quaternionAlg.one = (double complexAlg).one := rfl
  -- Recover the quaternion coordinates by projecting onto the image of the double.
  let K := LinearMap.range E.linear
  let e := LinearEquiv.ofInjective E.linear E.injective
  let : FiniteDimensional ℝ K := FiniteDimensional.finiteDimensional_submodule K
  have hrecover : Function.LeftInverse
      (fun v => f.symm (e.symm (K.orthogonalProjectionOnto v))) (E.linear.comp f.toLinearMap) := by
    intro q
    change f.symm (e.symm (K.orthogonalProjectionOnto (e (f q) : Coeff hn F))) = q
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, e.symm_apply_apply,
      f.symm_apply_apply]
  refine ⟨⟨E.linear.comp f.toLinearMap, hrecover.injective, ?_, ?_, ?_⟩⟩
  · intro x y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hmul, E.mul]
  · intro x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hstar, E.star]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hone, E.one]

theorem double_embedding {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} {U : Spokes hn F}
    (S : Slots U) (H : NormComposition (coefficients S) coeffPair)
    {K : Type} [AddCommGroup K] [Module ℝ K] {A : ScalarAlgebra K}
    (E : AlgebraEmbedding A (coefficients S))
    (u : Coeff hn F) (hu : coeffPair u u = 1) (hp : ∀ x, coeffPair (E.linear x) u = 0) :
    ∃ T : AlgebraEmbedding (double A) (coefficients S), ∀ x y,
      T.linear (x, y) = E.linear x + coeffMul S (E.linear y) u := by
  let V := Coeff hn F
  let d : ℝ := 2 * inner ℝ (F.p (first hn)) (F.p (first hn))
  let q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := d⁻¹ • innerₗ V
  let e : V := baseUnit U
  let c : V → V := coeffConj U
  let f : K →ₗ[ℝ] V := E.linear
  obtain ⟨m, hm⟩ := H.bilinear
  let R : V →ₗ[ℝ] V →ₗ[ℝ] V := m.flip
  have hR (x a : V) : R x a = coeffMul S a x := hm a x
  have hq (x y : V) : q x y = coeffPair x y := by
    change d⁻¹ * inner ℝ (x : J) (y : J) = inner ℝ (x : J) (y : J) / d
    rw [div_eq_mul_inv, mul_comm]
  have hd : d ≠ 0 := by
    intro hz
    change inner ℝ (u : J) (u : J) / d = 1 at hu
    simp [hz] at hu
  have hqzero {a : V} (h : q a a = 0) : a = 0 := by
    change d⁻¹ * inner ℝ a a = 0 at h
    exact inner_self_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (inv_ne_zero hd))
  have hqext {a b : V} (hab : ∀ z, q z a = q z b) : a = b := by
    apply sub_eq_zero.mp
    apply hqzero
    rw [map_sub (q (a - b)), hab, sub_self]
  have hsymm (x y : V) : q x y = q y x := by
    rw [hq, hq, coeffPair, coeffPair, real_inner_comm (x : J) (y : J)]
  have hqe : q e e = 1 := (hq e e).trans H.oneNorm
  have hqu : q u u = 1 := (hq u u).trans hu
  have hRe (a : V) : R e a = a := (hR e a).trans (H.unit a).2
  have hRe' (a : V) : R a e = a := (hR a e).trans (H.unit a).1
  have hc (a : V) : c a = (2 * q a e) • e - a := by
    rw [hq]
    exact H.conj a
  have hcc (a : V) : c (c a) = a := by
    have hce : q (c a) e = q a e := by
      simp only [hc, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_eq_mul, hqe, mul_one, two_mul, add_sub_cancel_right]
    rw [hc (c a), hce, hc a, sub_sub_cancel]
  have himag (a : V) (ha : q a e = 0) : c a = -a := by
    simp only [hc, ha, mul_zero, zero_smul, zero_sub]
  -- Polarize norm composition in each argument, then specialize to the unit.
  have hnorm (x a : V) : q (R x a) (R x a) = q x x * q a a := by
    simp only [hR, hq]
    rw [mul_comm]
    exact H.compose a x
  have hsim (x a b : V) : q (R x a) (R x b) = q x x * q a b := by
    have h := hnorm x (a + b)
    simp only [map_add, LinearMap.add_apply, hsymm (R x b) (R x a), hsymm b a] at h
    linarith only [h, hnorm x a, hnorm x b]
  have hcross (x y a b : V) :
      q (R x a) (R y b) + q (R y a) (R x b) = (2 * q x y) * q a b := by
    have h := hsim (x + y) a b
    simp only [map_add, LinearMap.add_apply, hsymm y x] at h
    linarith only [h, hsim x a b, hsim y a b]
  have hadj (x a b : V) : q (R x a) b = q a (R (c x) b) := by
    have h := hcross x e a b
    simp only [hRe] at h
    simp only [hc, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      hRe, smul_eq_mul]
    linarith only [h]
  have hrCross (x y a : V) :
      R (c x) (R y a) + R (c y) (R x a) = (2 * q x y) • a := by
    apply hqext
    intro b
    simpa only [map_add, map_smul, smul_eq_mul, ← hadj] using hcross x y b a
  have hrOrth (x y a : V) (hxy : q x y = 0) (hy : c y = -y) :
      R (c x) (R y a) = R y (R x a) := by
    have h := hrCross x y a
    rwa [hxy, mul_zero, zero_smul, hy, map_neg, LinearMap.neg_apply, ← sub_eq_add_neg,
      sub_eq_zero] at h
  let g : K →ₗ[ℝ] V := (R u).comp f
  have hf1 : f A.one = e := E.one
  have hfc (a : K) : c (f a) = f (A.star a) := (E.star a).symm
  have hfm (a b : K) : R (f b) (f a) = f (A.mul a b) :=
    (hR (f b) (f a)).trans (E.mul a b).symm
  have hperp (a : K) : q (f a) u = 0 := (hq (f a) u).trans (hp a)
  have hcu : c u = -u := by
    apply himag
    rw [← hf1, hsymm]
    exact hperp A.one
  have hgu (a : K) : q (g a) e = 0 := by
    change q (R u (f a)) e = 0
    rw [hadj, hcu, map_neg, LinearMap.neg_apply, hRe', map_neg, hperp, neg_zero]
  have hcg (a : K) : c (g a) = -g a := himag _ (hgu a)
  have hbar (a b : K) : R (c (f b)) (g a) = g (A.mul a b) := by
    simpa only [g, LinearMap.comp_apply, hfm] using hrOrth (f b) u (f a) (hperp b) hcu
  -- A product by u on the right is perpendicular to the original image.
  have horth (a b : K) : q (g a) (f b) = 0 := by
    simpa only [hbar, hgu, hcc, hRe'] using (hadj (c (f b)) (g a) e).symm
  have hLeft (a b : K) : R (g b) (f a) = g (A.mul b a) := by
    have h := hrOrth (f a) (g b) e ((hsymm _ _).trans (horth b a)) (hcg b)
    simpa only [hRe', hbar] using h.symm
  have hRight (a b : K) : R (f b) (g a) = g (A.mul a (A.star b)) := by
    simpa only [← hfc b, hcc] using hbar a (A.star b)
  have hRuInj : Function.Injective (R u) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    apply hqzero
    simpa only [ha, map_zero, LinearMap.zero_apply, hqu, one_mul] using (hnorm u a).symm
  -- Right multiplication by u is an isometry; in finite dimension its adjoint is its inverse.
  have huu (a : V) : R u (R u a) = -a := by
    have hinv : R u (R (c u) a) = a := by
      apply hqext
      intro z
      obtain ⟨b, rfl⟩ := LinearMap.surjective_of_injective hRuInj z
      rw [hsim, hqu, one_mul, ← hadj]
    rwa [hcu, map_neg, LinearMap.neg_apply, map_neg, neg_eq_iff_eq_neg] at hinv
  have hug (b : K) : R (g b) u = -c (f b) := by
    have hqg : q (g b) u = q (f b) e := by
      simpa only [hRe', hqu, one_mul, g, LinearMap.comp_apply] using hsim u (f b) e
    have h := hrCross u (g b) e
    have hbb : R u (g b) = -f b := huu (f b)
    simp only [hRe', hcu, hcg, map_neg, LinearMap.neg_apply, hbb,
      hsymm u (g b), hqg] at h
    rw [hc, ← h]
    abel
  have hPure (a b : K) : R (g b) (g a) = -f (A.mul (A.star b) a) := by
    have hab : q (c (f a)) (g b) = 0 := by rw [hfc, hsymm, horth]
    have h := hrOrth (c (f a)) (g b) u hab (hcg b)
    have hua : R (c (f a)) u = g a := by
      simpa only [hRe', g, LinearMap.comp_apply] using hrOrth (f a) u e (hperp a) hcu
    rw [hcc, hug, hua, map_neg, hfc, hfm] at h
    exact h.symm
  -- The two orthogonal summands define the embedding on the doubled algebra.
  refine ⟨⟨f.coprod g, ?_, ?_, ?_, ?_⟩, ?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨a, b⟩ hab
    change f a + g b = 0 at hab
    have hfa : f a = 0 := by
      apply hqzero
      have h := congrArg (q (f a)) hab
      simpa only [map_add, hsymm (f a) (g b), horth, add_zero, map_zero] using h
    have hgb : g b = 0 := by simpa only [hfa, zero_add] using hab
    have hfb : f b = 0 := hRuInj (hgb.trans (map_zero (R u)).symm)
    exact Prod.ext (E.injective (hfa.trans (map_zero f).symm))
      (E.injective (hfb.trans (map_zero f).symm))
  · rintro ⟨a, b⟩ ⟨s, t⟩
    change f (A.mul a s - A.mul (A.star t) b) + g (A.mul t a + A.mul b (A.star s)) =
      coeffMul S (f a + g b) (f s + g t)
    rw [← hR]
    simp only [map_add, map_sub, LinearMap.add_apply, hfm, hLeft, hRight, hPure]
    abel
  · rintro ⟨a, b⟩
    change f (A.star a) + g (-b) = c (f a + g b)
    rw [hc (f a + g b), map_add, LinearMap.add_apply, hgu, add_zero, map_neg,
      ← hfc a, hc (f a)]
    abel
  · change f A.one + g 0 = e
    rw [hf1, map_zero, add_zero]
  · intro a b
    exact congrArg (f a + ·) (hR u (f b))

theorem double_mixed {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} {U : Spokes hn F}
    (S : Slots U) (H : NormComposition (coefficients S) coeffPair)
    {K : Type} [AddCommGroup K] [Module ℝ K] {A : ScalarAlgebra K}
    (E : AlgebraEmbedding A (coefficients S))
    (u : Coeff hn F) (hu : coeffPair u u = 1) (hp : ∀ x, coeffPair (E.linear x) u = 0)
    (x y : K) :
    coeffMul S (E.linear x) (coeffMul S (E.linear y) u) =
      coeffMul S (E.linear (A.mul y x)) u ∧
    coeffMul S (coeffMul S (E.linear x) u) (E.linear y) =
      coeffMul S (E.linear (A.mul x (A.star y))) u := by
  let V := Coeff hn F
  let q : V → V → ℝ := coeffPair
  let e : V := baseUnit U
  let c : V → V := coeffConj U
  let D : ℝ := 2 * inner ℝ (F.p (first hn)) (F.p (first hn))
  obtain ⟨m, hm⟩ := H.bilinear
  change ∀ a b, m a b = coeffMul S a b at hm
  have hunit (a : V) : m e a = a ∧ m a e = a := by
    simpa only [hm, coefficients] using H.unit a
  have hcomp (a b : V) : q (m a b) (m a b) = q a a * q b b := by
    simpa only [hm, coefficients] using H.compose a b
  have hc (a : V) : c a = (2 * q a e) • e - a := rfl
  have q_def (a b : V) : q a b = inner ℝ a b / D := rfl
  have hD : D ≠ 0 := by
    have hone : q e e = 1 := H.oneNorm
    intro hz
    rw [q_def, hz, div_zero] at hone
    exact zero_ne_one hone
  have qext {a b : V} (h : ∀ z : V, q a z = q b z) : a = b :=
    ext_inner_right ℝ (fun z => (div_left_inj' hD).mp (h z))
  have qsym (a b : V) : q a b = q b a := by
    simp only [q_def, real_inner_comm a b]
  have qadd (a b z : V) : q (a + b) z = q a z + q b z := by
    simp only [q_def, inner_add_left, add_div]
  have qadd' (a b z : V) : q a (b + z) = q a b + q a z := by
    simp only [q_def, inner_add_right, add_div]
  have qsub (a b z : V) : q (a - b) z = q a z - q b z := by
    simp only [q_def, inner_sub_left, sub_div]
  have qsmul (r : ℝ) (a z : V) : q (r • a) z = r * q a z := by
    simp only [q_def, real_inner_smul_left, mul_div_assoc]
  -- Polarize the composition law in the two inputs successively.
  have polarLeft (a b d : V) : q (m a d) (m b d) = q a b * q d d := by
    have h := hcomp (a + b) d
    simp only [map_add, LinearMap.add_apply, qadd, qadd', qsym (m b d) (m a d), qsym b a] at h
    linear_combination (1 / 2 : ℝ) * (h - hcomp a d - hcomp b d)
  have polar (a b z d : V) :
      q (m a b) (m z d) + q (m a d) (m z b) = 2 * q a z * q b d := by
    have h := polarLeft a z (b + d)
    simp only [map_add, qadd, qadd', qsym d b] at h
    linear_combination h - polarLeft a z b - polarLeft a z d
  have hL (a b z : V) : q (m a b) z + q (m a z) b = 2 * q a e * q b z := by
    simpa only [(hunit z).1, (hunit b).1] using polar a b e z
  have hR (a b z : V) : q (m a b) z + q (m z b) a = 2 * q b e * q a z := by
    simpa only [(hunit z).2, (hunit a).2, qsym a (m z b), mul_right_comm (2 : ℝ)]
      using polar a b z e
  have hRstar (a b z : V) : q (m a b) z = q (m z (c b)) a := by
    rw [hc b, map_sub, map_smul, (hunit z).2, qsub, qsmul, qsym z a]
    linarith only [hR a b z]
  have hEone : E.linear A.one = e := E.one
  have hEmul (a b : K) : E.linear (A.mul a b) = m (E.linear a) (E.linear b) := by
    rw [hm]
    exact E.mul a b
  have hEstar (a : K) : E.linear (A.star a) = c (E.linear a) := E.star a
  have hpq (a : K) : q (E.linear a) u = 0 := hp a
  have hue : q u e = 0 := by
    rw [qsym u e, ← hEone, hpq]
  -- Right multiplication by u preserves q, so it is onto in finite dimension.
  have hiso (a z : V) : q (m a u) (m z u) = q a z := by
    rw [polarLeft, (show q u u = 1 from hu), mul_one]
  have hsurj : Function.Surjective (fun z : V => m z u) := by
    change Function.Surjective (m.flip u)
    apply LinearMap.surjective_of_injective
    intro a b hab
    change m a u = m b u at hab
    apply qext
    intro z
    rw [← hiso a z, ← hiso b z, hab]
  -- Test the right mixed identity against vectors of the form z u.
  have hright (a b : V) (hb : q b u = 0) : m (m a u) b = m (m a (c b)) u := by
    apply qext
    intro w
    obtain ⟨z, rfl⟩ := hsurj w
    have h := polar (m a u) b z u
    rw [hb, mul_zero] at h
    have hr := hR (m a u) u (m z b)
    rw [hue, mul_zero, zero_mul, hiso] at hr
    rw [hiso, ← hRstar z b a]
    linarith only [h, hr]
  -- Products by u stay perpendicular to the embedded algebra.
  have hperp (a b : K) : q (m (E.linear a) u) (E.linear b) = 0 := by
    have h := hL (E.linear a) u (E.linear b)
    rwa [← hEmul, hpq, qsym u (E.linear b), hpq, mul_zero, add_zero] at h
  have hswap (a b : K) (w : V) :
      q (m (E.linear a) (m (E.linear b) u)) w = q (m w (E.linear a)) (m (E.linear b) u) := by
    have hl := hL w (E.linear a) (m (E.linear b) u)
    have hr := hR (E.linear a) (m (E.linear b) u) w
    rw [qsym (E.linear a), hperp, mul_zero] at hl
    rw [← hEone, hperp, mul_zero, zero_mul] at hr
    linarith only [hl, hr]
  simp only [← hm, hEmul, hEstar]
  refine ⟨?_, hright _ _ (hpq y)⟩
  apply qext
  intro w
  obtain ⟨z, rfl⟩ := hsurj w
  rw [hswap, hright z _ (hpq x), hiso, ← hRstar (E.linear y) (E.linear x) z, hiso]

theorem double_pure {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} {U : Spokes hn F}
    (S : Slots U) (H : NormComposition (coefficients S) coeffPair)
    {K : Type} [AddCommGroup K] [Module ℝ K] {A : ScalarAlgebra K}
    (E : AlgebraEmbedding A (coefficients S))
    (u : Coeff hn F) (hu : coeffPair u u = 1) (hp : ∀ x, coeffPair (E.linear x) u = 0)
    (x y : K) :
    coeffMul S (coeffMul S (E.linear x) u) (coeffMul S (E.linear y) u) =
      -(E.linear (A.mul (A.star y) x)) := by
  let C := Coeff hn F
  let e : C := (coefficients S).one
  let s : C → C := (coefficients S).star
  let d := 2 * inner ℝ (F.p (first hn)) (F.p (first hn))
  let q : C →ₗ[ℝ] C →ₗ[ℝ] ℝ := d⁻¹ • innerₗ C
  have hq (a b : C) : q a b = coeffPair a b := by
    change d⁻¹ * inner ℝ (a : J) (b : J) = inner ℝ (a : J) (b : J) / d
    rw [div_eq_mul_inv, mul_comm]
  have hsymm (a b : C) : q a b = q b a := by
    change d⁻¹ * inner ℝ a b = d⁻¹ * inner ℝ b a
    rw [real_inner_comm b a]
  have hd : d ≠ 0 := by
    intro h
    have hn' : coeffPair e e = 1 := H.oneNorm
    change inner ℝ (e : J) (e : J) / d = 1 at hn'
    simp [h] at hn'
  have hsep (v w : C) (h : ∀ z : C, q v z = q w z) : v = w := by
    apply ext_inner_right ℝ
    intro z
    exact mul_left_cancel₀ (inv_ne_zero hd) (h z)
  obtain ⟨m, hm⟩ := H.bilinear
  have hunit (v : C) : m e v = v ∧ m v e = v := by
    simpa only [hm] using H.unit v
  have hs (a : C) : s a = (2 * q a e) • e - a := by
    simpa only [hq] using H.conj a
  have hnorm (v a : C) : q (m v a) (m v a) = q v v * q a a := by
    simpa only [hm, hq] using H.compose v a
  -- Polarize norm composition in the two arguments of multiplication.
  have hright (v w a : C) : q (m v a) (m w a) = q v w * q a a := by
    have h := hnorm (v + w) a
    simp only [map_add, LinearMap.add_apply, hsymm w v, hsymm (m w a) (m v a),
      hnorm v a, hnorm w a, add_mul] at h
    linarith only [h]
  have hcross (v w a b : C) :
      q (m v a) (m w b) + q (m v b) (m w a) = 2 * q a b * q v w := by
    have h := hright v w (a + b)
    simp only [map_add, LinearMap.add_apply, hsymm b a, hright v w a, hright v w b,
      mul_add] at h
    linarith only [h]
  -- Transfer the polarized identity to the adjoints of the right multiplications.
  let R : C →ₗ[ℝ] C →ₗ[ℝ] C := m.flip
  have hcross_adj (v a b : C) :
      (R b).adjoint (m v a) + (R a).adjoint (m v b) = (2 * q a b) • v := by
    apply hsep
    intro w
    have hmove (a z : C) : q ((R a).adjoint z) w = q z (m w a) :=
      congrArg (d⁻¹ * ·) ((R a).adjoint_inner_left w z)
    simpa only [LinearMap.map_add₂, LinearMap.map_smul₂, hmove, smul_eq_mul] using
      hcross v w a b
  have hre : R e = LinearMap.id := LinearMap.ext fun v => (hunit v).2
  have hstar_adj (a z : C) : (R a).adjoint z = m z (s a) := by
    have h := hcross_adj z a e
    rw [hre, LinearMap.adjoint_id, LinearMap.id_apply, (hunit z).2] at h
    rw [hs, map_sub, map_smul, (hunit z).2]
    exact eq_sub_of_add_eq' h
  have hprod (v a b : C) :
      m (m v a) (s b) + m (m v b) (s a) = (2 * q a b) • v := by
    simpa only [hstar_adj] using hcross_adj v a b
  have he : E.linear A.one = e := E.one
  have hperp (z : K) : q (E.linear z) u = 0 := (hq _ _).trans (hp z)
  have hmul (z w : K) : m (E.linear z) (E.linear w) = E.linear (A.mul z w) :=
    (hm _ _).trans (E.mul z w).symm
  have hs0 {v : C} (h : q v e = 0) : s v = -v := by
    rw [hs, h, mul_zero, zero_smul, zero_sub]
  have hsu : s u = -u := hs0 (by rw [hsymm u e, ← he]; exact hperp A.one)
  have hu' : q u u = 1 := (hq _ _).trans hu
  have huu (v : C) : m (m v u) u = -v := by
    have h := hprod v u u
    rw [hsu, map_neg, ← two_smul ℝ, hu', mul_one] at h
    exact neg_eq_iff_eq_neg.mp ((smul_right_inj (by norm_num : (2 : ℝ) ≠ 0)).mp h)
  let a : C := E.linear x
  let b : C := E.linear y
  let bu : C := m b u
  have hbu (z : K) : q bu (E.linear z) = 0 := by
    simpa only [bu, b, (hunit (E.linear z)).1, (hunit u).1, hmul, hperp,
      hsymm u (E.linear z), mul_zero, zero_mul, add_zero] using hcross b e u (E.linear z)
  have hsbu : s bu = -bu := hs0 (by rw [← he]; exact hbu A.one)
  have hbu_u : q bu u = q b e := by
    simpa only [bu, (hunit u).1, hu', mul_one] using hright b e u
  -- Orthogonality lets us compare the identities with right factors (a, bu) and (a, u).
  have hmix : m a bu = m (m b a) u := by
    have h₁ := hprod e a bu
    rw [(hunit a).1, (hunit bu).1, hsbu, map_neg, hsymm a bu,
      show q bu a = 0 from hbu x, mul_zero, zero_smul, neg_add_eq_sub, sub_eq_zero] at h₁
    have h₂ := hprod b a u
    rw [hsu, map_neg, show q a u = 0 from hperp x, mul_zero, zero_smul,
      neg_add_eq_sub, sub_eq_zero] at h₂
    exact h₁.symm.trans h₂
  have hpure := hprod a bu u
  rw [hsu, hsbu, map_neg, map_neg, hmix, huu, neg_neg, hbu_u, ← sub_eq_add_neg] at hpure
  change (coefficients S).mul ((coefficients S).mul a u) ((coefficients S).mul b u) = _
  simp only [← hm, ← hmul (A.star y) x, E.star y]
  change m (m a u) bu = -(m (s b) a)
  rw [hs b, LinearMap.map_sub₂, LinearMap.map_smul₂, (hunit a).1, neg_sub]
  exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hpure).symm

theorem double_real {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} {U : Spokes hn F}
    (S : Slots U) (E : AlgebraEmbedding (double realAlg) (coefficients S)) :
    Nonempty (AlgebraEmbedding complexAlg (coefficients S)) := by
  let e := Complex.equivRealProdLm
  let f := E.linear.comp e.toLinearMap
  refine ⟨{ linear := f
            injective := ?_
            mul := ?_
            star := fun z => E.star (e z)
            one := E.one }⟩
  · -- Recover the coordinates by a continuous linear left inverse.
    let g := e.symm.toLinearMap.comp E.linear.leftInverse
    have h : Function.LeftInverse g f :=
      Function.LeftInverse.comp
        (LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr E.injective))
        e.symm_apply_apply
    exact (h.isEmbedding g.continuous_of_finiteDimensional f.continuous_of_finiteDimensional).injective
  · intro z w
    change E.linear (e (z * w)) = (coefficients S).mul (E.linear (e z)) (E.linear (e w))
    rw [← E.mul]
    apply congrArg E.linear
    change ((z * w).re, (z * w).im) =
      (z.re * w.re - w.im * z.im, w.im * z.re + z.im * w.re)
    simp only [Complex.mul_re, Complex.mul_im, mul_comm w.im]

theorem four_vertex_identity {n : ℕ} (F : JordanFrame J n)
    {i j k l : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (x : frameBlockRaw F i j) (y : frameBlockRaw F j k) (z : frameBlockRaw F k l) :
    ((x : J) * y) * z = (x : J) * ((y : J) * z) := by
  obtain ⟨hxi, hxj⟩ := (mem_frameBlockRaw_off hij).mp x.property
  obtain ⟨hzk, hzl⟩ := (mem_frameBlockRaw_off hkl).mp z.property
  -- The disjoint blocks belong to the one and zero Peirce spaces of e, respectively.
  let e := F.p i + F.p j
  have he : Idempotent e :=
    add_idem_of_orthogonal (F.orthIdem.idem i) (F.orthIdem.idem j) (F.orthIdem.orth i j hij)
  have hx : e * (x : J) = (x : J) := by
    simp only [e, add_mul, hxi, hxj]
    module
  have hz : e * (z : J) = 0 := by
    simp only [e, add_mul, frame_mul_eq_zero_of_eigen_half F hkl hik hil hzk hzl,
      frame_mul_eq_zero_of_eigen_half F hkl hjk hjl hzk hzl, add_zero]
  -- An idempotent orthogonal to b has multiplication commuting with that of b.
  have idem_comm (a b d : J) (ha : a * a = a) (hab : a * b = 0) :
      a * (b * d) = b * (a * d) := by
    have hba : b * a = 0 := (EuclideanJordanAlgebra.mul_comm b a).trans hab
    have hplus := EuclideanJordanAlgebra.jordan (a + b) d
    have hminus := EuclideanJordanAlgebra.jordan (a - b) d
    simp only [add_mul, mul_add, sub_mul, mul_sub, hab, hba, ha, zero_add, add_zero,
      sub_zero, zero_sub, sub_neg_eq_add] at hplus hminus
    linear_combination (norm := module) (1 / 2 : ℝ) • (hminus - hplus) +
      EuclideanJordanAlgebra.jordan b d
  obtain ⟨m, q, c, hq, horth, hqe, hsum⟩ := peirce_corner_spectral e (x : J) he hx
  have heq (s : Fin m) : e * q s = q s := by
    rw [← hqe, Finset.sum_mul,
      Finset.sum_eq_single_of_mem s (Finset.mem_univ s) (fun t _ hts => horth t s hts)]
    exact hq s
  have ht (s : Fin m) : q s * ((z : J) * (y : J)) = (z : J) * (q s * (y : J)) :=
    idem_comm (q s) (z : J) (y : J) (hq s) (eigen_one_mul_zero he (heq s) hz)
  rw [EuclideanJordanAlgebra.mul_comm ((x : J) * (y : J)) (z : J),
    EuclideanJordanAlgebra.mul_comm (y : J) (z : J), hsum]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ht]

theorem matrix_atom_and_slot {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} {U : Spokes hn F}
    (S : Slots U) (H : NormComposition (coefficients S) coeffPair)
    {K : Type} [AddCommGroup K] [Module ℝ K] {A : ScalarAlgebra K}
    (E : AlgebraEmbedding A (coefficients S)) (hE : Function.Surjective E.linear)
    (T : MatrixCoords S E) (i j k : Fin n) (hjk : j < k) (y : K) :
    let v := slot S j k hjk.ne (E.linear y)
    T.map (F.p i * v) = matrixJordan A (T.map (F.p i)) (T.map v) := by
  classical
  intro v
  let M := matrixSlot A j k y
  have hv : v ∈ frameBlockRaw F j k := by
    simpa only [v, slot, dif_pos hjk] using (S.upper j k hjk (E.linear y)).property
  have hprod : F.p i * v = if i = j ∨ i = k then (1/2 : ℝ) • v else 0 := by
    obtain ⟨hj, hk⟩ := (mem_frameBlockRaw_off hjk.ne).mp hv
    by_cases hij : i = j
    · simpa [hij, one_div] using hj
    by_cases hik : i = k
    · simpa [hik, one_div] using hk
    · have hi : F.p i ∈ frameBlockRaw F i i := by
        rw [frameBlockRaw_self_eq_span]
        exact Submodule.mem_span_singleton_self _
      simpa [hij, hik] using frameBlockRaw_mul_disjoint F hij hik hij hik hi hv
  have hvmap : T.map v = M := T.off j k hjk y
  have hmap : T.map (F.p i * v) = if i = j ∨ i = k then (1/2 : ℝ) • M else 0 := by
    rw [hprod]
    split_ifs <;> simp only [map_smul, map_zero, hvmap]
  obtain ⟨m, hm⟩ := H.bilinear
  let e := LinearEquiv.ofBijective E.linear ⟨E.injective, hE⟩
  have hmul (a b : K) : A.mul a b = e.symm (m (E.linear a) (E.linear b)) := by
    rw [hm, ← E.mul]
    exact (e.symm_apply_apply _).symm
  have hzeroL (a : K) : A.mul 0 a = 0 := by rw [hmul]; simp
  have hzeroR (a : K) : A.mul a 0 = 0 := by rw [hmul]; simp
  have honeL (a : K) : A.mul A.one a = a := by
    apply E.injective
    rw [E.mul, E.one]
    exact (H.unit (E.linear a)).1
  have honeR (a : K) : A.mul a A.one = a := by
    apply E.injective
    rw [E.mul, E.one]
    exact (H.unit (E.linear a)).2
  have hleft (p q : Fin n) :
      rawMatMul A.mul (diagEntry A.one i) M p q = if p = i then M p q else 0 := by
    unfold rawMatMul
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun r _ hr => by simp [diagEntry, hr, hzeroL])]
    by_cases hp : p = i <;> simp [diagEntry, hp, hzeroL, honeL]
  have hright (p q : Fin n) :
      rawMatMul A.mul M (diagEntry A.one i) p q = if q = i then M p q else 0 := by
    unfold rawMatMul
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun r _ hr => by simp [diagEntry, hr, hzeroR])]
    by_cases hq : q = i <;> simp [diagEntry, hq, hzeroR, honeR]
  have hentry (p q : Fin n) (z : K) (hpq : p ≠ q) :
      (if i = p ∨ i = q then (1/2 : ℝ) • z else 0) =
        (1/2 : ℝ) • ((if p = i then z else 0) + (if q = i then z else 0)) := by
    by_cases hp : p = i
    · subst i
      simp [hpq.symm]
    by_cases hq : q = i
    · subst i
      simp [hp]
    simp [hp, Ne.symm hp, hq, Ne.symm hq]
  rw [hmap, T.diag, hvmap]
  ext p q
  simp only [matrixJordan, Matrix.ite_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.zero_apply, hleft, hright]
  by_cases hpq : p = j ∧ q = k
  · simpa only [hpq.1, hpq.2] using hentry j k (M j k) hjk.ne
  by_cases hqp : p = k ∧ q = j
  · simpa only [hqp.1, hqp.2, or_comm] using hentry k j (M k j) hjk.ne.symm
  have hM : M p q = 0 := by simp only [M, matrixSlot, hpq, hqp, if_false]
  simp [hM]

theorem matrix_injective {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} {U : Spokes hn F}
    (S : Slots U) (H : NormComposition (coefficients S) coeffPair)
    {K : Type} [AddCommGroup K] [Module ℝ K] {A : ScalarAlgebra K}
    (E : AlgebraEmbedding A (coefficients S)) (hE : Function.Surjective E.linear)
    (T : MatrixCoords S E) :
    Function.Injective T.map := by
  classical
  let c : K →ₗ[ℝ] ℝ :=
    { toFun := fun x => coeffPair (E.linear x) (baseUnit U)
      map_add' := by
        intro x y
        simp [coeffPair, inner_add_left, add_div]
      map_smul' := by
        intro r x
        simp [coeffPair, real_inner_smul_left, mul_div_assoc] }
  have hc : c A.one = 1 := by
    change coeffPair (E.linear A.one) (baseUnit U) = 1
    rw [E.one]
    exact H.oneNorm
  let P := {ij : Fin n × Fin n // ij.1 < ij.2}
  let f (p : P) : K →ₗ[ℝ] J :=
    (frameBlockRaw F p.1.1 p.1.2).subtype.comp ((S.upper p.1.1 p.1.2 p.2).toLinearMap.comp E.linear)
  have hf (p : P) (x : K) : f p x = slot S p.1.1 p.1.2 p.2.ne (E.linear x) := by
    simp [slot, p.2, f]
  let R : Matrix (Fin n) (Fin n) K →ₗ[ℝ] J :=
    (∑ i, ((LinearMap.toSpanSingleton ℝ J (F.p i)).comp c).comp (Matrix.entryLinearMap ℝ K i i)) +
      ∑ p : P, (f p).comp (Matrix.entryLinearMap ℝ K p.1.1 p.1.2)
  have hR (m : Matrix (Fin n) (Fin n) K) :
      R m = (∑ i, c (m i i) • F.p i) + ∑ p : P, f p (m p.1.1 p.1.2) := by
    simp only [R, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      Matrix.entryLinearMap_apply, LinearMap.toSpanSingleton_apply]
  have recDiag (i : Fin n) : R (diagEntry A.one i) = F.p i := by
    have hu (p : P) : diagEntry A.one i p.1.1 p.1.2 = 0 :=
      if_neg (fun h => p.2.ne (h.1.trans h.2.symm))
    rw [hR, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp only [hu, map_zero, Finset.sum_const_zero, add_zero]
      simp [diagEntry, hc]
    · intro j _ hne
      simp [diagEntry, hne]
  have recOff (p : P) (x : K) : R (matrixSlot A p.1.1 p.1.2 x) = f p x := by
    have hd (i : Fin n) : matrixSlot A p.1.1 p.1.2 x i i = 0 := by
      have h₁ : ¬(i = p.1.1 ∧ i = p.1.2) := fun h => p.2.ne (h.1.symm.trans h.2)
      have h₂ : ¬(i = p.1.2 ∧ i = p.1.1) := fun h => h₁ ⟨h.2, h.1⟩
      simp [matrixSlot, h₁, h₂]
    rw [hR, Finset.sum_eq_single_of_mem p (Finset.mem_univ p)]
    · simp only [hd, map_zero, zero_smul, Finset.sum_const_zero, zero_add]
      simp [matrixSlot]
    · intro q _ hqp
      have h₁ : ¬(q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) :=
        fun h => hqp (Subtype.ext (Prod.ext h.1 h.2))
      have h₂ : ¬(q.1.1 = p.1.2 ∧ q.1.2 = p.1.1) := by
        rintro ⟨h₁, h₂⟩
        have h := q.2
        rw [h₁, h₂] at h
        exact (not_lt_of_gt p.2) h
      simp [matrixSlot, h₁, h₂]
  have hRT : R.comp T.map = LinearMap.id := by
    apply LinearMap.ext_on (frame_peirce_span F)
    intro v hv
    change R (T.map v) = v
    rcases hv with ⟨i, rfl⟩ | ⟨i, j, hij, hv⟩
    · rw [T.diag, recDiag]
    · have lift (a b : Fin n) (hab : a < b) (hv' : v ∈ frameBlockRaw F a b) :
          R (T.map v) = v := by
        let p : P := ⟨(a, b), hab⟩
        obtain ⟨x, hx⟩ := hE ((S.upper a b hab).symm ⟨v, hv'⟩)
        have hfv : f p x = v := by
          change (S.upper a b hab (E.linear x) : J) = v
          rw [hx, LinearEquiv.apply_symm_apply]
        calc
          R (T.map v) = R (matrixSlot A a b x) := by rw [← hfv, hf, T.off a b hab]
          _ = v := (recOff p x).trans hfv
      have hm : v ∈ frameBlockRaw F i j :=
        (mem_frameBlockRaw_off hij).mpr (by simpa [Block, one_div] using hv)
      rcases lt_or_gt_of_ne hij with h | h
      · exact lift i j h hm
      · exact lift j i h (by rwa [frameBlockRaw_comm F j i])
  have hleft : Function.LeftInverse R T.map := fun x => LinearMap.congr_fun hRT x
  exact hleft.injective

theorem matrix_range {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} {U : Spokes hn F}
    (S : Slots U) (H : NormComposition (coefficients S) coeffPair)
    {K : Type} [AddCommGroup K] [Module ℝ K] {A : ScalarAlgebra K}
    (E : AlgebraEmbedding A (coefficients S)) (hE : Function.Surjective E.linear)
    (T : MatrixCoords S E) (a : Matrix (Fin n) (Fin n) K) :
    (∃ x, T.map x = a) ↔ hermitian A a := by
  classical
  -- Pull back the normalized pairing with the coefficient unit.
  let d : ℝ := 2 * inner ℝ (F.p (first hn)) (F.p (first hn))
  let r : K →ₗ[ℝ] ℝ := (d⁻¹ • innerₗ _ (baseUnit U)).comp E.linear
  have hr (x : K) : r x = coeffPair (E.linear x) (baseUnit U) := by
    change d⁻¹ * inner ℝ (baseUnit U : J) (E.linear x : J) =
      inner ℝ (E.linear x : J) (baseUnit U : J) / d
    rw [real_inner_comm (baseUnit U : J), div_eq_inv_mul]
  let σ : K →ₗ[ℝ] K := ((2 : ℝ) • r).smulRight A.one - LinearMap.id
  have hσ (x : K) : σ x = (2 * r x) • A.one - x := rfl
  have star_eq (x : K) : A.star x = σ x := by
    apply E.injective
    rw [E.star, hσ, map_sub, map_smul, E.one, hr]
    exact H.conj (E.linear x)
  have hr_one : r A.one = 1 := by
    rw [hr, E.one]
    exact H.oneNorm
  have star_one : A.star A.one = A.one := by
    rw [star_eq, hσ, hr_one, mul_one, two_smul, add_sub_cancel_right]
  have r_star (x : K) : r (A.star x) = r x := by
    rw [star_eq, hσ, map_sub, map_smul, hr_one, smul_eq_mul, mul_one, two_mul, add_sub_cancel_right]
  have star_star (x : K) : A.star (A.star x) = x := by
    rw [star_eq (A.star x), hσ, r_star, star_eq x, hσ, sub_sub_cancel]
  have diag_scalar (x : K) (hx : A.star x = x) : r x • A.one = x := by
    apply (smul_right_inj (two_ne_zero : (2 : ℝ) ≠ 0)).mp
    rwa [smul_smul, two_smul ℝ x, ← sub_eq_iff_eq_add, ← hσ, ← star_eq]
  constructor
  · rintro ⟨x, rfl⟩
    have star_zero : A.star 0 = 0 := by rw [star_eq, map_zero]
    have hdiag (i : Fin n) : hermitian A (diagEntry A.one i) := by
      intro p q
      simp only [diagEntry, apply_ite A.star, star_one, star_zero, and_comm]
    have hslot (i j : Fin n) (hij : i ≠ j) (v : K) :
        hermitian A (matrixSlot A i j v) := by
      intro p q
      by_cases h₁ : p = i ∧ q = j
      · simp [matrixSlot, h₁, hij, star_star]
      · by_cases h₂ : p = j ∧ q = i
        · simp [matrixSlot, h₂, hij]
        · have h₁' : ¬ (q = j ∧ p = i) := fun h => h₁ h.symm
          have h₂' : ¬ (q = i ∧ p = j) := fun h => h₂ h.symm
          simp [matrixSlot, h₁, h₂, h₁', h₂', star_zero]
    have hupper (i j : Fin n) (h : i < j) {y : J} (hy : y ∈ frameBlockRaw F i j) :
        hermitian A (T.map y) := by
      obtain ⟨v, hv⟩ := hE ((S.upper i j h).symm ⟨y, hy⟩)
      have heq : slot S i j h.ne (E.linear v) = y := by
        rw [hv, slot, dif_pos h, LinearEquiv.apply_symm_apply]
      rw [← heq, T.off i j h]
      exact hslot i j h.ne v
    have hx : x ∈ Submodule.span ℝ
        ({y | ∃ i, y = F.p i} ∪ {y | ∃ i j, i ≠ j ∧ y ∈ Block F i j}) := by
      simp only [TwoCopies.frame_peirce_span F, Submodule.mem_top]
    refine Submodule.span_induction (p := fun y _ => hermitian A (T.map y)) ?_ ?_ ?_ ?_ hx
    · intro y hy
      rcases hy with ⟨i, rfl⟩ | ⟨i, j, hij, hy⟩
      · rw [T.diag]
        exact hdiag i
      · have hmem : y ∈ frameBlockRaw F i j :=
          (mem_frameBlockRaw_off hij).mpr (by simpa [Block, one_div] using hy)
        rcases lt_or_gt_of_ne hij with h | h
        · exact hupper i j h hmem
        · exact hupper j i h (by rwa [frameBlockRaw_comm F j i])
    · intro p q
      simpa only [map_zero, Matrix.zero_apply] using star_zero
    · intro y z _ _ hy hz p q
      have hy' := hy p q
      have hz' := hz p q
      simp only [star_eq] at hy' hz'
      simp only [map_add, Matrix.add_apply, star_eq, hy', hz']
    · intro c y _ hy p q
      have hy' := hy p q
      simp only [star_eq] at hy'
      simp only [map_smul, Matrix.smul_apply, star_eq, hy']
  · intro ha
    let diagPart (i : Fin n) : J := r (a i i) • F.p i
    let offPart (ij : Fin n × Fin n) : J :=
      if h : ij.1 < ij.2 then slot S ij.1 ij.2 h.ne (E.linear (a ij.1 ij.2)) else 0
    refine ⟨(∑ i, diagPart i) + ∑ ij, offPart ij, ?_⟩
    ext p q
    have hdi (i : Fin n) : T.map (diagPart i) p q =
        if p = i then (if q = i then a i i else 0) else 0 := by
      simp only [diagPart, map_smul, T.diag, Matrix.smul_apply, diagEntry, smul_ite, smul_zero,
        diag_scalar _ (ha i i), ite_and]
    have hoff (ij : Fin n × Fin n) : T.map (offPart ij) p q =
        (if (p, q) = ij then (if ij.1 < ij.2 then a p q else 0) else 0) +
        (if (q, p) = ij then (if ij.1 < ij.2 then a p q else 0) else 0) := by
      rcases ij with ⟨i, j⟩
      by_cases h : i < j
      · simp only [offPart, dif_pos h, T.off i j h, if_pos h]
        by_cases h₁ : p = i ∧ q = j
        · obtain ⟨hp, hq⟩ := h₁
          subst p q
          simp [matrixSlot, h.ne]
        · by_cases h₂ : q = i ∧ p = j
          · obtain ⟨hq, hp⟩ := h₂
            subst p q
            simp [matrixSlot, h.ne.symm, ha j i]
          · have h₃ : ¬ (p = j ∧ q = i) := fun e => h₂ e.symm
            simp [matrixSlot, Prod.mk.injEq, h₁, h₂, h₃]
      · simp [offPart, h]
    simp only [map_add, map_sum, Matrix.add_apply, Matrix.sum_apply, hdi, hoff,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · simp [hpq, hpq.ne.symm, not_lt_of_gt hpq]
    · simp
    · simp [hqp, hqp.ne, not_lt_of_gt hqp]

theorem matrix_same_slot {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} {U : Spokes hn F}
    (S : Slots U) (H : NormComposition (coefficients S) coeffPair)
    {K : Type} [AddCommGroup K] [Module ℝ K] {A : ScalarAlgebra K}
    (E : AlgebraEmbedding A (coefficients S)) (hE : Function.Surjective E.linear)
    (T : MatrixCoords S E) (i j : Fin n) (h : i < j) (x y : K) :
    let u := slot S i j h.ne (E.linear x)
    let v := slot S i j h.ne (E.linear y)
    T.map (u*v) = matrixJordan A (T.map u) (T.map v) := by
  classical
  have hm {a b : Fin n} (hab : a ≠ b) (z : frameBlockRaw F a b) :
      F.p a * (z : J) = (1/2 : ℝ) • (z : J) ∧
      F.p b * (z : J) = (1/2 : ℝ) • (z : J) := by
    simpa only [one_div] using (mem_frameBlockRaw_off hab).mp z.property
  have hi (a : Fin n) : F.p a * F.p a = F.p a := F.orthIdem.idem a
  have ho {a b : Fin n} (hab : a ≠ b) : F.p a * F.p b = 0 := F.orthIdem.orth a b hab
  have hnorm (a : Fin n) : inner ℝ (F.p a) (F.p a) ≠ 0 :=
    inner_self_ne_zero.mpr (F.primitive a).2.1
  have hden : 2 * inner ℝ (F.p (first hn)) (F.p (first hn)) ≠ 0 :=
    mul_ne_zero (by norm_num) (hnorm (first hn))
  -- In a single block the Jordan identity equates the two diagonal coefficients.
  have sq {a b : Fin n} (hab : a ≠ b) (z : frameBlockRaw F a b) :
      ∃ r : ℝ, (z : J) * z = r • (F.p a + F.p b) := by
    by_cases hz : (z : J) = 0
    · exact ⟨0, by simp [hz]⟩
    have hmem := frameBlockRaw_mul_self_mem_sup F hab z.property z.property
    rw [frameBlockRaw_self_eq_span, frameBlockRaw_self_eq_span] at hmem
    obtain ⟨q, hq, w, hw, hqw⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hq
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hL : F.p a * ((z : J) * z) = s • F.p a := by
      rw [← hqw]
      simp only [mul_add, mul_smul_comm, hi, ho hab, smul_zero, add_zero]
    have hJ := EuclideanJordanAlgebra.jordan (z : J) (F.p a)
    rw [EuclideanJordanAlgebra.mul_comm ((z : J) * z) (F.p a), hL] at hJ
    simp only [mul_smul_comm, ← hqw, add_mul, smul_mul_assoc,
      EuclideanJordanAlgebra.mul_comm (z : J) (F.p a), (hm hab z).1, (hm hab z).2] at hJ
    have hst0 : (s - t) • (z : J) = 0 := by
      linear_combination (norm := module) (4 : ℝ) • hJ
    have hst : s = t := sub_eq_zero.mp ((smul_eq_zero.mp hst0).resolve_right hz)
    exact ⟨s, by rw [← hqw, ← hst, smul_add]⟩
  have measure {a b : Fin n} (hab : a ≠ b) (z : frameBlockRaw F a b) {r : ℝ}
      (hz : (z : J) * z = r • (F.p a + F.p b)) :
      r * inner ℝ (F.p b) (F.p b) = (1/2 : ℝ) * inner ℝ (z : J) (z : J) := by
    have cross : inner ℝ (F.p a) (F.p b) = 0 := calc
      _ = inner ℝ (F.p a * F.p a) (F.p b) := by rw [hi]
      _ = 0 := by rw [EuclideanJordanAlgebra.inner_assoc, ho hab, inner_zero_right]
    calc
      _ = inner ℝ (r • (F.p a + F.p b)) (F.p b) := by
        rw [real_inner_smul_left, inner_add_left, cross, zero_add]
      _ = inner ℝ ((z : J) * z) (F.p b) := by rw [hz]
      _ = _ := by
        rw [EuclideanJordanAlgebra.inner_assoc, EuclideanJordanAlgebra.mul_comm (z : J) (F.p b),
          (hm hab z).2, real_inner_smul_right]
  -- A normalized link preserves the square coefficient, as measured at the unchanged endpoint.
  have pol (u v p : J) :
      v * ((u * u) * p) + (2 : ℝ) • (u * ((u * v) * p)) =
        (u * u) * (v * p) + (2 : ℝ) • ((u * v) * (u * p)) := by
    have hp := EuclideanJordanAlgebra.jordan (u + v) p
    have hm' := EuclideanJordanAlgebra.jordan (u - v) p
    have hv := EuclideanJordanAlgebra.jordan v p
    simp only [add_mul, mul_add, sub_mul, mul_sub, EuclideanJordanAlgebra.mul_comm v u] at hp hm'
    linear_combination (norm := module) (1/2 : ℝ) • hp - (1/2 : ℝ) • hm' - hv
  let flip {a b : Fin n} (z : frameBlockRaw F a b) : frameBlockRaw F b a :=
    ⟨z, by rw [frameBlockRaw_comm F b a]; exact z.property⟩
  let move {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
      (l : frameBlockRaw F a b) (z : frameBlockRaw F b c) : frameBlockRaw F a c :=
    ⟨(2 : ℝ) • ((l : J) * z), (frameBlockRaw F a c).smul_mem 2
      (frameBlockRaw_mul_middle F hab hbc hac l.property z.property)⟩
  have move_sq {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
      (l : frameBlockRaw F a b) (z : frameBlockRaw F b c)
      (hl : (l : J) * l = F.p a + F.p b) {r : ℝ}
      (hz : (z : J) * z = r • (F.p b + F.p c)) :
      (move hab hbc hac l z : J) * (move hab hbc hac l z : J) = r • (F.p a + F.p c) := by
    let w := move hab hbc hac l z
    change (w : J) * w = _
    have habc : F.p a * (z : J) = 0 :=
      frame_mul_eq_zero_of_eigen_half F hbc hab hac
        ((mem_frameBlockRaw_off hbc).mp z.property).1
        ((mem_frameBlockRaw_off hbc).mp z.property).2
    have hcl : (l : J) * F.p c = 0 := by
      rw [EuclideanJordanAlgebra.mul_comm (l : J) (F.p c)]
      exact frame_mul_eq_zero_of_eigen_half F hab hac.symm hbc.symm
        ((mem_frameBlockRaw_off hab).mp l.property).1
        ((mem_frameBlockRaw_off hab).mp l.property).2
    have hlc : ((l : J) * l) * F.p c = 0 := by rw [hl, add_mul, ho hac, ho hbc, add_zero]
    have hlz : ((l : J) * l) * (z : J) = (1/2 : ℝ) • (z : J) := by
      rw [hl, add_mul, habc, (hm hbc z).1, zero_add]
    have hcz : (z : J) * F.p c = (1/2 : ℝ) • (z : J) :=
      (EuclideanJordanAlgebra.mul_comm _ _).trans (hm hbc z).2
    have hcv : ((l : J) * z) * F.p c = (1/2 : ℝ) • ((l : J) * z) :=
      (EuclideanJordanAlgebra.mul_comm _ _).trans (hm hac
        ⟨_, frameBlockRaw_mul_middle F hab hbc hac l.property z.property⟩).2
    have hpol := pol (l : J) (z : J) (F.p c)
    simp only [hlc, hcz, hcl, hcv, mul_zero, zero_add, smul_zero, add_zero, mul_smul_comm, hlz] at hpol
    have hleft : (l : J) * ((l : J) * z) = (1/4 : ℝ) • (z : J) := by
      linear_combination (norm := module) hpol
    have hnrm : inner ℝ (w : J) (w : J) = inner ℝ (z : J) (z : J) := by
      change inner ℝ ((2 : ℝ) • ((l : J) * z)) ((2 : ℝ) • ((l : J) * z)) = _
      rw [real_inner_smul_left, real_inner_smul_right, EuclideanJordanAlgebra.inner_assoc (l : J),
        hleft, real_inner_smul_right]
      ring
    obtain ⟨s, hs⟩ := sq hac w
    have hs' := measure hac w hs
    rw [hnrm, ← measure hbc z hz] at hs'
    have hsr := mul_right_cancel₀ (hnorm c) hs'
    simpa only [hsr] using hs
  have h01 : first hn ≠ second hn := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  have base_sq (z : Coeff hn F) : (z : J) * z =
      coeffPair z z • (F.p (first hn) + F.p (second hn)) := by
    obtain ⟨r, hr⟩ := sq h01 z
    have hmeas := measure h01.symm (flip z) (by simpa only [add_comm] using hr)
    suffices r = coeffPair z z by rw [← this]; exact hr
    unfold coeffPair
    apply (eq_div_iff hden).mpr
    change r * inner ℝ (F.p (first hn)) (F.p (first hn)) = _ * inner ℝ (z : J) (z : J) at hmeas
    linear_combination 2 * hmeas
  have spoke_sq (k : Fin n) (hk : k ≠ first hn) (z : Coeff hn F) :
      ∃ w : frameBlockRaw F (first hn) k, (w : J) = spokeSlot U k hk z ∧
        (w : J) * w = coeffPair z z • (F.p (first hn) + F.p k) := by
    by_cases hkb : k = second hn
    · subst k
      exact ⟨z, by simp [spokeSlot], base_sq z⟩
    let w := move h01.symm hk.symm (Ne.symm hkb) (flip (baseUnit U)) (U.link k hk)
    have hb : (baseUnit U : J) * (baseUnit U : J) = F.p (first hn) + F.p (second hn) :=
      U.square (second hn) h01.symm
    have hw : (w : J) * w = F.p (second hn) + F.p k := by
      simpa only [one_smul] using move_sq h01.symm hk.symm (Ne.symm hkb)
        (flip (baseUnit U)) (U.link k hk) (by simpa only [add_comm] using hb)
        (r := 1) (by rw [one_smul]; exact U.square k hk)
    let out := move hkb h01.symm hk (flip w) (flip z)
    refine ⟨flip out, ?_, ?_⟩
    · simp only [spokeSlot, if_neg hkb]
      change (2 : ℝ) • ((w : J) * (z : J)) = (2 : ℝ) • ((z : J) * (w : J))
      rw [EuclideanJordanAlgebra.mul_comm (w : J) (z : J)]
    · have hs := move_sq hkb h01.symm hk (flip w) (flip z)
          (by simpa only [add_comm] using hw) (by simpa only [add_comm] using base_sq z)
      simpa only [add_comm] using hs
  have slot_sq (z : Coeff hn F) : slot S i j h.ne z * slot S i j h.ne z =
      coeffPair z z • (F.p i + F.p j) := by
    have hj : j ≠ first hn := by intro e; subst j; exact Nat.not_lt_zero _ h
    obtain ⟨w, hwdef, hw⟩ := spoke_sq j hj z
    have hord : slot S i j h.ne z = orderedSlot U i j h z := by
      rw [slot, dif_pos h, S.formula]
    rw [hord, orderedSlot]
    split_ifs with hbase
    · rw [← hwdef, hbase]
      exact hw
    · dsimp only
      rw [← hwdef]
      exact move_sq hbase hj.symm h.ne (flip (U.link i hbase)) w
        (by simpa only [add_comm] using U.square i hbase) hw
  -- Transport the bilinear coefficient product to K using the coordinate equivalence.
  let D : K ≃ₗ[ℝ] Coeff hn F := LinearEquiv.ofBijective E.linear ⟨E.injective, hE⟩
  obtain ⟨m, hmul⟩ := H.bilinear
  let M : K →ₗ[ℝ] K →ₗ[ℝ] K := (m.compl₁₂ E.linear E.linear).compr₂ D.symm.toLinearMap
  have bilin (a b : K) : M a b = A.mul a b := by
    apply D.injective
    change D (D.symm (m (E.linear a) (E.linear b))) = E.linear (A.mul a b)
    rw [D.apply_symm_apply, hmul, E.mul]
  let q (a b : K) : ℝ := coeffPair (E.linear a) (E.linear b)
  have qsym (a b : K) : q a b = q b a := by
    unfold q coeffPair
    rw [real_inner_comm]
  have qaddL (a b c : K) : q (a + b) c = q a c + q b c := by
    simp only [q, coeffPair, map_add, Submodule.coe_add, inner_add_left, add_div]
  have qaddR (a b c : K) : q a (b + c) = q a b + q a c := by
    simp only [q, coeffPair, map_add, Submodule.coe_add, inner_add_right, add_div]
  have qsub (a b c : K) : q (a - b) c = q a c - q b c := by
    simp only [q, coeffPair, map_sub, Submodule.coe_sub, inner_sub_left, sub_div]
  have qsmul (r : ℝ) (a b : K) : q (r • a) b = r * q a b := by
    simp only [q, coeffPair, map_smul, Submodule.coe_smul, real_inner_smul_left, mul_div_assoc]
  have sep (a b : K) (hab : ∀ c, q a c = q b c) : a = b := by
    have hzero : q (a - b) (a - b) = 0 := by rw [qsub, hab, sub_self]
    apply sub_eq_zero.mp
    apply E.injective
    rw [map_zero]
    apply Subtype.ext
    exact inner_self_eq_zero.mp ((div_eq_zero_iff.mp hzero).resolve_right hden)
  have m_unitL (a : K) : M A.one a = a := by
    apply E.injective
    rw [bilin, E.mul, E.one]
    exact (H.unit (E.linear a)).1
  have m_unitR (a : K) : M a A.one = a := by
    apply E.injective
    rw [bilin, E.mul, E.one]
    exact (H.unit (E.linear a)).2
  have m_addL (a b c : K) : M (a + b) c = M a c + M b c := by
    simp only [map_add, LinearMap.add_apply]
  have m_addR (a b c : K) : M a (b + c) = M a b + M a c := map_add (M a) b c
  have normE : q A.one A.one = 1 := by simpa only [q, E.one] using H.oneNorm
  have normM (a b : K) : q (M a b) (M a b) = q a a * q b b := by
    simpa only [q, bilin, E.mul] using H.compose (E.linear a) (E.linear b)
  have star_def (a : K) : A.star a = (2 * q a A.one) • A.one - a := by
    apply E.injective
    simpa only [q, E.star, E.one, map_smul, map_sub] using H.conj (E.linear a)
  have isom (a b c : K) : q (M a b) (M a c) = q a a * q b c := by
    have hbc := normM a (b + c)
    rw [m_addR] at hbc
    simp only [qaddL, qaddR, qsym (M a c) (M a b), qsym c b] at hbc
    linear_combination (1/2 : ℝ) * (hbc - normM a b - normM a c)
  have skew (a b c : K) : q (M a b) c + q b (M a c) = 2 * q a A.one * q b c := by
    have hfull := isom (a + A.one) b c
    simp only [m_addL, m_unitL, qaddL, qaddR, qsym A.one a, normE] at hfull
    linear_combination hfull - isom a b c
  have conj_left (a : K) : M (A.star a) a = q a a • A.one := by
    apply sep
    intro c
    have hp := isom a A.one c
    rw [m_unitR] at hp
    simp only [star_def, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
      m_unitL, qsub, qsmul]
    linear_combination hp - skew a a c
  have conj_right (a : K) : M a (A.star a) = q a a • A.one := by
    rw [← conj_left a]
    simp only [star_def, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
      m_unitL, m_unitR]
  have conj_add (a b : K) : A.star (a + b) = A.star a + A.star b := by
    simp only [star_def, qaddL]
    module
  have mixed_left : A.mul (A.star x) y + A.mul (A.star y) x = (2 * q x y) • A.one := by
    simp only [← bilin]
    have hc := conj_left (x + y)
    simp only [conj_add, m_addL, m_addR, qaddL, qaddR, qsym y x] at hc
    linear_combination (norm := module) hc - conj_left x - conj_left y
  have mixed_right : A.mul x (A.star y) + A.mul y (A.star x) = (2 * q x y) • A.one := by
    simp only [← bilin]
    have hc := conj_right (x + y)
    simp only [conj_add, m_addL, m_addR, qaddL, qaddR, qsym y x] at hc
    linear_combination (norm := module) hc - conj_right x - conj_right y
  have zeroL (a : K) : A.mul 0 a = 0 := by simp [← bilin]
  have zeroR (a : K) : A.mul a 0 = 0 := by simp [← bilin]
  have raw_slot (a b : K) : rawMatMul A.mul (matrixSlot A i j a) (matrixSlot A i j b) =
      diagEntry (A.mul a (A.star b)) i + diagEntry (A.mul (A.star a) b) j := by
    ext p r
    change (∑ k, A.mul (matrixSlot A i j a p k) (matrixSlot A i j b k r)) =
      diagEntry (A.mul a (A.star b)) i p r + diagEntry (A.mul (A.star a) b) j p r
    by_cases hp : p = i
    · subst p
      rw [Finset.sum_eq_single j]
      · by_cases hr : r = i <;> simp [matrixSlot, diagEntry, h.ne, Ne.symm h.ne, hr, zeroR]
      · intro k _ hk
        simp [matrixSlot, h.ne, hk, zeroL]
      · simp
    · by_cases hp' : p = j
      · subst p
        rw [Finset.sum_eq_single i]
        · by_cases hr : r = j <;> simp [matrixSlot, diagEntry, h.ne, Ne.symm h.ne, hr, zeroR]
        · intro k _ hk
          simp [matrixSlot, Ne.symm h.ne, hk, zeroL]
        · simp
      · simp [matrixSlot, diagEntry, hp, hp', zeroL]
  let B : K →ₗ[ℝ] J := (frameBlockRaw F i j).subtype.comp ((S.upper i j h).toLinearMap.comp E.linear)
  have Bdef (z : K) : B z = slot S i j h.ne (E.linear z) := by
    rw [slot, dif_pos h]
    rfl
  have B_sq (z : K) : B z * B z = q z z • (F.p i + F.p j) := by
    rw [Bdef]
    exact slot_sq (E.linear z)
  have B_mul : B x * B y = q x y • (F.p i + F.p j) := by
    have hsum := B_sq (x + y)
    simp only [map_add, add_mul, mul_add, qaddL, qaddR,
      EuclideanJordanAlgebra.mul_comm (B y) (B x), qsym y x] at hsum
    linear_combination (norm := module) (1/2 : ℝ) • (hsum - B_sq x - B_sq y)
  change T.map (slot S i j h.ne (E.linear x) * slot S i j h.ne (E.linear y)) = _
  rw [← Bdef x, ← Bdef y, B_mul, map_smul, map_add, T.diag, T.diag,
      Bdef x, Bdef y, T.off i j h x, T.off i j h y, matrixJordan, raw_slot, raw_slot]
  ext p r
  simp only [Matrix.smul_apply, Matrix.add_apply, diagEntry]
  by_cases hpi : p = i ∧ r = i
  · have hpj : ¬ (p = j ∧ r = j) := fun hpj => h.ne (hpi.1.symm.trans hpj.1)
    simp only [if_pos hpi, if_neg hpj, add_zero, mixed_right]
    module
  · by_cases hpj : p = j ∧ r = j
    · simp only [if_neg hpi, if_pos hpj, zero_add, mixed_left]
      module
    · simp [hpi, hpj]

theorem matrix_unit {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} {U : Spokes hn F}
    (S : Slots U) {K : Type} [AddCommGroup K] [Module ℝ K] {A : ScalarAlgebra K}
    (E : AlgebraEmbedding A (coefficients S)) (T : MatrixCoords S E) (i j : Fin n) :
    T.map 1 i j = if i = j then A.one else 0 := by
  classical
  have hleft : jmulₗ J (∑ k, F.p k) = (LinearMap.id : J →ₗ[ℝ] J) := by
    refine LinearMap.ext_on (TwoCopies.frame_peirce_span F) fun x hx => ?_
    change (∑ k, F.p k) * x = x
    rw [Finset.sum_mul]
    rcases hx with ⟨a, rfl⟩ | ⟨a, b, hab, ha, hb⟩
    · rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _) (fun k _ => F.orthIdem.orth k a)]
      exact F.orthIdem.idem a
    · rw [← Finset.sum_subset (f := fun k => F.p k * x) (Finset.subset_univ {a, b})]
      · rw [Finset.sum_pair hab, ha, hb, ← add_smul]
        norm_num
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        exact frame_mul_eq_zero_of_eigen_half F hab hk.1 hk.2
          (by simpa [one_div] using ha) (by simpa [one_div] using hb)
  have hsum : (∑ k, F.p k) = (1 : J) := by
    have h := LinearMap.congr_fun hleft (1 : J)
    change (∑ k, F.p k) * 1 = (1 : J) at h
    simpa only [EuclideanJordanAlgebra.mul_one'] using h
  rw [← hsum, map_sum, Matrix.sum_apply]
  simp [T.diag, diagEntry, ite_and, Finset.sum_ite_eq, eq_comm]

theorem middle_norm {n : ℕ} (F : JordanFrame J n)
    {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (x : frameBlockRaw F i j) (y : frameBlockRaw F j k) :
    let normSq (c z : J) := inner ℝ z z / (2 * inner ℝ c c)
    normSq (F.p i) ((2 : ℝ) • ((x : J) * y)) =
      normSq (F.p i) x * normSq (F.p j) y := by
  have hc := EuclideanJordanAlgebra.mul_comm (J := J)
  have hx := (mem_frameBlockRaw_off hij).mp x.property
  have hy := (mem_frameBlockRaw_off hjk).mp y.property
  have hz := (mem_frameBlockRaw_off hik).mp
    (frameBlockRaw_mul_middle F hij hjk hik x.property y.property)
  have hxk : F.p k * (x : J) = 0 :=
    frame_mul_eq_zero_of_eigen_half F hij hik.symm hjk.symm hx.1 hx.2
  -- Extract the part of the Jordan identity at a + b that is linear in b.
  have hlin (a b p : J) :
      (2 : ℝ) • (a * ((a * b) * p)) + b * ((a * a) * p) =
        (a * a) * (b * p) + (2 : ℝ) • ((a * b) * (a * p)) := by
    have hp := EuclideanJordanAlgebra.jordan (a + b) p
    have hm := EuclideanJordanAlgebra.jordan (a - b) p
    have hb := EuclideanJordanAlgebra.jordan b p
    simp only [add_mul, mul_add, mul_sub, hc] at hp hm hb ⊢
    linear_combination (norm := module) (1 / 2 : ℝ) • hp - (1 / 2 : ℝ) • hm - hb
  -- The projections of x * x onto the two atoms lie in their Peirce-1 lines.
  have hdiag (l : Fin n) (hl : F.p l * (x : J) = (2 : ℝ)⁻¹ • (x : J)) :
      ∃ a : ℝ, a • F.p l = F.p l * ((x : J) * x) := by
    have h := hlin (x : J) (F.p l) (F.p l)
    simp only [hc (x : J) (F.p l), hl, F.orthIdem.idem l, smul_mul_assoc, mul_smul_comm,
      smul_smul, hc ((x : J) * x) (F.p l)] at h
    have hmem : F.p l * ((x : J) * x) ∈ frameBlockRaw F l l := by
      change _ ∈ eigSub (F.p l) (blockCoef l l) ⊓ eigSub (F.p l) (blockCoef l l)
      rw [inf_idem]
      change F.p l * (F.p l * ((x : J) * x)) = blockCoef l l • (F.p l * ((x : J) * x))
      simp [blockCoef]
      linear_combination (norm := module) h
    rw [frameBlockRaw_self_eq_span] at hmem
    exact Submodule.mem_span_singleton.mp hmem
  obtain ⟨a, ha⟩ := hdiag i hx.1
  obtain ⟨b, hb⟩ := hdiag j hx.2
  have hsq : (x : J) * x = a • F.p i + b • F.p j := by
    have he := add_idem_of_orthogonal (F.orthIdem.idem i) (F.orthIdem.idem j)
      (F.orthIdem.orth i j hij)
    have hex : (F.p i + F.p j) * (x : J) = (x : J) := by
      rw [add_mul, hx.1, hx.2]
      module
    let _ : Mul ↥(peirceOneSub he) := instMulPeirceOneSub he
    let v : peirceOneSub he := ⟨x, hex⟩
    have h := (v * v).property
    change (F.p i + F.p j) * ((x : J) * x) = (x : J) * x at h
    simpa only [add_mul, ← ha, ← hb] using h.symm
  have hbeta : b = inner ℝ (x : J) (x : J) / (2 * inner ℝ (F.p j) (F.p j)) := by
    have h := EuclideanJordanAlgebra.inner_assoc (F.p j) ((x : J) * x) (F.p j)
    rw [← hb, real_inner_smul_left, F.orthIdem.idem j,
      EuclideanJordanAlgebra.inner_assoc (x : J) (x : J), hc (x : J) (F.p j),
      hx.2, real_inner_smul_right] at h
    have hj0 : inner ℝ (F.p j) (F.p j) ≠ 0 := inner_self_ne_zero.mpr (F.primitive j).2.1
    apply (eq_div_iff (mul_ne_zero two_ne_zero hj0)).2
    linear_combination 2 * h
  have hyi : F.p i * (y : J) = 0 :=
    frame_mul_eq_zero_of_eigen_half F hjk hij hik hy.1 hy.2
  have hsy : ((x : J) * x) * (y : J) = (b * (2 : ℝ)⁻¹) • (y : J) := by
    simp only [hsq, add_mul, smul_mul_assoc, hyi, hy.1, smul_zero, zero_add, smul_smul]
  have hsk : F.p k * ((x : J) * x) = 0 := by
    simp only [hsq, mul_add, mul_smul_comm, F.orthIdem.orth k i hik.symm,
      F.orthIdem.orth k j hjk.symm, smul_zero, add_zero]
  have hxxy : (x : J) * ((x : J) * y) = (b / 4) • (y : J) := by
    have h := hlin (x : J) (y : J) (F.p k)
    simp only [hc _ (F.p k), hxk, hy.2, hz.2, hsk, mul_zero, smul_zero, add_zero,
      mul_smul_comm, hsy, smul_smul] at h
    linear_combination (norm := module) h
  dsimp only
  rw [real_inner_smul_left, real_inner_smul_right, EuclideanJordanAlgebra.inner_assoc (x : J) (y : J),
    hxxy, real_inner_smul_right, hbeta]
  ring

theorem rank_two_trace (F : JordanFrame J 2)
    (hbalanced : ∀ G : JordanFrame J 2, inner ℝ (G.p 0) (G.p 0) = inner ℝ (G.p 1) (G.p 1))
    (x : scalarComplement (J := J)) :
    (x : J) * x = (inner ℝ (x : J) (x : J) / inner ℝ (1 : J) 1) • (1 : J) := by
  have hsum : F.p 0 + F.p 1 = (1 : J) := by simpa only [Fin.sum_univ_two] using F.complete
  have hop (y : J) : F.p 1 * y = y - F.p 0 * y := by
    have h := congrArg (fun z : J => z * y) hsum
    rw [add_mul, EuclideanJordanAlgebra.one_mul] at h
    exact eq_sub_of_add_eq' h
  have hdiag (i : Fin 2) (y : J) (hy : F.p i * y = y) : ∃ a : ℝ, a • F.p i = y := by
    apply Submodule.mem_span_singleton.mp
    rw [← frameBlockRaw_self_eq_span F i]
    exact mem_frameBlockRaw_diag.mpr hy
  have hinner (y w : J) : inner ℝ (y * w) (1 : J) = inner ℝ y w := by
    rw [EuclideanJordanAlgebra.inner_assoc, EuclideanJordanAlgebra.mul_comm y 1,
      EuclideanJordanAlgebra.one_mul, real_inner_comm]
  have hunit (i : Fin 2) : inner ℝ (F.p i) (1 : J) = inner ℝ (F.p i) (F.p i) := by
    simpa only [F.orthIdem.idem i] using hinner (F.p i) (F.p i)
  have hn0 : inner ℝ (F.p 0) (F.p 0) ≠ 0 := inner_self_ne_zero.mpr (F.primitive 0).2.1
  have hbal := hbalanced F
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h01mul := F.orthIdem.orth 0 1 h01
  have h10mul := F.orthIdem.orth 1 0 h01.symm
  have h01inner : inner ℝ (F.p 0) (F.p 1) = 0 := by rw [← hinner, h01mul, inner_zero_left]
  have h10inner : inner ℝ (F.p 1) (F.p 0) = 0 := by rw [← hinner, h10mul, inner_zero_left]
  -- Split into diagonal and off-diagonal parts in the given frame.
  obtain ⟨u, z, v, hu, hz, hv, hx⟩ := exists_peirce_decomposition (F.orthIdem.idem 0) (x : J)
  have hz' : F.p 1 * z = (2 : ℝ)⁻¹ • z := by
    rw [hop, hz]
    calc
      _ = (1 - (2 : ℝ)⁻¹) • z := by rw [sub_smul, one_smul]
      _ = (2 : ℝ)⁻¹ • z := by norm_num
  obtain ⟨a, ha⟩ := hdiag 0 u hu
  obtain ⟨b, hb⟩ := hdiag 1 v (by rw [hop, hv, sub_zero])
  have hzx (i : Fin 2) (hi : F.p i * z = (2 : ℝ)⁻¹ • z) : inner ℝ (F.p i) z = 0 := by
    have h := EuclideanJordanAlgebra.inner_assoc (F.p i) (F.p i) z
    rw [F.orthIdem.idem, hi, real_inner_smul_right] at h
    linarith
  have hz0 : inner ℝ z (1 : J) = 0 := by
    rw [real_inner_comm (1 : J) z, ← hsum, inner_add_left, hzx 0 hz, hzx 1 hz', add_zero]
  let w : J := a • F.p 0 + b • F.p 1
  have hx' : (x : J) = w + z := by
    rw [hx, ← ha, ← hb]
    dsimp [w]
    abel
  have htr : inner ℝ (x : J) (1 : J) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp x.property
  have hab : b = -a := by
    rw [hx'] at htr
    have h : (a + b) * inner ℝ (F.p 0) (F.p 0) = 0 := by
      simpa only [w, inner_add_left, real_inner_smul_left, hunit, ← hbal, hz0, add_zero,
        add_mul] using htr
    exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp h).resolve_right hn0)
  -- The half-Peirce part squares into the diagonal blocks, with equal coefficients.
  have hm : z ∈ frameBlockRaw F 0 1 := (mem_frameBlockRaw_off h01).mpr ⟨hz, hz'⟩
  have hprod := frameBlockRaw_mul_self_mem_sup F h01 hm hm
  simp only [frameBlockRaw_self_eq_span, Submodule.mem_sup, Submodule.mem_span_singleton] at hprod
  obtain ⟨_, ⟨c, rfl⟩, _, ⟨d, rfl⟩, hrs⟩ := hprod
  have hcd : inner ℝ (z * z) (F.p 0) = inner ℝ (z * z) (F.p 1) := by
    rw [EuclideanJordanAlgebra.inner_assoc, EuclideanJordanAlgebra.inner_assoc,
      EuclideanJordanAlgebra.mul_comm z (F.p 0), EuclideanJordanAlgebra.mul_comm z (F.p 1), hz, hz']
  have hdc : d = c := by
    rw [← hrs] at hcd
    simp only [inner_add_left, real_inner_smul_left, h01inner, h10inner, mul_zero,
      add_zero, zero_add, ← hbal] at hcd
    exact (mul_right_cancel₀ hn0 hcd).symm
  have hz2 : z * z = c • (1 : J) := by
    simpa only [hdc, ← smul_add, hsum] using hrs.symm
  have hw2 : w * w = (a * a) • (1 : J) := by
    simp only [w, hab, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h01mul, h10mul,
      F.orthIdem.idem, smul_zero, add_zero, zero_add, smul_smul, neg_mul_neg, ← smul_add, hsum]
  have hwz : w * z = 0 := by
    simp only [w, hab, add_mul, neg_smul, neg_mul, smul_mul_assoc, hz, hz', add_neg_cancel]
  have hss : (x : J) * x = (a * a + c) • (1 : J) := by
    rw [hx', add_mul w z (w + z), mul_add w w z, mul_add z w z,
      EuclideanJordanAlgebra.mul_comm z w, hwz, add_zero, zero_add, hw2, hz2, add_smul]
  have hn1 : inner ℝ (1 : J) 1 ≠ 0 := by
    intro h
    apply hn0
    rw [← hunit 0, inner_self_eq_zero.mp h, inner_zero_right]
  have hs := hinner (x : J) (x : J)
  rw [hss, real_inner_smul_left] at hs
  rw [hss, (eq_div_iff hn1).mpr hs]

theorem spoke_coordinates {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} (U : Spokes hn F) :
    Nonempty (Slots U) := by
  classical
  have hc := EuclideanJordanAlgebra.mul_comm (J := J)
  -- Extract the linear term in v from the Jordan identity at u + v and u - v.
  have polarized (u v p : J) :
      (2 : ℝ) • (u * ((u * v) * p)) + v * ((u * u) * p) =
        (u * u) * (v * p) + (2 : ℝ) • ((u * v) * (u * p)) := by
    have hp := EuclideanJordanAlgebra.jordan (u + v) p
    have hm := EuclideanJordanAlgebra.jordan (u - v) p
    have hv := EuclideanJordanAlgebra.jordan v p
    simp only [add_mul, mul_add, sub_mul, mul_sub, hc v u] at hp hm
    linear_combination (norm := module) (1 / 2 : ℝ) • hp - (1 / 2 : ℝ) • hm - hv
  have swap {i j : Fin n} {x : J} (hx : x ∈ frameBlockRaw F i j) :
      x ∈ frameBlockRaw F j i := by
    rwa [frameBlockRaw_comm F j i]
  have half {i j : Fin n} (hij : i ≠ j) {x : J} (hx : x ∈ frameBlockRaw F i j) :
      F.p i * x = (2 : ℝ)⁻¹ • x ∧ F.p j * x = (2 : ℝ)⁻¹ • x :=
    (mem_frameBlockRaw_off hij).mp hx
  have other {i j k : Fin n} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
      {x : J} (hx : x ∈ frameBlockRaw F i j) : F.p k * x = 0 :=
    frame_mul_eq_zero_of_eigen_half F hij hki hkj (half hij hx).1 (half hij hx).2
  have square_action {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
      {u x : J} (hsq : u * u = F.p i + F.p j) (hx : x ∈ frameBlockRaw F j k) :
      (u * u) * x = (2 : ℝ)⁻¹ • x := by
    rw [hsq, add_mul, other hjk hij hik hx, (half hjk hx).1, zero_add]
  have inverse {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
      {u x : J} (hu : u ∈ frameBlockRaw F i j) (hsq : u * u = F.p i + F.p j)
      (hx : x ∈ frameBlockRaw F j k) : (2 : ℝ) • (u * ((2 : ℝ) • (u * x))) = x := by
    let p := F.p k
    have hu₀ : u * p = 0 := (hc _ _).trans (other hij hik.symm hjk.symm hu)
    have hx₁ : x * p = (2 : ℝ)⁻¹ • x := (hc _ _).trans (half hjk hx).2
    have hux : (u * x) * p = (2 : ℝ)⁻¹ • (u * x) :=
      (hc _ _).trans (half hik (frameBlockRaw_mul_middle F hij hjk hik hu hx)).2
    have hp : (u * u) * p = 0 := by
      rw [hsq, add_mul, F.orthIdem.orth i k hik, F.orthIdem.orth j k hjk, zero_add]
    have h := polarized u x p
    simp only [hu₀, hx₁, hux, hp, square_action hij hjk hik hsq hx,
      mul_zero, smul_zero, add_zero, mul_smul_comm] at h ⊢
    linear_combination (norm := module) (4 : ℝ) • h
  -- Twice the product of two normalized links on adjacent edges is again normalized.
  have twice_square {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
      {u v : J} (hu : u ∈ frameBlockRaw F i j) (hsu : u * u = F.p i + F.p j)
      (hv : v ∈ frameBlockRaw F j k) (hsv : v * v = F.p j + F.p k) :
      ((2 : ℝ) • (u * v)) * ((2 : ℝ) • (u * v)) = F.p i + F.p k := by
    have huv : (u * v) * v = (1 / 4 : ℝ) • u := by
      have h := inverse hjk.symm hij.symm hik.symm (swap hv)
        (by rw [hsv, add_comm]) (swap hu)
      rw [mul_smul_comm, hc v u, hc v (u * v)] at h
      linear_combination (norm := module) (1 / 4 : ℝ) • h
    have hsq : (u * u) * (v * v) = F.p j := by
      rw [hsu, hsv]
      simp only [add_mul, mul_add, F.orthIdem.orth i j hij, F.orthIdem.orth i k hik,
        F.orthIdem.orth j k hjk, F.orthIdem.idem j, zero_add, add_zero]
    have h := polarized u v v
    simp only [huv, square_action hij hjk hik hsu hv, hsq, mul_smul_comm] at h
    rw [hsu, hsv] at h
    simp only [smul_mul_assoc, mul_smul_comm]
    linear_combination (norm := module) (-2 : ℝ) • h
  have twice_mem {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
      {u x : J} (hu : u ∈ frameBlockRaw F i j) (hx : x ∈ frameBlockRaw F j k) :
      (2 : ℝ) • (u * x) ∈ frameBlockRaw F i k :=
    (frameBlockRaw F i k).smul_mem 2 (frameBlockRaw_mul_middle F hij hjk hik hu hx)
  let twiceMap {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
      {u : J} (hu : u ∈ frameBlockRaw F i j) :
      frameBlockRaw F j k →ₗ[ℝ] frameBlockRaw F i k :=
    ((2 : ℝ) • jmulₗ J u).restrict fun _ hx => twice_mem hij hjk hik hu hx
  have twice_injective {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
      {u : J} (hu : u ∈ frameBlockRaw F i j) (hsq : u * u = F.p i + F.p j) :
      Function.Injective (twiceMap hij hjk hik hu) := by
    intro x y h
    apply Subtype.ext
    rw [← inverse hij hjk hik hu hsq x.property, ← inverse hij hjk hik hu hsq y.property]
    exact congrArg (fun z : frameBlockRaw F i k => (2 : ℝ) • (u * (z : J))) h
  -- The injections in the two orientations give equal finite dimensions.
  let transport {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
      {u : J} (hu : u ∈ frameBlockRaw F i j) (hsq : u * u = F.p i + F.p j) :
      frameBlockRaw F j k ≃ₗ[ℝ] frameBlockRaw F i k := by
    have hf := twice_injective hij hjk hik hu hsq
    have hg := twice_injective hij.symm hik hjk (swap hu) (by rw [hsq, add_comm])
    exact LinearEquiv.ofInjectiveOfFinrankEq _ hf
      (le_antisymm (LinearMap.finrank_le_finrank_of_injective hf)
        (LinearMap.finrank_le_finrank_of_injective hg))
  let flip (i j : Fin n) := LinearEquiv.ofEq _ _ (frameBlockRaw_comm F i j)
  have hs : second hn ≠ first hn := fun e => Nat.one_ne_zero (congrArg Fin.val e)
  have spoke (j : Fin n) (hj : j ≠ first hn) :
      ∃ e : Coeff hn F ≃ₗ[ℝ] frameBlockRaw F (first hn) j,
        ∀ x, (e x : J) = spokeSlot U j hj x := by
    by_cases h : j = second hn
    · subst j
      exact ⟨LinearEquiv.refl ℝ _, fun x => by simp [spokeSlot]⟩
    · have hb : (baseUnit U : J) ∈ frameBlockRaw F (second hn) (first hn) :=
        swap (baseUnit U).property
      have hbsq : (baseUnit U : J) * baseUnit U = F.p (second hn) + F.p (first hn) :=
        (U.square (second hn) hs).trans (add_comm _ _)
      let t := (2 : ℝ) • ((baseUnit U : J) * (U.link j hj : J))
      have ht : t ∈ frameBlockRaw F j (second hn) :=
        swap (twice_mem hs hj.symm (Ne.symm h) hb (U.link j hj).property)
      have htsq : t * t = F.p j + F.p (second hn) :=
        (twice_square hs hj.symm (Ne.symm h) hb hbsq (U.link j hj).property (U.square j hj)).trans
          (add_comm _ _)
      refine ⟨((flip (first hn) (second hn)).trans (transport h hs hj ht htsq)).trans
        (flip j (first hn)), fun x => ?_⟩
      rw [spokeSlot, if_neg h]
      change (2 : ℝ) • (t * (x : J)) = (2 : ℝ) • ((x : J) * t)
      rw [hc t (x : J)]
  have upper (i j : Fin n) (h : i < j) :
      ∃ e : Coeff hn F ≃ₗ[ℝ] frameBlockRaw F i j, ∀ x, (e x : J) = orderedSlot U i j h x := by
    have hj : j ≠ first hn := by intro he; subst j; exact Nat.not_lt_zero _ h
    obtain ⟨e, he⟩ := spoke j hj
    by_cases hi : i = first hn
    · subst i
      refine ⟨e, fun x => ?_⟩
      rw [orderedSlot, dif_pos rfl]
      exact he x
    · have hsq : (U.link i hi : J) * U.link i hi = F.p i + F.p (first hn) := by
        rw [U.square i hi, add_comm]
      refine ⟨e.trans (transport hi hj.symm h.ne (swap (U.link i hi).property) hsq), fun x => ?_⟩
      rw [orderedSlot, dif_neg hi]
      change (2 : ℝ) • ((U.link i hi : J) * (e x : J)) = _
      rw [he x]
  exact ⟨⟨fun i j h => (upper i j h).choose, fun i j h => (upper i j h).choose_spec⟩⟩

end TwoCopies.ProofReady
