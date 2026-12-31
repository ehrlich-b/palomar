module

public import SequentialRules.Master.Differential


@[expose] public section

noncomputable section
open EuclideanJordan
namespace SequentialRules.Master

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

/-- The labelled-coordinate argument works over nonassociative coefficients.
For a real line the square of a block vector already forces its derivative to vanish. -/
theorem frame_generator {K : Type} [NonAssocRing K] [StarRing K] [Module ℝ K]
    {n : ℕ} (F : JordanFrame J n)
    (hsize : (∀ x y : K, x ≠ 0 → ∃ c : ℝ, y = c • x) ∨ 3 ≤ n)
    (B : J →ₗ[ℝ] Matrix (Fin n) (Fin n) K) (B_inj : Function.Injective B)
    (B_frame : ∀ i, B (F.p i) = coordDiag i)
    (B_mul : ∀ x y, B (x * y) = (1/2 : ℝ) • (B x * B y + B y * B x))
    (B_herm : ∀ x, (B x).IsHermitian)
    (B_range : ∀ A, Matrix.IsHermitian A → ∃ x, B x = A)
    (D : (Fin n → ℝ) →L[ℝ] (J →L[ℝ] J)) (hD : FrameDifferential F D) :
    ∃ γ : K, γ = -star γ ∧ (∀ z, γ * z = z * γ) ∧
      ∀ r i j x, i ≠ j → x ∈ Block F i j →
        B (D r x) = (r i - r j) • coordSlot star i j (γ * B x i j) := by
  classical
  -- Identify each Peirce block with its single coordinate.
  have diag_eq (i : Fin n) : (coordDiag i : Matrix (Fin n) (Fin n) K) =
      Matrix.single i i 1 := by
    ext a b
    simp only [coordDiag, Matrix.single_apply,
      show (i = a ∧ i = b) ↔ (a = i ∧ b = i) from and_congr eq_comm eq_comm]
  have slot_eq (i j : Fin n) (hij : i ≠ j) (z : K) :
      coordSlot star i j z = Matrix.single i j z + Matrix.single j i (star z) := by
    ext a b
    simp only [coordSlot, Matrix.add_apply, Matrix.single_apply,
      show (i = a ∧ j = b) ↔ (a = i ∧ b = j) from and_congr eq_comm eq_comm,
      show (j = a ∧ i = b) ↔ (a = j ∧ b = i) from and_congr eq_comm eq_comm]
    by_cases h : a = i ∧ b = j
    · obtain ⟨rfl, rfl⟩ := h
      simp [hij]
    · simp [h]
  have B_peirce (i : Fin n) (x : J) :
      F.p i * x = (1/2 : ℝ) • x ↔ coordDiag i * B x + B x * coordDiag i = B x := by
    rw [← B_inj.eq_iff, B_mul, B_frame, map_smul]
    exact smul_right_inj (by norm_num : (1/2 : ℝ) ≠ 0)
  have block_of_slot (i j : Fin n) (hij : i ≠ j) (x : J) (z : K)
      (hx : B x = coordSlot star i j z) : x ∈ Block F i j := by
    change (F.p i * x = _) ∧ (F.p j * x = _)
    rw [B_peirce, B_peirce, hx, diag_eq, diag_eq, slot_eq _ _ hij]
    simp [mul_add, add_mul, hij, hij.symm, add_comm]
  have block_support (i j : Fin n) (hij : i ≠ j) (x : J) (hx : x ∈ Block F i j) :
      B x = coordSlot star i j (B x i j) := by
    have ⟨hi, hj⟩ : F.p i * x = (1/2 : ℝ) • x ∧ F.p j * x = (1/2 : ℝ) • x := hx
    ext a b
    by_cases hab : a = i ∧ b = j
    · obtain ⟨rfl, rfl⟩ := hab
      simp [coordSlot]
    by_cases hba : a = j ∧ b = i
    · obtain ⟨ha, hb⟩ := hba
      simpa [coordSlot, ha, hb, hij.symm] using ((B_herm x).apply j i).symm
    have entry_zero (k : Fin n) (hk : F.p k * x = (1/2 : ℝ) • x)
        (ha : a ≠ k) (hb : b ≠ k) : B x a b = 0 := by
      have h := congrArg (fun C : Matrix (Fin n) (Fin n) K => C a b) ((B_peirce k x).mp hk)
      simpa [Matrix.add_apply, diag_eq, ha, hb] using h.symm
    simp only [coordSlot, if_neg hab, if_neg hba]
    by_cases hai : a = i
    · exact entry_zero j hj (fun h => hij (hai.symm.trans h)) (fun h => hab ⟨hai, h⟩)
    by_cases hbi : b = i
    · exact entry_zero j hj (fun h => hba ⟨h, hbi⟩) (fun h => hij (hbi.symm.trans h))
    · exact entry_zero i hi hai hbi
  have slot_range (i j : Fin n) (hij : i ≠ j) (z : K) : ∃ x, B x = coordSlot star i j z := by
    apply B_range
    rw [Matrix.IsHermitian, slot_eq i j hij]
    simp [Matrix.conjTranspose_single, add_comm]
  choose v hv using slot_range
  have v_block (i j : Fin n) (hij : i ≠ j) (z : K) : v i j hij z ∈ Block F i j :=
    block_of_slot i j hij _ z (hv i j hij z)
  have v_entry (i j : Fin n) (hij : i ≠ j) (z : K) : B (v i j hij z) i j = z := by
    rw [hv]
    simp [coordSlot]
  have slot_prod (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (z w : K) :
      coordSlot star i j z * coordSlot star j k w + coordSlot star j k w * coordSlot star i j z =
        coordSlot star i k (z * w) := by
    rw [slot_eq i j hij, slot_eq j k hjk, slot_eq i k hik]
    simp [mul_add, add_mul, hij, hjk, hik, hij.symm, hjk.symm, hik.symm, star_mul]
  have block_prod (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (x y : J)
      (hx : x ∈ Block F i j) (hy : y ∈ Block F j k) :
      B (x * y) = (1/2 : ℝ) • coordSlot star i k (B x i j * B y j k) := by
    rw [B_mul, ← slot_prod i j k hij hjk hik, ← block_support i j hij x hx,
      ← block_support j k hjk y hy]
  obtain ⟨hDer, hFix, T, hT⟩ := hD
  let e (i : Fin n) : Fin n → ℝ := fun k => if k = i then 1 else 0
  have preserves (r : Fin n → ℝ) (i j : Fin n) (x : J) (hx : x ∈ Block F i j) :
      D r x ∈ Block F i j := by
    have peirce (k : Fin n) (hk : F.p k * x = (1/2 : ℝ) • x) :
        F.p k * D r x = (1/2 : ℝ) • D r x := by
      have h : D r (F.p k * x) = D r (F.p k) * x + F.p k * D r x := hDer r _ _
      rw [hFix, zero_mul, zero_add, hk, map_smul] at h
      exact h.symm
    exact ⟨peirce i hx.1, peirce j hx.2⟩
  have on_basis (r : Fin n → ℝ) (i j : Fin n) (hij : i ≠ j) (x : J) (hx : x ∈ Block F i j) :
      D r x = (r i - r j) • D (e i) x := by
    have he := hT (e i) i j x hij hx
    rw [show e i i - e i j = 1 by simp [e, hij.symm], one_smul] at he
    rw [he, hT r i j x hij hx]
  rcases hsize with hline | hn
  · refine ⟨0, by simp, fun z => by simp, ?_⟩
    intro r i j x hij hx
    have hz : D r x = 0 := by
      by_cases h : B x i j = 0
      · have hx0 : x = 0 := by
          apply B_inj
          rw [block_support i j hij x hx, h, map_zero, slot_eq _ _ hij]
          simp
        rw [hx0, map_zero]
      obtain ⟨c, hc⟩ := hline _ (B (D r x) i j) h
      have hcx : c • x ∈ Block F i j :=
        ⟨by rw [mul_smul_comm, hx.1, smul_comm], by rw [mul_smul_comm, hx.2, smul_comm]⟩
      have he : D r x = c • x := by
        apply B_inj
        rw [block_support i j hij _ (preserves r i j _ hx), block_support i j hij _ hcx,
          map_smul, Matrix.smul_apply, hc]
      have hx' : x ∈ frameBlockRaw F i j :=
        (mem_frameBlockRaw_off hij).mpr (by simpa [Block, one_div] using hx)
      obtain ⟨a, b, hab⟩ := frameBlockRaw_mul_self_eq F hij hx' hx'
      have hd : D r (x*x) = D r x*x + x*D r x := hDer r _ _
      rw [hab, map_add, map_smul, map_smul, hFix, hFix, smul_zero, smul_zero, add_zero,
        he, smul_mul_assoc, mul_smul_comm, ← add_smul] at hd
      rcases smul_eq_zero.mp hd.symm with hc0 | hx0
      · rw [he, show c = 0 by linarith, zero_smul]
      · rw [eq_zero_of_mul_self_eq_zero hx0, map_zero]
    rw [hz, map_zero, zero_mul, slot_eq _ _ hij]
    simp
  -- At r = e i, the derivation vanishes on the j,k block of a distinct triple.
  let a (i j : Fin n) (hij : i ≠ j) (z : K) : K := B (D (e i) (v i j hij z)) i j
  have triangle (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (z w : K) :
      a i k hik (z * w) = a i j hij z * w := by
    let x := v i j hij z
    let y := v j k hjk w
    have hx : x ∈ Block F i j := v_block i j hij z
    have hy : y ∈ Block F j k := v_block j k hjk w
    have hxy : x * y = (1/2 : ℝ) • v i k hik (z * w) := by
      apply B_inj
      rw [block_prod i j k hij hjk hik x y hx hy,
        show B x i j = z from v_entry i j hij z, show B y j k = w from v_entry j k hjk w,
        map_smul, hv]
    have hy0 : D (e i) y = 0 := by
      rw [on_basis (e i) j k hjk y hy]
      simp [e, hij.symm, hik.symm]
    have h : D (e i) (x * y) = D (e i) x * y + x * D (e i) y := hDer (e i) x y
    rw [hy0, mul_zero, add_zero, hxy, map_smul] at h
    have h' := congrArg B h
    rw [map_smul, block_prod i j k hij hjk hik (D (e i) x) y (preserves _ _ _ _ hx) hy,
      show B y j k = w from v_entry j k hjk w, smul_right_inj (by norm_num : (1/2 : ℝ) ≠ 0)] at h'
    simpa [a, x, coordSlot] using congrArg (fun C : Matrix (Fin n) (Fin n) K => C i k) h'
  have third (i j : Fin n) : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
    have hcard : ({i, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt Finset.card_le_two (by omega)
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    exact ⟨k, by simpa using hk⟩
  have other (i : Fin n) : ∃ j, i ≠ j := by
    obtain ⟨j, hj, _⟩ := third i i
    exact ⟨j, hj.symm⟩
  choose b hb using other
  let c (i : Fin n) : K := a i (b i) (hb i) 1
  have row (i j : Fin n) (hij : i ≠ j) (z : K) : a i j hij z = c i * z := by
    by_cases h : j = b i
    · subst j
      obtain ⟨k, hki, hkb⟩ := third i (b i)
      have h₁ := triangle i (b i) k (hb i) hkb.symm hki.symm z 1
      have h₂ := triangle i (b i) k (hb i) hkb.symm hki.symm 1 z
      simp only [mul_one, one_mul] at h₁ h₂
      exact h₁.symm.trans h₂
    · simpa only [c, one_mul] using triangle i (b i) j (hb i) (Ne.symm h) hij 1 z
  -- Reversing a block changes the sign of r i - r j and conjugates its entry.
  have reverse_sign (i j : Fin n) (hij : i ≠ j) : c j = -star (c i) := by
    let x := v i j hij 1
    have hv_rev : v j i hij.symm 1 = x := by
      apply B_inj
      rw [hv, show B x = _ from hv i j hij 1, slot_eq j i hij.symm, slot_eq i j hij]
      simp [add_comm]
    have he : D (e j) x = -D (e i) x := by
      rw [on_basis (e j) i j hij x (v_block i j hij 1)]
      simp [e, hij]
    have h := congrArg (fun y : J => B y j i) he
    change B (D (e j) x) j i = B (-D (e i) x) j i at h
    rw [map_neg, Matrix.neg_apply, ← (B_herm (D (e i) x)).apply j i] at h
    have hi : B (D (e i) x) i j = c i := by
      simpa only [a, mul_one] using row i j hij 1
    have hj : B (D (e j) x) j i = c j := by
      simpa only [a, hv_rev, mul_one] using row j i hij.symm 1
    rwa [hi, hj] at h
  let i₀ : Fin n := ⟨0, by omega⟩
  let γ := c i₀
  have same_γ (i : Fin n) : c i = γ := by
    obtain ⟨k, hki, hkj⟩ := third i i₀
    exact (reverse_sign k i hki).trans (reverse_sign k i₀ hkj).symm
  have himag : γ = -star γ := by
    simpa only [same_γ] using reverse_sign i₀ (b i₀) (hb i₀)
  have central (z : K) : γ * z = z * γ := by
    let i := i₀
    let j := b i
    have hij : i ≠ j := hb i
    let x := v i j hij (star z)
    have hv_rev : v j i hij.symm z = x := by
      apply B_inj
      rw [hv, show B x = _ from hv i j hij (star z), slot_eq j i hij.symm, slot_eq i j hij]
      simp [add_comm]
    have he : D (e j) x = -D (e i) x := by
      rw [on_basis (e j) i j hij x (v_block i j hij (star z))]
      simp [e, hij]
    have hl : B (D (e j) x) j i = γ * z := by
      simpa only [a, hv_rev, same_γ j] using row j i hij.symm z
    have hr : B (D (e i) x) i j = γ * star z := by
      simpa only [a, same_γ i] using row i j hij (star z)
    rw [← hl, he, map_neg, Matrix.neg_apply, ← (B_herm (D (e i) x)).apply j i,
      hr, star_mul, star_star, ← mul_neg, ← himag]
  refine ⟨γ, himag, central, ?_⟩
  intro r i j x hij hx
  have hxv : v i j hij (B x i j) = x :=
    B_inj ((hv i j hij (B x i j)).trans (block_support i j hij x hx).symm)
  have hcoord : B (D (e i) x) i j = γ * B x i j := by
    simpa only [a, hxv, same_γ i] using row i j hij (B x i j)
  rw [on_basis r i j hij x hx, map_smul,
    block_support i j hij (D (e i) x) (preserves _ _ _ _ hx), hcoord]

end SequentialRules.Master
