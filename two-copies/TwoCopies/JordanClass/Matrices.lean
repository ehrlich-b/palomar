module

public import TwoCopies.JordanClass.Coefficients

@[expose] public section

noncomputable section
open EuclideanJordan
namespace TwoCopies.ProofReady

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem matrixJordan_bilinear {n : ℕ} {K : Type} [AddCommGroup K] [Module ℝ K]
    (A : ScalarAlgebra K) (m : K →ₗ[ℝ] K →ₗ[ℝ] K) (hm : ∀ a b, m a b = A.mul a b) :
    let M := Matrix (Fin n) (Fin n) K
    ∃ B : M →ₗ[ℝ] M →ₗ[ℝ] M, ∀ x y, B x y = matrixJordan A x y := by
  let P := LinearMap.mk₂ ℝ (rawMatMul (n := n) A.mul)
    (by
      intro x y z
      ext i j
      simp only [rawMatMul, Matrix.add_apply, ← hm, map_add, LinearMap.add_apply,
        Finset.sum_add_distrib])
    (by
      intro c x y
      ext i j
      simp only [rawMatMul, Matrix.smul_apply, ← hm, map_smul, LinearMap.smul_apply,
        Finset.smul_sum])
    (by
      intro x y z
      ext i j
      simp only [rawMatMul, Matrix.add_apply, ← hm, map_add, Finset.sum_add_distrib])
    (by
      intro c x y
      ext i j
      simp only [rawMatMul, Matrix.smul_apply, ← hm, map_smul, Finset.smul_sum])
  exact ⟨(1 / 2 : ℝ) • (P + P.flip), fun _ _ => rfl⟩

theorem oriented_slot_surjective {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} {U : Spokes hn F}
    (S : Slots U) (H : NormComposition (coefficients S) coeffPair)
    {K : Type} [AddCommGroup K] [Module ℝ K] {A : ScalarAlgebra K}
    (E : AlgebraEmbedding A (coefficients S)) (hE : Function.Surjective E.linear)
    (i j : Fin n) (hij : i ≠ j) (x : J) (hx : x ∈ frameBlockRaw F i j) :
    ∃ a : K, slot S i j hij (E.linear a) = x := by
  by_cases h : i < j
  · obtain ⟨a, ha⟩ := hE ((S.upper i j h).symm ⟨x, hx⟩)
    exact ⟨a, by rw [slot, dif_pos h, ha, LinearEquiv.apply_symm_apply]⟩
  have hji := lt_of_le_of_ne (le_of_not_gt h) hij.symm
  rw [frameBlockRaw_comm] at hx
  have bar (z : Coeff hn F) : coeffConj U (coeffConj U z) = z := by
    have hone : coeffPair (baseUnit U) (baseUnit U) = 1 := H.oneNorm
    have hp : coeffPair (coeffConj U z) (baseUnit U) = coeffPair z (baseUnit U) := by
      simp only [coeffConj, coeffPair, Submodule.coe_sub, Submodule.coe_smul_of_tower,
        inner_sub_left, real_inner_smul_left, sub_div, mul_div_assoc] at hone ⊢
      rw [hone, mul_one, two_mul, add_sub_cancel_right]
    change (2 * coeffPair (coeffConj U z) (baseUnit U)) • baseUnit U - coeffConj U z = z
    rw [hp, coeffConj, sub_sub_cancel]
  obtain ⟨a, ha⟩ := hE (coeffConj U ((S.upper j i hji).symm ⟨x, hx⟩))
  exact ⟨a, by rw [slot, dif_neg h, ha, bar, LinearEquiv.apply_symm_apply]⟩

theorem matrix_link_product {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} {U : Spokes hn F}
    (S : Slots U) (H : NormComposition (coefficients S) coeffPair)
    {K : Type} [AddCommGroup K] [Module ℝ K] {A : ScalarAlgebra K}
    (E : AlgebraEmbedding A (coefficients S)) (hE : Function.Surjective E.linear)
    (T : MatrixCoords S E)
    (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (x y : J) (hx : x ∈ frameBlockRaw F i j) (hy : y ∈ frameBlockRaw F j k) :
    T.map (x * y) = matrixJordan A (T.map x) (T.map y) := by
  obtain ⟨a, rfl⟩ := oriented_slot_surjective S H E hE i j hij x hx
  obtain ⟨b, rfl⟩ := oriented_slot_surjective S H E hE j k hjk y hy
  refine matrix_adjacent_slots S H E hE T i j k hij hjk hik a b ?_
  by_cases h : i = first hn ∨ j = first hn ∨ k = first hn
  · exact base_triangle S i j k hij hjk hik h _ _
  · simp only [not_or] at h
    exact other_triangles S i j k hij hjk hik h.1 h.2.1 h.2.2 _ _

theorem matrix_block_product {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} {U : Spokes hn F}
    (S : Slots U) (H : NormComposition (coefficients S) coeffPair)
    {K : Type} [AddCommGroup K] [Module ℝ K] {A : ScalarAlgebra K}
    (E : AlgebraEmbedding A (coefficients S)) (hE : Function.Surjective E.linear)
    (T : MatrixCoords S E)
    (i j k l : Fin n) (hij : i < j) (hkl : k < l)
    (x y : J) (hx : x ∈ frameBlockRaw F i j) (hy : y ∈ frameBlockRaw F k l) :
    T.map (x * y) = matrixJordan A (T.map x) (T.map y) := by
  have flip {a b : Fin n} {z : J} (hz : z ∈ frameBlockRaw F a b) :
      z ∈ frameBlockRaw F b a := by rwa [frameBlockRaw_comm]
  by_cases hik : i = k
  · subst k
    by_cases hjl : j = l
    · subst l
      obtain ⟨a, rfl⟩ := oriented_slot_surjective S H E hE i j hij.ne x hx
      obtain ⟨b, rfl⟩ := oriented_slot_surjective S H E hE i j hij.ne y hy
      exact matrix_same_slot S H E hE T i j hij a b
    exact matrix_link_product S H E hE T j i l hij.ne' hkl.ne hjl x y (flip hx) hy
  by_cases hil : i = l
  · subst l
    exact matrix_link_product S H E hE T j i k hij.ne' hkl.ne' (hkl.trans hij).ne'
      x y (flip hx) (flip hy)
  by_cases hjk : j = k
  · subst k
    exact matrix_link_product S H E hE T i j l hij.ne hkl.ne hil x y hx hy
  by_cases hjl : j = l
  · subst l
    exact matrix_link_product S H E hE T i j k hij.ne hkl.ne' hik x y hx (flip hy)
  obtain ⟨a, rfl⟩ := oriented_slot_surjective S H E hE i j hij.ne x hx
  obtain ⟨b, rfl⟩ := oriented_slot_surjective S H E hE k l hkl.ne y hy
  exact matrix_disjoint_slots S H E hE T i j k l hij hkl hik hil hjk hjl a b

theorem matrix_on_generators {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} {U : Spokes hn F}
    (S : Slots U) (H : NormComposition (coefficients S) coeffPair)
    {K : Type} [AddCommGroup K] [Module ℝ K] {A : ScalarAlgebra K}
    (E : AlgebraEmbedding A (coefficients S)) (hE : Function.Surjective E.linear)
    (T : MatrixCoords S E) :
    let G : Set J := {x | ∃ i, x = F.p i} ∪ {x | ∃ i j, i ≠ j ∧ x ∈ Block F i j}
    ∀ x ∈ G, ∀ y ∈ G, T.map (x * y) = matrixJordan A (T.map x) (T.map y) := by
  have ordered (z : J) (hz : ∃ i j, i ≠ j ∧ z ∈ Block F i j) :
      ∃ i j, i < j ∧ z ∈ frameBlockRaw F i j := by
    obtain ⟨i, j, hij, hz⟩ := hz
    have hraw := (mem_frameBlockRaw_off (F := F) (x := z) hij).mpr
      (by simpa [Block, one_div] using hz)
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j, h, hraw⟩
    · exact ⟨j, i, h, by rwa [frameBlockRaw_comm]⟩
  have mixed (i : Fin n) (z : J) (hz : ∃ j k, j ≠ k ∧ z ∈ Block F j k) :
      T.map (F.p i * z) = matrixJordan A (T.map (F.p i)) (T.map z) := by
    obtain ⟨j, k, hjk, hz⟩ := ordered z hz
    obtain ⟨a, rfl⟩ := oriented_slot_surjective S H E hE j k hjk.ne z hz
    exact matrix_atom_and_slot S H E hE T i j k hjk a
  intro G x hx y hy
  rcases hx with ⟨i, rfl⟩ | hx <;> rcases hy with ⟨j, rfl⟩ | hy
  · exact matrix_atom_products S H E hE T i j
  · exact mixed i y hy
  · rw [EuclideanJordanAlgebra.mul_comm, mixed j x hx]
    unfold matrixJordan
    rw [add_comm]
  · obtain ⟨i, j, hij, hx⟩ := ordered x hx
    obtain ⟨k, l, hkl, hy⟩ := ordered y hy
    exact matrix_block_product S H E hE T i j k l hij hkl x y hx hy

theorem matrix_full_product {n : ℕ} {hn : 3 ≤ n} {F : JordanFrame J n} {U : Spokes hn F}
    (S : Slots U) (H : NormComposition (coefficients S) coeffPair)
    {K : Type} [AddCommGroup K] [Module ℝ K] {A : ScalarAlgebra K}
    (E : AlgebraEmbedding A (coefficients S)) (hE : Function.Surjective E.linear)
    (T : MatrixCoords S E) (x y : J) :
    T.map (x * y) = matrixJordan A (T.map x) (T.map y) := by
  let e := LinearEquiv.ofBijective E.linear ⟨E.injective, hE⟩
  obtain ⟨m, hm⟩ := H.bilinear
  let p := (m.compl₁₂ E.linear E.linear).compr₂ e.symm.toLinearMap
  have hp (a b : K) : p a b = A.mul a b := by
    change e.symm (m (E.linear a) (E.linear b)) = A.mul a b
    rw [hm, ← E.mul]
    exact e.symm_apply_apply _
  obtain ⟨B, hB⟩ := matrixJordan_bilinear (n := n) A p hp
  have h : (jmulₗ J).compr₂ T.map = B.compl₁₂ T.map T.map := by
    refine LinearMap.ext_on (frame_peirce_span F) fun u hu => ?_
    refine LinearMap.ext_on (frame_peirce_span F) fun v hv => ?_
    change T.map (u * v) = B (T.map u) (T.map v)
    rw [hB]
    exact matrix_on_generators S H E hE T u hu v hv
  change ((jmulₗ J).compr₂ T.map) x y = _
  rw [h, LinearMap.compl₁₂_apply, hB]

end TwoCopies.ProofReady
