module

public import SequentialRules.RigidProof
public import SequentialRules.Master.Connectivity
public import SequentialRules.Master.Phase
public import SequentialRules.Split.Adjacency.FrameAdjacency
public import SequentialRules.Split.Classification.Matrix
public import SequentialRules.Split.Classification.SingularTwist

@[expose] public section

noncomputable section
open scoped BigOperators
open EuclideanJordan
namespace SequentialRules
variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

/-- per_frame_complex: prop:per-frame(ii). A unique real twist parameter works throughout each complex frame. -/
theorem per_frame_complex (P : SequentialProduct J) {n : ℕ} (M : ComplexModel J n) (hn : 3 ≤ n) (F : JordanFrame J n) : ∃! t : ℝ, FrameTwist M P F t := by
  obtain ⟨U, hU⟩ := Master.complex_frame_basis M F
  obtain ⟨χ, D, _, _, _, hAgree, _, hExp, hDer, hFix, hBlock⟩ := homomorphism P F
  have hD : Master.FrameDifferential F D := ⟨hDer, hFix, hBlock⟩
  obtain ⟨t, ht⟩ := Master.complex_coordinate_generator M F hn U hU D hD
  have hTw : FrameTwist M P F t := by
    intro a b ha hi hd hb
    obtain ⟨r, hr, rfl⟩ := Master.frame_log_parameters F a ha hi hd
    apply Master.phase_to_twist M P (twistElt F r) ha hi t _ b hb
    intro x
    rw [← hAgree r hr x, hExp]
    exact Master.complex_generator_phase M F U hU D hD t ht r hr x
  exact ⟨t, hTw, fun s hs => Master.complex_frame_parameter_unique M P F hn U hU s t hs hTw⟩

/-- adjacent: lem:adjacent. Adjacent complex frames have equal parameters. -/
theorem adjacent (P : SequentialProduct J) {n : ℕ} (M : ComplexModel J n) (hn : 3 ≤ n) (F G : JordanFrame J n) (hFG : Adjacent F G) (s t : ℝ) (hs : FrameTwist M P F s) (ht : FrameTwist M P G t) : s = t := by
  exact SequentialRules.ThetaFrames.adjacent P M hn F G hFG s t hs ht

/-- frame_connectivity: lem:frame-connectivity. Ordered complex frames are connected by finitely many two-atom moves. -/
theorem frame_connectivity {n : ℕ} (M : ComplexModel J n) (hn : 2 ≤ n) (F G : JordanFrame J n) : Relation.ReflTransGen (fun A B : JordanFrame J n => Adjacent A B) F G := by
  exact Master.frame_connectivity M hn F G

/-- singular_twist: prop:singular, second clause. A fixed complex twist on invertibles extends to singular effects. -/
theorem singular_twist (P : SequentialProduct J) {n : ℕ} (M : ComplexModel J n) (t : ℝ) (h : ∀ a b, IsEffect a → StrictPositive a → IsEffect b → M.map (P.sp a b) = twistFactor M t a*M.map b*(twistFactor M t a).conjTranspose) : Twist M t P.sp := by
  exact SequentialRules.Split.singular_twist P M t h

/-- complex_classification: thm:complex. Every complex product in rank at least three has exactly one global real twist. -/
theorem complex_classification (P : SequentialProduct J) {n : ℕ} (M : ComplexModel J n) (hn : 3 ≤ n) : ∃! t : ℝ, Twist M t P.sp := by
  obtain ⟨F, _⟩ := Master.complex_diagonal_frame M (1 : J)
  obtain ⟨t, ht, ht_unique⟩ := per_frame_complex P M hn F
  have hframes (G : JordanFrame J n) : FrameTwist M P G t := by
    have hconn := frame_connectivity M (by omega) F G
    induction hconn with
    | refl => exact ht
    | @tail G H _ hAdj ih =>
      obtain ⟨u, hu, _⟩ := per_frame_complex P M hn H
      rw [adjacent P M hn G H hAdj t u ih hu]
      exact hu
  refine ⟨t, SequentialRules.singular_twist P M t ?_, ?_⟩
  · intro a b ha hi hb
    obtain ⟨G, hG⟩ := Master.complex_diagonal_frame M a
    exact hframes G a b ha hi hG hb
  · intro u hu
    exact ht_unique u (fun a b ha _ _ hb => hu a b ha hb)

/-- twist_sufficiency: lem:twist-sufficiency. Every real t defines a full S1-S7 complex product, including at zero eigenvalues. -/
theorem twist_sufficiency {n : ℕ} (M : ComplexModel J n) (hn : 2 ≤ n) (t : ℝ) : ∃ P : SequentialProduct J, Twist M t P.sp := by
  exact SequentialRules.ProofSupply.twist_sufficiency M hn t


end SequentialRules
