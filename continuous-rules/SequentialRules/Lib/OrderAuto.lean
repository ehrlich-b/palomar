module

public import SequentialRules.Definitions
public import EuclideanJordan.OrderAuto

@[expose] public section


/-! The square cone and unital order automorphisms of a finite-dimensional EJA. -/

namespace SequentialRules

open EuclideanJordan

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

/-- Positivity agrees with the sums-of-squares cone from EuclideanJordan. -/
theorem positive_iff_isSoS (a : J) : Positive a ↔ IsSoS (jmulₗ J) a := by
  rw [isSoS_iff_exists_sq jmulₗ_comm jmulₗ_jordan jmulₗ_formallyReal
    jmulₗ_inner_assoc (1 : J) jmulₗ_one_mul]
  exact exists_congr fun _ => eq_comm

end SequentialRules
