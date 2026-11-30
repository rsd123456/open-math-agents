import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1

/-!
# Sharp dyadic comparison input

The first input is the consequence of Li--Qiao, arXiv:2610.14509v3,
Theorem 1.1, specialized to p = 2.  Their estimate
  log_2 g(2^a) <= (2/27) a^3 - (4/9) a^2 + O(a)
has an absolute implied constant.  After multiplying the exponent by 27,
discarding the negative quadratic term, and absorbing the finitely many
initial exponents, it gives the uniform natural-number inequality below.

The second input is Higman's lower bound, formalized by
Erdos1160Growth.SharpFamily.higman_lower_all in the existing
R1.H2.R1.H1 proof file:
  2^(2*m^3) <= g(2^m)^27 * 2^(12*m^2), for every m >= 3.

The proof here is only the elementary bridge from these two group-count
bounds to the dyadic comparison required by R3.H1.R1.  It does not add
either group-enumeration theorem as a Lean axiom.
-/

open Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H1_R1

/-- Li--Qiao's sharp prime-power upper bound, weakened to a convenient
integer-exponent estimate at the prime 2. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ a : ℕ,
    g (2^a)^27 ≤ 2^(2*a^3 + A*(a+1)^2)

/-- The pointwise Higman lower bound with the exact quadratic loss used
by the dyadic comparison. -/
def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m →
    2^(2*m^3) ≤ g (2^m)^27 * 2^(12*m^2)

/-- The two sharp prime-power estimates imply the dyadic input of R3.H1.R1. -/
theorem main :
    H1 → H2 →
      OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1.H1 := by
  rintro ⟨A, hupper⟩ hlower
  exact ⟨A + 12,
    OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1.dyadic_comparison
      g hlower hupper⟩

end OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H1_R1
