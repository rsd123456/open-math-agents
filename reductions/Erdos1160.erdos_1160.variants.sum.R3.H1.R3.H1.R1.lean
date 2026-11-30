import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R3
import Mathlib.Data.Nat.Factorization.Basic

open Erdos1160
open OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R3

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R3_H1_R1

/-- The general-order form of Li--Qiao Corollary 1.2 after raising to the
27th power. The implied constant in O(mu(n)) is represented by C. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 0 < n →
    g n^27 ≤ n^(2*(mu n)^2 + C*mu n)

/-- The elementary cofactor-exponent inequality needed to pass from the
all-order estimate to the cofactor form. -/
def H2 : Prop :=
  ∀ a q : ℕ, 0 < q → mu (2^a*q) ≤ a + mu q

/-- Every prime-factor multiplicity is bounded by its maximum. -/
private lemma factorization_le_mu (n p : ℕ) :
    n.factorization p ≤ mu n := by
  by_cases hp : p ∈ n.primeFactors
  · exact Finset.le_sup (f := n.factorization) hp
  · have hzero : n.factorization p = 0 := by
      by_contra hne
      exact hp (by
        simpa only [Nat.support_factorization] using
          (Finsupp.mem_support_iff.mpr hne))
    simp [hzero]

/-- The largest prime exponent of a product is at most the sum of the
largest prime exponents of its factors. -/
private lemma mu_mul_le {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    mu (x*y) ≤ mu x + mu y := by
  apply Finset.sup_le
  intro p hp
  have hfac : (x*y).factorization p =
      x.factorization p + y.factorization p := by
    simpa using congrArg (fun f : ℕ →₀ ℕ => f p) (Nat.factorization_mul hx hy)
  rw [hfac]
  exact Nat.add_le_add (factorization_le_mu x p) (factorization_le_mu y p)

/-- A prime power has no prime-factor exponent larger than its power. -/
private lemma mu_prime_power_le {p a : ℕ} (hp : p.Prime) :
    mu (p^a) ≤ a := by
  apply Finset.sup_le
  intro q hq
  rw [Nat.Prime.factorization_pow hp]
  by_cases h : q = p
  · subst q
    simp
  · simp [h]

/-- A direct proof of H2, using multiplicativity of prime factorization. -/
lemma mu_dyadic_cofactor_le (a q : ℕ) (hq : 0 < q) :
    mu (2^a*q) ≤ a + mu q := by
  have hpow : 0 < 2^a := Nat.pow_pos (by decide : 0 < 2)
  calc
    mu (2^a*q) ≤ mu (2^a) + mu q :=
      mu_mul_le (Nat.ne_of_gt hpow) (Nat.ne_of_gt hq)
    _ ≤ a + mu q :=
      Nat.add_le_add_right (mu_prime_power_le (p := 2) (a := a) Nat.prime_two) _

/-- The all-order Li--Qiao interface and H2 imply the cofactor interface
used by the direct large-deficit estimate. The Li--Qiao input remains
external; it is not introduced as a Lean axiom. -/
theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R3.H1 := by
  rintro ⟨C, hcount⟩ hmu_bound
  refine ⟨C, fun a q _hodd hq => ?_⟩
  have hnpos : 0 < 2^a*q :=
    Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) hq
  have hmu := hmu_bound a q hq
  have hsq : (mu (2^a*q))^2 ≤ (a + mu q)^2 :=
    Nat.pow_le_pow_left hmu 2
  have hlin : C*mu (2^a*q) ≤ C*(a+mu q) :=
    Nat.mul_le_mul_left C hmu
  have hexp :
      2*(mu (2^a*q))^2 + C*mu (2^a*q) ≤
        2*(a+mu q)^2 + C*(a+mu q) :=
    Nat.add_le_add (Nat.mul_le_mul_left 2 hsq) hlin
  calc
    g (2^a*q)^27 ≤ (2^a*q)^(2*(mu (2^a*q))^2 + C*mu (2^a*q)) :=
      hcount (2^a*q) hnpos
    _ ≤ (2^a*q)^(2*(a+mu q)^2 + C*(a+mu q)) :=
      Nat.pow_le_pow_right hnpos hexp

end OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R3_H1_R1
