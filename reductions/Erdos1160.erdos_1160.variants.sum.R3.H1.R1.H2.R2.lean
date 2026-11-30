import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Odd-order count from the general Li--Qiao bound

Li--Qiao, arXiv:2610.14509v3, Corollary 1.2 gives, uniformly for all
positive orders n,
  f(n) <= n^( (2/27) * mu(n)^2 + O(mu(n)) ),
where mu(n) is the largest exponent in the prime factorization of n and
mu(1)=0.  After raising to the 27th power and enlarging the absolute
constant, this gives H1 below.

For odd q, every prime divisor is at least 3.  The elementary comparison
2^11 <= 3^7 therefore gives 11*mu(q) <= 7*r whenever q < 2^r.
Consequently the leading exponent 2*mu(q)^2*r is at most 98*r^3/121.
The remaining linear-in-mu term contributes at most (7/11)(C+1)r^2.
The cubic gap absorbs this for r >= 4(C+1), and the bounded residual range
is absorbed by D = 16(C+1)^3.  This proves the odd-order input H2 of R3.H1.R1 from the general-order
corollary, without separately formalizing the repository's Feit--Thompson /
prime-profile reduction. The published proof of Corollary 1.2 itself uses
Pyber's prescribed-Sylow estimate; that result is therefore part of this
external input, not eliminated mathematically.

The Li--Qiao estimate is an external mathematical input; this reduction
does not introduce it as a Lean axiom.
-/

open Erdos1160 Finset

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R2

/-- The natural-number form of Li--Qiao Corollary 1.2. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ q : ℕ, 0 < q →
    g q^27 ≤ q^(2*(q.primeFactors.sup q.factorization)^2 +
      C*(q.primeFactors.sup q.factorization))

private lemma max_odd_factorization_le {q r : ℕ}
    (hq : 0 < q) (ho : Odd q) (hqr : q < 2^r) :
    11 * (q.primeFactors.sup q.factorization) ≤ 7 * r := by
  apply Finset.sup_le
  intro p hp
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp2 : 2 ≤ p := hprime.two_le
  have hpne : p ≠ 2 := by
    intro h
    exact ho.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hp)
  have hp3 : 3 ≤ p := by omega
  let a := q.factorization p
  have hdiv : p^a ∣ q := Nat.ordProj_dvd q p
  have hpow : p^a ≤ 2^r :=
    (Nat.le_of_dvd hq hdiv).trans hqr.le
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2^(11*a) = (2^11)^a := pow_mul ..
    _ ≤ (p^7)^a :=
      Nat.pow_le_pow_left
        ((by decide : 2^11 ≤ (3:ℕ)^7).trans (Nat.pow_le_pow_left hp3 7)) _
    _ = (p^a)^7 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ (2^r)^7 := Nat.pow_le_pow_left hpow _
    _ = 2^(7*r) := by rw [← pow_mul, Nat.mul_comm]

private lemma odd_exponent_budget {C μ r : ℕ}
    (hμ : 11*μ ≤ 7*r) :
    r*(2*μ^2 + (C+1)*μ) ≤ r^3 + 16*(C+1)^3 := by
  let K := C+1
  have hμle : μ ≤ r := by omega
  have hsquare : 121*μ^2 ≤ 49*r^2 := by
    have h := Nat.pow_le_pow_left hμ 2
    nlinarith [h]
  have hmain_small : r*(2*μ^2) ≤ r^3 := by
    have h' : 2*μ^2 ≤ r^2 := by nlinarith [hsquare]
    calc
      r*(2*μ^2) ≤ r*r^2 := Nat.mul_le_mul_left r h'
      _ = r^3 := by ring
  by_cases hlarge : 4*K ≤ r
  · have hmain_scaled : 121*(r*(2*μ^2)) ≤ 98*r^3 := by
      have h' : 242*μ^2 ≤ 98*r^2 := by nlinarith [hsquare]
      have hm := Nat.mul_le_mul_right r h'
      nlinarith [hm]
    have herr1 : 11*K*μ*r ≤ 7*K*r^2 := by
      have h := Nat.mul_le_mul_right (K*r) hμ
      nlinarith [h]
    have herr2 : 77*K*r^2 ≤ 23*r^3 := by
      have h := Nat.mul_le_mul_right (r^2) hlarge
      have h' := Nat.mul_le_mul_left 23 h
      nlinarith [h']
    have herr_scaled : 121*(K*μ*r) ≤ 23*r^3 := by
      nlinarith [herr1, herr2]
    have hsum :
        121*(r*(2*μ^2) + K*μ*r) ≤ 121*r^3 := by
      nlinarith [hmain_scaled, herr_scaled]
    have hfinal : r*(2*μ^2) + K*μ*r ≤ r^3 := by
      nlinarith [hsum]
    calc
      r*(2*μ^2 + (C+1)*μ) = r*(2*μ^2) + K*μ*r := by
        dsimp [K]
        ring
      _ ≤ r^3 := hfinal
      _ ≤ r^3 + 16*K^3 := Nat.le_add_left _ _
  · have hrsmall : r ≤ 4*K := by omega
    have herr : K*μ*r ≤ 16*K^3 := by
      have hmul : μ*r ≤ r^2 := by
        calc
          μ*r ≤ r*r := Nat.mul_le_mul_right r hμle
          _ = r^2 := by ring
      have hs : r^2 ≤ (4*K)^2 := Nat.pow_le_pow_left hrsmall 2
      calc
        K*μ*r = K*(μ*r) := by ring
        _ ≤ K*r^2 := Nat.mul_le_mul_left K hmul
        _ ≤ K*(4*K)^2 := Nat.mul_le_mul_left K hs
        _ = 16*K^3 := by ring
    have hfinal := Nat.add_le_add hmain_small herr
    calc
      r*(2*μ^2 + (C+1)*μ) = r*(2*μ^2) + K*μ*r := by
        dsimp [K]
        ring
      _ ≤ r^3 + 16*K^3 := hfinal

/-- The general group-count estimate gives the odd-order bound required by R3.H1.R1. -/
theorem main : H1 → OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1.H2 := by
  rintro ⟨C, hupper⟩
  refine ⟨16*(C+1)^3, ?_⟩
  intro q r hodd hqr
  have hq : 0 < q := by obtain ⟨u, hu⟩ := hodd; omega
  let μ := q.primeFactors.sup q.factorization
  have hμ : 11*μ ≤ 7*r := by
    dsimp [μ]
    exact max_odd_factorization_le hq hodd hqr
  let K := C+1
  have hC : C ≤ K := by dsimp [K]; omega
  have hmul : C*μ ≤ K*μ := Nat.mul_le_mul_right μ hC
  have hexp : 2*μ^2 + C*μ ≤ 2*μ^2 + K*μ := by omega
  have hbase : g q^27 ≤ q^(2*μ^2 + K*μ) := by
    have h := hupper q hq
    dsimp [μ] at h
    exact h.trans (Nat.pow_le_pow_right hq hexp)
  have hbudget := odd_exponent_budget C μ r hμ
  calc
    g q^27 ≤ q^(2*μ^2 + K*μ) := hbase
    _ ≤ (2^r)^(2*μ^2 + K*μ) := Nat.pow_le_pow_left hqr.le _
    _ = 2^(r*(2*μ^2 + K*μ)) := by rw [← pow_mul]
    _ ≤ 2^(r^3 + 16*K^3) :=
      Nat.pow_le_pow_right (by decide : 1 < 2) hbudget

end OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R2
