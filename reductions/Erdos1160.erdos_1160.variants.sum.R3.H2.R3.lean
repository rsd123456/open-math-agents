import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Filter Finset Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R3

/-- The all-order Li--Qiao Corollary 1.2 interface, with its O(mu(n))
constant made explicit. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 0 < n →
    g n^27 ≤ n^(2*((n.primeFactors.sup n.factorization))^2+C*(n.primeFactors.sup n.factorization))

/-- Pointwise Higman lower bound at powers of two. -/
def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m →
    2^(2*m^3) ≤ g (2^m)^27 * 2^(12*m^2)

/-- Residual small fixed cofactors. This is a finite family for each fixed C:
1 <= r <= floor((C+12)/4), and q is odd with 1 <= q < 2^r. -/
def H3 : Prop :=
  ∀ C r q : ℕ, Odd q → 0 < r → 0 < q → q < 2^r →
    4*r < C+13 →
    ∀ᶠ k : ℕ in atTop, 2^(k+r)*g (2^k*q) ≤ g (2^(k+r))

/-- Every prime-factor multiplicity is bounded by its maximum. -/
lemma factorization_le_mu (n p : ℕ) :
    n.factorization p ≤ (n.primeFactors.sup n.factorization) := by
  by_cases hp : p ∈ n.primeFactors
  · exact Finset.le_sup (f := n.factorization) hp
  · have hzero : n.factorization p = 0 := by
      by_contra hne
      exact hp (by
        simpa only [Nat.support_factorization] using
          (Finsupp.mem_support_iff.mpr hne))
    simp [hzero]

/-- Since q is odd, the prime 2 is absent from its factorization.
Once a >= mu(q), no prime exponent of 2^a*q exceeds a. -/
private lemma mu_dyadic_cofactor_le {a q : ℕ}
    (hq : Odd q) (hmu : (q.primeFactors.sup q.factorization) ≤ a) :
    ((2^a*q).primeFactors.sup (2^a*q).factorization) ≤ a := by
  have hpow : 2^a ≠ 0 := by positivity
  have hq0 : q ≠ 0 := hq.pos.ne'
  have hfac (p : ℕ) : (2^a*q).factorization p =
      (2^a).factorization p + q.factorization p := by
    simpa using congrArg (fun f : ℕ →₀ ℕ => f p)
      (Nat.factorization_mul hpow hq0)
  have hq2 : q.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hq.not_two_dvd_nat
  apply Finset.sup_le
  intro p hp
  rw [hfac p, Nat.Prime.factorization_pow Nat.prime_two]
  by_cases hp2 : p = 2
  · subst p
    simp [hq2]
  · have hpowzero : (Finsupp.single 2 a : ℕ →₀ ℕ) p = 0 := by
      simp [hp2]
    rw [hpowzero, zero_add]
    exact (factorization_le_mu q p).trans hmu

/-- The exponent comparison after using the exact coprime-factor support:
mu(2^k*q) <= k for all k >= mu(q). The leading quadratic saving is
4*r-C-12, so 4*r >= C+13 is sufficient. -/
private lemma fixed_budget {k r C : ℕ}
    (hcoef : C+13 ≤ 4*r)
    (hconst : 12*r+27 ≤ 2*r^2+k) :
    27*(k+r)+(k+r)*(2*k^2+C*k)+12*(k+r)^2 ≤ 2*(k+r)^3 := by
  have hcoefmul : (C+13)*k ≤ 4*r*k :=
    Nat.mul_le_mul_right k hcoef
  have hmid : 2*k^2+C*k+27+12*(k+r) ≤ 2*(k+r)^2 := by
    nlinarith only [hcoefmul,hconst]
  calc
    27*(k+r)+(k+r)*(2*k^2+C*k)+12*(k+r)^2
        = (k+r)*(2*k^2+C*k+27+12*(k+r)) := by ring
    _ ≤ (k+r)*(2*(k+r)^2) := Nat.mul_le_mul_left (k+r) hmid
    _ = 2*(k+r)^3 := by ring

/-- For a fixed odd q, the Li--Qiao all-order bound and Higman's lower
bound prove the desired weighted comparison whenever 4*r >= C+13. -/
private theorem large_effective_deficit {C : ℕ}
    (count : ∀ n : ℕ, 0 < n →
      g n^27 ≤ n^(2*((n.primeFactors.sup n.factorization))^2+C*(n.primeFactors.sup n.factorization)))
    (lower : ∀ m : ℕ, 3 ≤ m →
      2^(2*m^3) ≤ g (2^m)^27 * 2^(12*m^2))
    (r q : ℕ) (hodd : Odd q) (hr : 0 < r) (hq : 0 < q)
    (hqr : q < 2^r) (hcoef : C+13 ≤ 4*r) :
    ∀ᶠ k : ℕ in atTop, 2^(k+r)*g (2^k*q) ≤ g (2^(k+r)) := by
  let K := max ((q.primeFactors.sup q.factorization)) (max 3 (12*r+27-2*r^2))
  refine Filter.eventually_atTop.mpr ⟨K, ?_⟩
  intro k hk
  have hmuq : (q.primeFactors.sup q.factorization) ≤ k :=
    (Nat.le_max_left _ _).trans hk
  have hsub : 12*r+27-2*r^2 ≤ k :=
    (Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans hk)
  have hk3 : 3 ≤ k :=
    (Nat.le_max_left 3 (12*r+27-2*r^2)).trans
      ((Nat.le_max_right (q.primeFactors.sup q.factorization)
        (max 3 (12*r+27-2*r^2))).trans hk)
  have hconst : 12*r+27 ≤ 2*r^2+k := by omega
  have hmu : ((2^k*q).primeFactors.sup (2^k*q).factorization) ≤ k := mu_dyadic_cofactor_le hodd hmuq
  have hnpos : 0 < 2^k*q :=
    Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) hq
  have hsq : (((2^k*q).primeFactors.sup (2^k*q).factorization))^2 ≤ k^2 :=
    Nat.pow_le_pow_left hmu 2
  have hlin : C*((2^k*q).primeFactors.sup (2^k*q).factorization) ≤ C*k :=
    Nat.mul_le_mul_left C hmu
  have hexp :
      2*(((2^k*q).primeFactors.sup (2^k*q).factorization))^2+C*((2^k*q).primeFactors.sup (2^k*q).factorization) ≤ 2*k^2+C*k :=
    Nat.add_le_add (Nat.mul_le_mul_left 2 hsq) hlin
  have hcount := count (2^k*q) hnpos
  have hupper0 : g (2^k*q)^27 ≤ (2^k*q)^(2*k^2+C*k) := by
    calc
      g (2^k*q)^27 ≤
          (2^k*q)^(2*(((2^k*q).primeFactors.sup (2^k*q).factorization))^2+C*((2^k*q).primeFactors.sup (2^k*q).factorization)) := hcount
      _ ≤ (2^k*q)^(2*k^2+C*k) :=
        Nat.pow_le_pow_right hnpos hexp
  let m := k+r
  have hbase : 2^k*q ≤ 2^m := by
    dsimp [m]
    rw [pow_add]
    exact Nat.mul_le_mul_left _ hqr.le
  have hupper :
      g (2^k*q)^27 ≤ 2^(m*(2*k^2+C*k)) := by
    calc
      g (2^k*q)^27 ≤ (2^k*q)^(2*k^2+C*k) := hupper0
      _ ≤ (2^m)^(2*k^2+C*k) := Nat.pow_le_pow_left hbase _
      _ = 2^(m*(2*k^2+C*k)) := by rw [← pow_mul]
  have hm : 3 ≤ m := by
    dsimp [m]
    omega
  have hbudget := fixed_budget hcoef hconst
  have hlow := lower m hm
  have hscaled :
      (2^m*g (2^k*q))^27 * 2^(12*m^2) ≤
        g (2^m)^27 * 2^(12*m^2) := by
    calc
      (2^m*g (2^k*q))^27 * 2^(12*m^2)
          = 2^(27*m+12*m^2) * g (2^k*q)^27 := by
              rw [mul_pow, ← pow_mul, ← pow_add]
              ring
      _ ≤ 2^(27*m+12*m^2) * 2^(m*(2*k^2+C*k)) :=
        Nat.mul_le_mul_left _ hupper
      _ = 2^(27*m+m*(2*k^2+C*k)+12*m^2) := by
        rw [← pow_add]
        congr 1
        ring
      _ ≤ 2^(2*m^3) :=
        Nat.pow_le_pow_right (by decide) hbudget
      _ ≤ g (2^m)^27 * 2^(12*m^2) := hlow
  have hpow : (2^m*g (2^k*q))^27 ≤ g (2^m)^27 :=
    Nat.le_of_mul_le_mul_right hscaled (Nat.two_pow_pos _)
  have hroot := (Nat.pow_le_pow_iff_left (by decide : 27 ≠ 0)).mp hpow
  simpa [m] using hroot

/-- Strip the 2-adic part of q. For odd s, only the finite residual range
4*r < C+13 remains; all larger effective deficits follow from Li--Qiao
and the pointwise Higman lower bound. -/
theorem main : H1 → H2 → H3 → OMA.R_Erdos1160_erdos_1160_variants_sum_R3.H2 := by
  rintro ⟨C,count⟩ lower small r q hr hq hqr
  obtain ⟨e,s,hodd,hqeq⟩ := Nat.exists_eq_two_pow_mul_odd hq.ne'
  have hspos : 0 < s := by
    obtain ⟨t,ht⟩ := hodd
    omega
  have hepow : 2^e < 2^r := by
    calc
      2^e ≤ 2^e*s := Nat.le_mul_of_pos_right _ hspos
      _ = q := hqeq.symm
      _ < 2^r := hqr
  have her : e < r :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hepow
  let rr := r-e
  have hr' : 0 < rr := by dsimp [rr]; omega
  have hsum : e+rr=r := by dsimp [rr]; omega
  have hpow : 2^r=2^e*2^rr := by rw [← hsum, pow_add]
  have hqr' : s < 2^rr := by
    rw [hqeq,hpow] at hqr
    exact Nat.lt_of_mul_lt_mul_left hqr
  have hbase : 2^k*q=2^(k+e)*s := by
    calc
      2^k*q = 2^k*(2^e*s) := by rw [hqeq]
      _ = (2^k*2^e)*s := by ring
      _ = 2^(k+e)*s := by rw [← pow_add]
  have hlargeOrSmall :
      ∀ᶠ j : ℕ in atTop, 2^(j+rr)*g (2^j*s) ≤ g (2^(j+rr)) := by
    by_cases hlarge : C+13 ≤ 4*rr
    · exact large_effective_deficit count lower rr s hodd hr' hspos hqr' hlarge
    · exact small C rr s hodd hr' hspos hqr' (by omega)
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.mp hlargeOrSmall
  refine Filter.eventually_atTop.mpr ⟨K, fun k hk => ?_⟩
  have h := hK (k+e) (by omega)
  have hsum' : (k+e)+rr=k+r := by omega
  rw [hsum',← hbase] at h
  exact h

end OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R3