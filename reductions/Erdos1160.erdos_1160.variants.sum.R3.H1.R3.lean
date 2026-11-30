import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A direct large-deficit bound from the general-order estimate

Li--Qiao, arXiv:2610.14509v3, Corollary 1.2, gives
  g(n) <= n^(2*mu(n)^2/27 + O(mu(n))),
where mu(n) is the largest exponent in the prime factorization of n.
After raising to the 27th power, this yields an absolute C with
  g(n)^27 <= n^(2*mu(n)^2 + C*mu(n)).

For n = 2^a*q with q odd, mu(n) <= a + mu(q).  The H1 interface below
is the resulting (slightly weakened) cofactor form of that corollary.
For q < 2^r odd, 2^11 <= 3^7 gives 11*mu(q) <= 7*r.

Higman's explicit class-two family gives
  2^(2*m^3) <= g(2^m)^27 * 2^(12*m^2).

These two bounds alone yield the large-deficit estimate.  In particular,
this route does not need the mixed-Sylow hypothesis H3 of the older
R3.H1.R1 reduction.  The Li--Qiao estimate remains an external input;
it is not introduced here as a Lean axiom.
-/

open Filter Finset Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R3

/-- Largest prime exponent, with value zero for q=1. -/
def mu (q : ℕ) : ℕ := q.primeFactors.sup q.factorization

/-- Cofactor form of Li--Qiao Corollary 1.2, using mu(2^a*q) <= a+mu(q). -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ a q : ℕ, Odd q → 0 < q →
    g (2^a*q)^27 ≤
      (2^a*q)^(2*(a + mu q)^2 + C*(a + mu q))

/-- Pointwise Higman lower bound, with the quadratic loss from the explicit family. -/
def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m →
    2^(2*m^3) ≤ g (2^m)^27 * 2^(12*m^2)

private lemma max_odd_factorization_le {q r : ℕ}
    (hq : 0 < q) (ho : Odd q) (hqr : q < 2^r) :
    11 * mu q ≤ 7 * r := by
  apply Finset.sup_le
  intro p hp
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp2 : 2 ≤ p := hprime.two_le
  have hpne : p ≠ 2 := by
    intro h
    exact ho.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hp)
  have hp3 : 3 ≤ p := by omega
  let b := q.factorization p
  have hdiv : p^b ∣ q := Nat.ordProj_dvd q p
  have hpow : p^b ≤ 2^r :=
    (Nat.le_of_dvd hq hdiv).trans hqr.le
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2^(11*b) = (2^11)^b := pow_mul ..
    _ ≤ (p^7)^b :=
      Nat.pow_le_pow_left
        ((by decide : 2^11 ≤ (3:ℕ)^7).trans (Nat.pow_le_pow_left hp3 7)) _
    _ = (p^b)^7 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ (2^r)^7 := Nat.pow_le_pow_left hpow _
    _ = 2^(7*r) := by rw [← pow_mul, Nat.mul_comm]

/-- The endpoint exponent absorbs the cofactor count once the 2-adic
deficit r is at least 11(C+40).  The key saving is r-mu(q) >= 4r/11. -/
private lemma exponent_budget {a r C v : ℕ}
    (hv : 11*v ≤ 7*r) (hr : 11*(C+40) ≤ r) :
    27*(a+r) + (a+r)*(2*(a+v)^2 + C*(a+v)) +
      12*(a+r)^2 ≤ 2*(a+r)^3 := by
  let m := a+r
  let u := a+v
  let d := r-v
  have hvle : v ≤ r := by omega
  have hd : v+d = r := Nat.sub_add_cancel hvle
  have hu : u ≤ m := by dsimp [u,m]; omega
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hmdecomp : u+d = m := by dsimp [u,d,m]; omega
  have hgap : 4*r ≤ 11*d := by omega
  have hmargin : C+39 ≤ 2*d := by omega
  have hcost0 : C*u ≤ C*m := Nat.mul_le_mul_left C hu
  have hcost1 : 12*m+27 ≤ 39*m := by nlinarith
  have hcost2 : C*u+12*m+27 ≤ (C+39)*m := by
    calc
      C*u+12*m+27 ≤ C*m+39*m := Nat.add_le_add hcost0 hcost1
      _ = (C+39)*m := by ring
  have hcost3 : C*u+12*m+27 ≤ 2*d*m :=
    hcost2.trans (Nat.mul_le_mul_right m hmargin)
  have hplus : m ≤ m+u := by omega
  have hgapprod : 2*d*m^2 ≤ 2*m*d*(m+u) := by
    calc
      2*d*m^2 = (2*m*d)*m := by ring
      _ ≤ (2*m*d)*(m+u) := Nat.mul_le_mul_left (2*m*d) hplus
      _ = 2*m*d*(m+u) := by ring
  have hgapidentity : d*(m+u)+u^2 = m^2 := by
    rw [← hmdecomp]
    ring
  have hcostmul : m*(C*u+12*m+27) ≤ 2*d*m^2 := by
    calc
      m*(C*u+12*m+27) ≤ m*(2*d*m) := Nat.mul_le_mul_left m hcost3
      _ = 2*d*m^2 := by ring
  have htotal : m*(C*u+12*m+27)+2*m*u^2 ≤ 2*m^3 := by
    calc
      m*(C*u+12*m+27)+2*m*u^2
          ≤ 2*d*m^2+2*m*u^2 :=
            Nat.add_le_add_right hcostmul _
      _ ≤ 2*m*d*(m+u)+2*m*u^2 :=
            Nat.add_le_add_right hgapprod _
      _ = 2*m*(d*(m+u)+u^2) := by ring
      _ = 2*m*m^2 := by rw [hgapidentity]
      _ = 2*m^3 := by ring
  have htarget :
      27*m + m*(2*u^2+C*u)+12*m^2 ≤ 2*m^3 := by
    calc
      27*m + m*(2*u^2+C*u)+12*m^2
          = m*(C*u+12*m+27)+2*m*u^2 := by ring
      _ ≤ 2*m^3 := htotal
  simpa [m,u] using htarget

/-- Direct large-deficit estimate from the all-order cofactor bound and
Higman's lower bound; no mixed-Sylow assembly estimate is needed. -/
theorem large_deficit_of_general_bound {C : ℕ}
    (count : ∀ a q : ℕ, Odd q → 0 < q →
      g (2^a*q)^27 ≤
        (2^a*q)^(2*(a + mu q)^2 + C*(a + mu q)))
    (lower : ∀ m : ℕ, 3 ≤ m →
      2^(2*m^3) ≤ g (2^m)^27 * 2^(12*m^2)) :
    ∃ R : ℕ, 0 < R ∧
      ∀ᶠ k : ℕ in atTop, ∀ n ∈ Ico 1 (2^(k+R)),
        ¬2^k ∣ n → 2^(k+R)*g n ≤ g (2^(k+R)) := by
  let R := 11*(C+40)
  refine ⟨R, by dsimp [R]; omega, Filter.eventually_atTop.mpr ⟨3, ?_⟩⟩
  intro k hk n hn hdiv
  obtain ⟨hnpos,hnlt⟩ := mem_Ico.mp hn
  obtain ⟨a,q,hodd,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have ha : a < k := by
    by_contra! h
    exact hdiv ((Nat.pow_dvd_pow 2 h).trans (dvd_mul_right _ _))
  let r := k+R-a
  have hsum : a+r = k+R := by dsimp [r]; omega
  have hR : R ≤ r := by dsimp [r]; omega
  rw [← hsum] at hnlt ⊢
  have hq : q < 2^r := by
    rw [pow_add] at hnlt
    exact Nat.lt_of_mul_lt_mul_left hnlt
  have hqpos : 0 < q := by obtain ⟨t,ht⟩ := hodd; omega
  have hmu : 11*mu q ≤ 7*r := max_odd_factorization_le hqpos hodd hq
  let m := a+r
  let u := a+mu q
  have hm : 3 ≤ m := by dsimp [m]; omega
  have hbudget := exponent_budget (a := a) (r := r) (C := C) (v := mu q)
    hmu (by dsimp [R] at hR ⊢; omega)
  have hcount := count a q hodd hqpos
  have hnle : 2^a*q ≤ 2^m := by
    dsimp [m]
    exact le_of_lt hnlt
  have hupper :
      g (2^a*q)^27 ≤ 2^(m*(2*u^2+C*u)) := by
    calc
      g (2^a*q)^27 ≤ (2^a*q)^(2*u^2+C*u) := by
        simpa [u] using hcount
      _ ≤ (2^m)^(2*u^2+C*u) := Nat.pow_le_pow_left hnle _
      _ = 2^(m*(2*u^2+C*u)) := by rw [← pow_mul]
  have hlow := lower m hm
  have hscaled :
      (2^m*g (2^a*q))^27 * 2^(12*m^2) ≤
        g (2^m)^27 * 2^(12*m^2) := by
    calc
      (2^m*g (2^a*q))^27 * 2^(12*m^2)
          = 2^(27*m+12*m^2) * g (2^a*q)^27 := by
              rw [mul_pow, ← pow_mul, ← pow_add]
              ring
      _ ≤ 2^(27*m+12*m^2) * 2^(m*(2*u^2+C*u)) :=
        Nat.mul_le_mul_left _ hupper
      _ = 2^(27*m + m*(2*u^2+C*u) + 12*m^2) := by
        rw [← pow_add]
        congr 1
        ring
      _ ≤ 2^(2*m^3) :=
        Nat.pow_le_pow_right (by decide) hbudget
      _ ≤ g (2^m)^27 * 2^(12*m^2) := hlow
  have hpow : (2^m*g (2^a*q))^27 ≤ g (2^m)^27 :=
    Nat.le_of_mul_le_mul_right hscaled (Nat.two_pow_pos _)
  exact (Nat.pow_le_pow_iff_left (by decide : 27 ≠ 0)).mp hpow

/-- The direct all-order estimate discharges H1 of the top-level R3 reduction. -/
theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_variants_sum_R3.H1 := by
  rintro ⟨C,count⟩ lower
  exact large_deficit_of_general_bound count lower

end OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R3
