import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Finset Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R3

/-- Cofactor form of the all-order estimate: Li--Qiao, Corollary 1.2,
combined with mu(2^a*q) <= a+mu(q). -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ a q : ℕ, Odd q → 0 < q →
    g (2^a*q)^27 ≤ (2^a*q)^(2*(a+mu q)^2+C*(a+mu q))

/-- Pointwise Higman lower bound at powers of two. -/
def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m →
    2^(2*m^3) ≤ g (2^m)^27 * 2^(12*m^2)

/-- The residual fixed-cofactor problem when the effective odd deficit is
smaller than C+13. For each fixed pair (r,q) this is an eventual statement. -/
def H3 : Prop :=
  ∀ C r q : ℕ, Odd q → 0 < r → 0 < q → q < 2^r → r < C+13 →
    ∀ᶠ k : ℕ in atTop, 2^(k+r)*g (2^k*q) ≤ g (2^(k+r))

/-- For odd q below 2^r, the largest exponent in its prime factorization
satisfies 11*mu(q) <= 7*r. -/
private lemma max_odd_factorization_le {q r : ℕ}
    (hq : 0 < q) (ho : Odd q) (hqr : q < 2^r) :
    11*mu q ≤ 7*r := by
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

/-- Holding q fixed, the cubic saving eventually absorbs the quadratic
cofactor and Higman costs once 4*(r-mu(q)) >= C+13. -/
private lemma fixed_budget {a r C v d : ℕ}
    (hd : v+d=r) (hcoef : C+13 ≤ 4*d)
    (hK : max 0 (C*v+12*r+27-2*d*(r+v)) ≤ a) :
    27*(a+r)+(a+r)*(2*(a+v)^2+C*(a+v))+12*(a+r)^2 ≤
      2*(a+r)^3 := by
  let m := a+r
  let u := a+v
  let B := 2*d*(r+v)
  let X := C*v+12*r+27
  let K := max 0 (X-B)
  have hconst : X ≤ B+K := by
    change X ≤ B+max 0 (X-B)
    omega
  have hconst' : X ≤ B+a := by omega
  have hcoefmul : (C+13)*a ≤ 4*d*a :=
    Nat.mul_le_mul_right a hcoef
  have hlinear : C*u+12*m+27 ≤ 2*d*(m+u) := by
    calc
      C*u+12*m+27 = (C+12)*a+X := by dsimp [u,m,X]; ring
      _ ≤ (C+12)*a+(B+a) := Nat.add_le_add_left hconst' _
      _ = (C+13)*a+B := by ring
      _ ≤ 4*d*a+B := Nat.add_le_add_right hcoefmul _
      _ = 2*d*(m+u) := by dsimp [m,u,B]; ring
  have hdecomp : u+d=m := by dsimp [u,m]; omega
  have hidentity : d*(m+u)+u^2=m^2 := by
    rw [← hdecomp]
    ring
  have hprod : m*(C*u+12*m+27) ≤ 2*m*d*(m+u) := by
    calc
      m*(C*u+12*m+27) ≤ m*(2*d*(m+u)) :=
        Nat.mul_le_mul_left m hlinear
      _ = 2*m*d*(m+u) := by ring
  have htotal :
      m*(C*u+12*m+27)+2*m*u^2 ≤ 2*m^3 := by
    calc
      _ ≤ 2*m*d*(m+u)+2*m*u^2 :=
        Nat.add_le_add_right hprod _
      _ = 2*m*(d*(m+u)+u^2) := by ring
      _ = 2*m*m^2 := by rw [hidentity]
      _ = 2*m^3 := by ring
  have htarget :
      27*m+m*(2*u^2+C*u)+12*m^2 ≤ 2*m^3 := by
    calc
      27*m+m*(2*u^2+C*u)+12*m^2
          = m*(C*u+12*m+27)+2*m*u^2 := by ring
      _ ≤ 2*m^3 := htotal
  simpa [m,u] using htarget

/-- Large effective odd deficits in the fixed-cofactor range follow from
the same Li--Qiao/Higman comparison as the large-deficit branch. -/
private theorem large_effective_deficit {C : ℕ}
    (count : ∀ a q : ℕ, Odd q → 0 < q →
      g (2^a*q)^27 ≤ (2^a*q)^(2*(a+mu q)^2+C*(a+mu q)))
    (lower : ∀ m : ℕ, 3 ≤ m →
      2^(2*m^3) ≤ g (2^m)^27 * 2^(12*m^2))
    (r q : ℕ) (hodd : Odd q) (hr : 0 < r) (hq : 0 < q)
    (hqr : q < 2^r) (hlarge : C+13 ≤ r) :
    ∀ᶠ k : ℕ in atTop, 2^(k+r)*g (2^k*q) ≤ g (2^(k+r)) := by
  let v := mu q
  have hv : 11*v ≤ 7*r := by
    dsimp [v]
    exact max_odd_factorization_le hq hodd hqr
  have hvle : v ≤ r := by omega
  let d := r-v
  have hd : v+d=r := Nat.sub_add_cancel hvle
  have hgap : 4*r ≤ 11*d := by dsimp [d]; omega
  have hcoef : C+13 ≤ 4*d := by
    dsimp [d] at hgap ⊢
    nlinarith only [hgap,hlarge,Nat.zero_le r,Nat.zero_le d]
  let B := 2*d*(r+v)
  let X := C*v+12*r+27
  let K := max 0 (X-B)
  refine Filter.eventually_atTop.mpr ⟨max 3 K, ?_⟩
  intro k hk
  have hk3 : 3 ≤ k := le_trans (Nat.le_max_left 3 K) hk
  have hkK : K ≤ k := le_trans (Nat.le_max_right 3 K) hk
  let m := k+r
  let u := k+v
  have hbudget := fixed_budget (a := k) (r := r) (C := C)
    (v := v) (d := d) hd hcoef hkK
  have hbase : 2^k*q ≤ 2^m := by
    dsimp [m]
    rw [pow_add]
    exact Nat.mul_le_mul_left _ hqr.le
  have hcount := count k q hodd hq
  have hupper : g (2^k*q)^27 ≤ 2^(m*(2*u^2+C*u)) := by
    calc
      g (2^k*q)^27 ≤ (2^k*q)^(2*u^2+C*u) := by
        simpa [u] using hcount
      _ ≤ (2^m)^(2*u^2+C*u) := Nat.pow_le_pow_left hbase _
      _ = 2^(m*(2*u^2+C*u)) := by rw [← pow_mul]
  have hm : 3 ≤ m := by dsimp [m]; omega
  have hlow := lower m hm
  have hscaled :
      (2^m*g (2^k*q))^27 * 2^(12*m^2) ≤
        g (2^m)^27 * 2^(12*m^2) := by
    calc
      (2^m*g (2^k*q))^27 * 2^(12*m^2)
          = 2^(27*m+12*m^2) * g (2^k*q)^27 := by
              rw [mul_pow, ← pow_mul, ← pow_add]
              ring
      _ ≤ 2^(27*m+12*m^2) * 2^(m*(2*u^2+C*u)) :=
        Nat.mul_le_mul_left _ hupper
      _ = 2^(27*m+m*(2*u^2+C*u)+12*m^2) := by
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

/-- Removing the 2-adic part of q leaves an odd cofactor s and an effective
deficit r-v₂(q). Only the finitely many small effective deficits remain. -/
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
    by_cases hlarge : C+13 ≤ rr
    · exact large_effective_deficit count lower rr s hodd hr' hspos hqr' hlarge
    · exact small C rr s hodd hr' hspos hqr' (by omega)
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.mp hlargeOrSmall
  refine Filter.eventually_atTop.mpr ⟨K, fun k hk => ?_⟩
  have h := hK (k+e) (by omega)
  have hsum' : (k+e)+rr=k+r := by omega
  rw [hsum',← hbase] at h
  exact h

end OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R3
