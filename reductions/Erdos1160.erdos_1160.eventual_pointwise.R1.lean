import FormalConjectures.ErdosProblems.«1160»

/-!
# Eventual pointwise domination from the sum variant of Erdős 1160

The sum variant is stronger than pointwise domination at each sufficiently large
dyadic endpoint. This file makes that implication explicit and isolates the
remaining finite-prefix obligation needed to obtain the original all-parameters
statement from an eventual sum estimate.

No asymptotic estimate is assumed here: the results are purely formal
consequences of the stated sum bounds.
-/

open Filter Finset Erdos1160

namespace OMA.R_Erdos1160_eventual_pointwise_R1

/-- The sum variant at every sufficiently large dyadic endpoint. -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop,
    ∑ n ∈ Finset.Ico 1 (2 ^ m), g n ≤ g (2 ^ m)

/-- The exact finite-prefix obligation below a proposed cutoff. -/
def H2 (M : ℕ) : Prop :=
  ∀ m : ℕ, m < M → ∀ n : ℕ, 0 < n → n ≤ 2 ^ m → g n ≤ g (2 ^ m)

/-- The sum estimate on and above the proposed cutoff. -/
def H3 (M : ℕ) : Prop :=
  ∀ m : ℕ, M ≤ m →
    ∑ n ∈ Finset.Ico 1 (2 ^ m), g n ≤ g (2 ^ m)

/-- A sum bound at one endpoint bounds each summand below that endpoint. -/
theorem pointwise_of_sum_bound {m n : ℕ}
    (hn : 0 < n) (hnm : n ≤ 2 ^ m)
    (hsum : ∑ k ∈ Finset.Ico 1 (2 ^ m), g k ≤ g (2 ^ m)) :
    g n ≤ g (2 ^ m) := by
  by_cases heq : n = 2 ^ m
  · simp [heq]
  · have hlt : n < 2 ^ m := lt_of_le_of_ne hnm heq
    have hmem : n ∈ Finset.Ico 1 (2 ^ m) :=
      Finset.mem_Ico.mpr ⟨hn, hlt⟩
    exact (Finset.single_le_sum (fun k hk => Nat.zero_le (g k)) hmem).trans hsum

/-- The eventual sum variant implies the original pointwise inequality
for every sufficiently large exponent. -/
theorem eventual_pointwise_of_sum : H1 →
    ∀ᶠ m : ℕ in atTop,
      ∀ n : ℕ, 0 < n → n ≤ 2 ^ m → g n ≤ g (2 ^ m) := by
  intro h
  filter_upwards [h] with m hsum
  intro n hn hnm
  exact pointwise_of_sum_bound hn hnm hsum

/-- To obtain the original all-exponent statement from the sum method, it is
enough to settle the finite prefix below a cutoff and prove the sum estimate
from that cutoff onward. -/
theorem main_of_prefix_and_tail_sum {M : ℕ}
    (hprefix : H2 M) (htail : H3 M) :
    type_of% @Erdos1160.erdos_1160 := by
  intro n m hn hnm
  by_cases hm : m < M
  · exact hprefix m hm n hn hnm
  · exact pointwise_of_sum_bound hn hnm (htail m (Nat.le_of_not_lt hm))

end OMA.R_Erdos1160_eventual_pointwise_R1
