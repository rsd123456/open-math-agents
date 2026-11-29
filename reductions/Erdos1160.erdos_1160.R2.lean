import FormalConjectures.ErdosProblems.«1160»

/-!
# Split Erdős 1160 into a finite prefix and an eventual sum estimate

The sum variant is stronger than pointwise domination at a fixed endpoint:
if the sum of all terms below (2^m) is at most (g(2^m)), then every
individual term below that endpoint is at most (g(2^m)).

An eventual sum theorem supplies a cutoff (M). The remaining obligation is
therefore the pointwise inequality for the finitely many exponents (m<M).
This reduction links the finite-prefix obligation to the *same* cutoff (M)
provided by the tail estimate.
-/

open Filter Finset Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_R2

/-- For any cutoff at which the sum estimate is valid on the tail,
the original pointwise bound holds on the finite prefix below that cutoff. -/
def H1 : Prop :=
  ∀ M : ℕ,
    (∀ m : ℕ, M ≤ m →
      ∑ k ∈ Finset.Ico 1 (2 ^ m), g k ≤ g (2 ^ m)) →
    ∀ m : ℕ, m < M →
      ∀ n : ℕ, 0 < n → n ≤ 2 ^ m → g n ≤ g (2 ^ m)

/-- There is a cutoff after which the stronger sum inequality always holds. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    ∑ k ∈ Finset.Ico 1 (2 ^ m), g k ≤ g (2 ^ m)

/-- At a fixed endpoint, a bound for the sum of all smaller terms
immediately bounds each individual term. -/
lemma pointwise_of_sum_bound {m n : ℕ}
    (hn : 0 < n) (hnm : n ≤ 2 ^ m)
    (hsum : ∑ k ∈ Finset.Ico 1 (2 ^ m), g k ≤ g (2 ^ m)) :
    g n ≤ g (2 ^ m) := by
  by_cases heq : n = 2 ^ m
  · simp [heq]
  · have hlt : n < 2 ^ m := lt_of_le_of_ne hnm heq
    have hmem : n ∈ Finset.Ico 1 (2 ^ m) :=
      Finset.mem_Ico.mpr ⟨hn, hlt⟩
    exact (Finset.single_le_sum (fun k hk => Nat.zero_le (g k)) hmem).trans hsum

/-- The all-exponents Erdős inequality follows from a finite prefix check
and the eventual sum estimate, with their cutoffs matched. -/
theorem main : H1 → H2 → type_of% @Erdos1160.erdos_1160 := by
  intro hprefix htail n m hn hnm
  obtain ⟨M, hsumTail⟩ := htail
  by_cases hm : m < M
  · exact hprefix M hsumTail m hm n hn hnm
  · exact pointwise_of_sum_bound hn hnm (hsumTail m (Nat.le_of_not_lt hm))

end OMA.R_Erdos1160_erdos_1160_R2
