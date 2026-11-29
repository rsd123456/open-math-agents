import FormalConjectures.ErdosProblems.«1160»

/-!
# Split Erdős 1160 into the eventual sum estimate and its finite exceptions

The stronger sum inequality implies every individual pointwise inequality
at the same dyadic endpoint. If the sum inequality is known eventually, its
failure set is finite. Thus the original universal statement reduces to
checking the pointwise bound only at exponents where the sum inequality fails,
together with the eventual sum variant.

This isolates the finite-exception issue without assuming that an eventual
theorem automatically proves the universal statement.
-/

open Filter Finset Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_R2

/-- Pointwise domination at exactly those exponents where the stronger
sum inequality does not hold. The eventual sum hypothesis makes these
exceptional exponents a finite set. -/
def H1 : Prop :=
  ∀ m : ℕ,
    ¬ (∑ n ∈ Finset.Ico 1 (2 ^ m), g n ≤ g (2 ^ m)) →
      ∀ n : ℕ, 0 < n → n ≤ 2 ^ m → g n ≤ g (2 ^ m)

/-- The stronger sum inequality at every sufficiently large dyadic endpoint. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop,
    ∑ n ∈ Finset.Ico 1 (2 ^ m), g n ≤ g (2 ^ m)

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

/-- The main Erdős inequality follows from the sum variant once its finite
exceptional exponents are handled separately. -/
theorem main : H1 → H2 → type_of% @Erdos1160.erdos_1160 := by
  intro hExceptions hEventually n m hn hnm
  by_cases hsum : ∑ k ∈ Finset.Ico 1 (2 ^ m), g k ≤ g (2 ^ m)
  · exact pointwise_of_sum_bound hn hnm hsum
  · exact hExceptions m hsum n hn hnm

end OMA.R_Erdos1160_erdos_1160_R2
