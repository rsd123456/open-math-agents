import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R2

open CategoryTheory

/-!
# The exact simple-group census implies the quadratic census

The mixed-Sylow assembly only asks for a bound of (64s^2) isomorphism
classes of nonabelian finite simple groups of order (s). The stronger
same-order uniqueness statement (at most two such groups) gives this bound
immediately once the vacuous orders below two are separated.
-/

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R2_H2_R1

/-- The stronger same-order uniqueness theorem for simple groups. -/
def H1 : Prop :=
  ∀ s : ℕ,
    Nat.card
      ({z : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
          {G : FiniteGrp.{0} | Nat.card G = s} //
        IsSimpleGroup z.property.choose ∧ ¬ IsMulCommutative z.property.choose}) ≤ 2

/-- A nonabelian finite simple group cannot have order below two. -/
def H2 : Prop :=
  ∀ s : ℕ, s < 2 →
    IsEmpty
      ({z : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
          {G : FiniteGrp.{0} | Nat.card G = s} //
        IsSimpleGroup z.property.choose ∧ ¬ IsMulCommutative z.property.choose})

theorem no_small_simple_types : H2 := by
  intro s hs
  constructor
  intro z
  letI : IsSimpleGroup (z.val.property.choose : Type) := z.property.1
  have h : 1 < Nat.card z.val.property.choose := Finite.one_lt_card
  have hcard : Nat.card z.val.property.choose = s :=
    z.val.property.choose_spec.1
  omega

/-- The exact census yields the quadratic bound required by the
mixed-order prescribed-Sylow assembly. -/
theorem main : H1 → H2 →
    OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R2.H2 := by
  intro htypes hsmall s
  change Nat.card
    ({z : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = s} //
      IsSimpleGroup z.property.choose ∧ ¬ IsMulCommutative z.property.choose}) ≤ 64 * s ^ 2
  by_cases hs : s < 2
  · letI :
        IsEmpty
          ({z : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
              {G : FiniteGrp.{0} | Nat.card G = s} //
            IsSimpleGroup z.property.choose ∧ ¬ IsMulCommutative z.property.choose}) :=
      hsmall s hs
    simp
  · have hs2 : 2 ≤ s := by omega
    have hbound : 2 ≤ 64 * s ^ 2 := by nlinarith
    exact (htypes s).trans hbound

end OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R2_H2_R1
