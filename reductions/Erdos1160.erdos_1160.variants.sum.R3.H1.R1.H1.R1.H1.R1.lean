import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H1_R1
import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R1_H2_R2

/-!
The full automorphism-moment estimate at moment zero immediately bounds every
subpopulation of the 2-groups of order 2^m.  In particular, it supplies the
central generator-rank population estimate in the dyadic comparison reduction.

The moment reduction is the three-population split of Su--Xia Proposition 8.5.
At t = 0, every group class contributes exactly one empty automorphism tuple,
so its sigma-type is equivalent to the set of all group classes.  Restricting
to the central-rank subset can only decrease the cardinality.
-/

open Filter Erdos1160 CategoryTheory

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H1_R1_H1_R1

/-- The central-root automorphism-moment population estimate. -/
def H1 : Prop :=
  OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R1_H2_R2.H1

/-- The wide nonroot automorphism-moment population estimate. -/
def H2 : Prop :=
  OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R1_H2_R2.H2

/-- The remaining automorphism-moment population estimate. -/
def H3 : Prop :=
  OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R1_H2_R2.H3

private def sigmaEmptyEquiv {X : Type*} (F : X → Type*) :
    (Σ x : X, (Fin 0 → F x)) ≃ X where
  toFun := fun z => z.1
  invFun := fun x => ⟨x, fun i => Fin.elim0 i⟩
  left_inv := by
    rintro ⟨x, f⟩
    have hf : (fun i : Fin 0 => Fin.elim0 i) = f := by
      funext i
      exact Fin.elim0 i
    cases hf
    rfl
  right_inv := by
    intro x
    rfl

/-- Moment zero counts the underlying group classes exactly. -/
private theorem card_empty_moment (X : Type*)
    (F : X → Type*) :
    Nat.card (Σ x : X, (Fin 0 → F x)) = Nat.card X :=
  Nat.card_congr (sigmaEmptyEquiv F)

/-- A subset of a finite type has no more elements than the ambient type. -/
private theorem ncard_subset_le {X : Type*} (A : Set X) :
    A.ncard ≤ Nat.card X := by
  change Nat.card ↥A ≤ Nat.card X
  exact Nat.card_le_card_of_injective (fun x : A => (x : X)) Subtype.val_injective

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H1_R1.H1 := by
  classical
  intro hroot hwide hrest
  obtain ⟨C₀, hmoment⟩ :=
    OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R1_H2_R2.total_moment
      hroot hwide hrest 0
  refine eventually_atTop.mpr ⟨C₀, ?_⟩
  intro m hm
  let A : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
    Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 2^m}
  let C : Set A := {c |
    let d := Nat.log 2 (frattini c.property.choose).index
    1000*(2*m-3*d) ≤ 2*d ∧ 1000*(3*d-2*m) ≤ 2*d}
  have hmoment_m := hmoment m
  have hcard :
      Nat.card (Σ x : A,
        (Fin 0 → MulAut (Quotient.out x.1 : FiniteGrp.{0}))) =
        Nat.card A := by
    exact card_empty_moment A
      (fun x => MulAut (Quotient.out x.1 : FiniteGrp.{0}))
  have htotal :
      Nat.card A ^ 27 * 2^(8*m^2) ≤
        2^(2*m^3 + C₀*(m+1)) := by
    simpa [hcard] using hmoment_m
  have hpositive : 1 ≤ 2^(8*m^2) :=
    Nat.succ_le_iff.mpr (Nat.two_pow_pos _)
  have hall :
      Nat.card A ^ 27 ≤ 2^(2*m^3 + C₀*(m+1)) := by
    calc
      _ = Nat.card A ^ 27 * 1 := by simp
      _ ≤ Nat.card A ^ 27 * 2^(8*m^2) :=
        Nat.mul_le_mul_left _ hpositive
      _ ≤ _ := htotal
  have hcoef : C₀ ≤ 216*(m+1) := by omega
  have hexp : 2*m^3 + C₀*(m+1) ≤
      2*m^3 + 216*(m+1)^2 := by
    calc
      _ = 2*m^3 + C₀*(m+1) := rfl
      _ ≤ 2*m^3 + (216*(m+1))*(m+1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right (m+1) hcoef) _
      _ = 2*m^3 + 216*(m+1)^2 := by ring
  have htotal' :
      Nat.card A ^ 27 ≤ 2^(2*m^3 + 216*(m+1)^2) :=
    hall.trans (Nat.pow_le_pow_right (by decide) hexp)
  have hsub : C.ncard ≤ Nat.card A := ncard_subset_le C
  exact (Nat.pow_le_pow_left hsub 27).trans htotal'

end OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H1_R1_H1_R1
