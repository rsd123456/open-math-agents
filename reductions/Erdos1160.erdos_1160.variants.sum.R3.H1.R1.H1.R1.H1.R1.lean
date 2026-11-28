import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H1_R1
import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R1_H2_R2
import Mathlib.GroupTheory.Frattini
import Mathlib.Data.Set.Card

/-!
Moment-zero adapter for the dyadic generator-rank populations.

The merged three-population moment theorem bounds the full sigma type of group
classes equipped with a t-tuple of automorphisms. At t = 0 every fiber has one
element, so the sigma type is equivalent to the set of all group classes.
Consequently the same bound holds for either the central-rank subset or its
complement. This supplies both population hypotheses of the dyadic reduction.
-/

open Filter Erdos1160 CategoryTheory

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H1_R1_H1_R1

abbrev MomentRoot : Prop :=
  OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R1_H2_R2.H1

abbrev MomentWide : Prop :=
  OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R1_H2_R2.H2

abbrev MomentRemainder : Prop :=
  OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R1_H2_R2.H3

abbrev CentralPopulation : Prop :=
  OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H1_R1.H1

abbrev ExteriorPopulation : Prop :=
  OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H1_R1.H2

private def emptySigmaEquiv {X : Type*} (F : X → Type*) :
    (Σ x : X, (Fin 0 → F x)) ≃ X where
  toFun := fun z => z.1
  invFun := fun x => ⟨x, fun i => Fin.elim0 i⟩
  left_inv := by
    rintro ⟨x, f⟩
    have hf : f = (fun i : Fin 0 => Fin.elim0 i) := by
      funext i
      exact Fin.elim0 i
    cases hf
    rfl
  right_inv := by
    intro x
    rfl

private theorem ncard_le_ambient {X : Type*} [Finite X] (D : Set X) :
    D.ncard ≤ Nat.card X := by
  change Nat.card D ≤ Nat.card X
  exact Nat.card_le_card_of_injective (fun x : D => (x : X)) Subtype.val_injective

/-- The full class set has the moment-zero bound with a fixed linear error. -/
private theorem all_classes_bound
    (hroot : MomentRoot) (hwide : MomentWide) (hrest : MomentRemainder) :
    ∃ C : ℕ, ∀ m : ℕ,
      (Nat.card (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = 2^m}))^27
        * 2^(8*m^2) ≤ 2^(2*m^3 + C*(m+1)) := by
  obtain ⟨C, hC⟩ :=
    OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R1_H2_R2.total_moment
      hroot hwide hrest 0
  refine ⟨C, fun m => ?_⟩
  let A : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
    Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 2^m}
  have hcard :
      Nat.card (Σ x : A,
        (Fin 0 → MulAut (Quotient.out x.1 : FiniteGrp.{0}))) =
        Nat.card A := by
    exact Nat.card_congr (emptySigmaEquiv
      (fun x : A => MulAut (Quotient.out x.1 : FiniteGrp.{0})))
  have h := hC m
  change Nat.card
      (Σ x : (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = 2^m}),
        (Fin 0 → MulAut (Quotient.out x.1 : FiniteGrp.{0}))) ^ 27
      * 2^(8*m^2) ≤ _ at h
  simpa only [hcard] using h

/-- A linear error is eventually absorbed by the quadratic allowance. -/
private theorem absorb_linear (C : ℕ) :
    ∀ᶠ m : ℕ in atTop, C*(m+1) ≤ 216*(m+1)^2 := by
  refine eventually_atTop.mpr ⟨C, ?_⟩
  intro m hm
  have hCm : C ≤ m := hm
  have hcoef : C ≤ 216*(m+1) := by omega
  calc
    C*(m+1) ≤ (216*(m+1))*(m+1) :=
      Nat.mul_le_mul_right (m+1) hcoef
    _ = 216*(m+1)^2 := by ring

theorem central_of_moments :
    MomentRoot → MomentWide → MomentRemainder → CentralPopulation := by
  classical
  intro hroot hwide hrest
  obtain ⟨C₀, htotal⟩ := all_classes_bound hroot hwide hrest
  have habsorb := absorb_linear C₀
  filter_upwards [habsorb] with m hm
  let A : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
    Quotient.mk _ '' {G : FiniteGrp.{0} | Nat.card G = 2^m}
  let D : Set A := {c |
    let d := Nat.log 2 (frattini c.property.choose).index
    1000*(2*m-3*d) ≤ 2*d ∧ 1000*(3*d-2*m) ≤ 2*d}
  letI : Finite A :=
    OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R1_H2_R2.classes_finite
      (2^m) |>.to_subtype
  have hfull : (Nat.card A)^27 * 2^(8*m^2) ≤
      2^(2*m^3 + C₀*(m+1)) := by
    simpa only [A] using htotal m
  have hsubset : D.ncard ≤ Nat.card A := ncard_le_ambient D
  have hp : 1 ≤ 2^(8*m^2) := Nat.succ_le_iff.mpr (Nat.two_pow_pos _)
  have h' : (Nat.card A)^27 ≤ 2^(2*m^3 + C₀*(m+1)) := by
    calc
      (Nat.card A)^27 = (Nat.card A)^27 * 1 := by simp
      _ ≤ (Nat.card A)^27 * 2^(8*m^2) :=
        Nat.mul_le_mul_left _ hp
      _ ≤ _ := hfull
  calc
    D.ncard^27 ≤ (Nat.card A)^27 :=
      Nat.pow_le_pow_left hsubset
    _ ≤ 2^(2*m^3 + C₀*(m+1)) := h'
    _ ≤ 2^(2*m^3 + 216*(m+1)^2) :=
      Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hm _)

theorem exterior_of_moments :
    MomentRoot → MomentWide → MomentRemainder → ExteriorPopulation := by
  classical
  intro hroot hwide hrest
  obtain ⟨C₀, htotal⟩ := all_classes_bound hroot hwide hrest
  have habsorb := absorb_linear C₀
  filter_upwards [habsorb] with m hm
  let A : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
    Quotient.mk _ '' {G : FiniteGrp.{0} | Nat.card G = 2^m}
  let D : Set A := {c |
    let d := Nat.log 2 (frattini c.property.choose).index
    1000*(2*m-3*d) ≤ 2*d ∧ 1000*(3*d-2*m) ≤ 2*d}
  letI : Finite A :=
    OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R1_H2_R2.classes_finite
      (2^m) |>.to_subtype
  have hfull : (Nat.card A)^27 * 2^(8*m^2) ≤
      2^(2*m^3 + C₀*(m+1)) := by
    simpa only [A] using htotal m
  have hsubset : Dᶜ.ncard ≤ Nat.card A := ncard_le_ambient Dᶜ
  have hp : 1 ≤ 2^(8*m^2) := Nat.succ_le_iff.mpr (Nat.two_pow_pos _)
  have h' : (Nat.card A)^27 ≤ 2^(2*m^3 + C₀*(m+1)) := by
    calc
      (Nat.card A)^27 = (Nat.card A)^27 * 1 := by simp
      _ ≤ (Nat.card A)^27 * 2^(8*m^2) :=
        Nat.mul_le_mul_left _ hp
      _ ≤ _ := hfull
  calc
    Dᶜ.ncard^27 ≤ (Nat.card A)^27 :=
      Nat.pow_le_pow_left hsubset
    _ ≤ 2^(2*m^3 + C₀*(m+1)) := h'
    _ ≤ 2^(2*m^3 + 216*(m+1)^2) :=
      Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hm _)

/-- Both dyadic rank populations follow from the moment-zero estimate. -/
theorem main :
    MomentRoot → MomentWide → MomentRemainder →
      CentralPopulation ∧ ExteriorPopulation := by
  intro hroot hwide hrest
  exact ⟨central_of_moments hroot hwide hrest,
    exterior_of_moments hroot hwide hrest⟩

/-- The large-deficit branch is reduced to the moment inputs and the already
separate sharp Higman lower bound. -/
theorem large_deficit_of_moments
    (lower : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H1_R1.H3)
    (oddCount : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1.H2)
    (mixedCount : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1.H3) :
    MomentRoot → MomentWide → MomentRemainder →
      OMA.R_Erdos1160_erdos_1160_variants_sum_R3.H1 := by
  intro hroot hwide hrest
  obtain ⟨hc, he⟩ := main hroot hwide hrest
  have dyadic :=
    OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H1_R1.main hc he lower
  exact OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1.main
    dyadic oddCount mixedCount

end OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H1_R1_H1_R1