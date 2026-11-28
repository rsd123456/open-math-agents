import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R1_H2_R1
import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R2_H1_R1
import Mathlib.Algebra.Group.End

/-!
# Reuse the stronger coefficient-nine automorphism moment estimate

The target moment bound is the coefficient-eight estimate in the fixed-cofactor
reduction. The already-merged coefficient-nine moment reduction
R3.H2.R2.H1.R1 is stronger. Its three population hypotheses have already
been proved in PRs #25176, #26104 and #26147.

The only representation mismatch is that this target uses Quotient.out,
whereas the stronger estimate uses the chosen representative in the image
subtype. Isomorphic groups have isomorphic automorphism groups by conjugation,
so the corresponding dependent sigma types have equal cardinalities.
-/

open CategoryTheory Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R1_H2_R1_H1_R1

/-- Reuse the three already-proved population estimates from the coefficient-nine branch. -/
def H1 : Prop := OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R2_H1_R1.H1

def H2 : Prop := OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R2_H1_R1.H2

def H3 : Prop := OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R2_H1_R1.H3

/-- A group isomorphism transports automorphisms by conjugation. -/
noncomputable def mulAutEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    MulAut G ≃ MulAut H where
  toFun f := e.symm.trans (f.trans e)
  invFun f := e.trans (f.trans e.symm)
  left_inv f := by
    ext x
    simp
  right_inv f := by
    ext x
    simp

/-- Apply the induced automorphism equivalence pointwise to a tuple. -/
def tupleAutEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (t : ℕ) :
    (Fin t → MulAut G) ≃ (Fin t → MulAut H) where
  toFun f i := mulAutEquiv e (f i)
  invFun f i := (mulAutEquiv e).symm (f i)
  left_inv f := by
    funext i
    exact (mulAutEquiv e).left_inv (f i)
  right_inv f := by
    funext i
    exact (mulAutEquiv e).right_inv (f i)

/-- The representative selected by the image subtype is isomorphic to Quotient.out. -/
noncomputable def chosenIso {b : ℕ}
    (x : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 2 ^ b}) :
    (Quotient.out x.1 : FiniteGrp.{0}) ≃* (x.property.choose : FiniteGrp.{0}) := by
  classical
  obtain ⟨G, _hG, hx⟩ := x.property
  have hi : Nonempty (Quotient.out x.1 ≅ G) := by
    rw [← hx]
    exact Quotient.mk_out (s := isIsomorphicSetoid FiniteGrp.{0}) G
  exact Iso.groupIsoToMulEquiv
    ((inducedFunctor FiniteGrp.toGrp).mapIso (Classical.choice hi))

/-- The two sigma types, using Quotient.out and the selected representative, are equivalent. -/
noncomputable def sigmaAutEquiv (t b : ℕ) :
    (Σ x : (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = 2 ^ b}),
      (Fin t → MulAut (Quotient.out x.1 : FiniteGrp.{0}))) ≃
    (Σ x : (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = 2 ^ b}),
      (Fin t → MulAut (x.property.choose : FiniteGrp.{0}))) := by
  classical
  exact
    { toFun := fun z => ⟨z.1, tupleAutEquiv (chosenIso z.1) t z.2⟩
      invFun := fun z => ⟨z.1, (tupleAutEquiv (chosenIso z.1) t).symm z.2⟩
      left_inv := by
        rintro ⟨x, f⟩
        simp
      right_inv := by
        rintro ⟨x, f⟩
        simp }

/-- The stronger coefficient-nine moment estimate implies the coefficient-eight target. -/
theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 t
  obtain ⟨C, hC⟩ :=
    OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R2_H1_R1.total_moment h1 h2 h3 t
  refine ⟨C, fun b => ?_⟩
  have hcard := Nat.card_congr (sigmaAutEquiv t b)
  calc
    Nat.card (Σ x : (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = 2 ^ b}),
        (Fin t → MulAut (Quotient.out x.1 : FiniteGrp.{0}))) ^ 27 * 2 ^ (8 * b ^ 2)
        = Nat.card (Σ x : (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
            {G : FiniteGrp.{0} | Nat.card G = 2 ^ b}),
            (Fin t → MulAut (x.property.choose : FiniteGrp.{0}))) ^ 27 * 2 ^ (8 * b ^ 2) := by
              rw [hcard]
    _ ≤ Nat.card (Σ x : (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
          {G : FiniteGrp.{0} | Nat.card G = 2 ^ b}),
          (Fin t → MulAut (x.property.choose : FiniteGrp.{0}))) ^ 27 * 2 ^ (9 * b ^ 2) := by
            apply Nat.mul_le_mul_left
            exact Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.zero_le (b ^ 2)])
    _ ≤ 2 ^ (2 * b ^ 3 + 6 * t * b ^ 2 + C * (b + 1)) := hC b

end OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R1_H2_R1_H1_R1
