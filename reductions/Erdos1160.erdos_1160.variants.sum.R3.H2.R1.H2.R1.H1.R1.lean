import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R1_H2_R1
import Mathlib.GroupTheory.Frattini
import Mathlib.Algebra.Group.End

/-!
# Coefficient-eight automorphism moment from the stronger coefficient-nine estimate

We reuse the three coefficient-nine population bounds, but state them locally
so this reduction has a single project import (as required by the OMA checker).
The total-moment aggregation is copied as a helper theorem. The final step
transports automorphism tuples from Quotient.out to the selected representative.
-/

open CategoryTheory Filter Erdos1160
open scoped commutatorElement

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R1_H2_R1_H1_R1

def H1 : Prop := ∀ t : ℕ, ∃ C : ℕ, ∀ b : ℕ,
  let X := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2^b}
  let U := (x : X) × (Fin t → MulAut (x.property.choose : FiniteGrp.{0}))
  Nat.card {u : U // 
    let G : FiniteGrp.{0} := u.1.property.choose
    let d := Nat.log 2 (frattini G).index
    let strip := 1000*(2*b-3*d) ≤ 2*d ∧ 1000*(3*d-2*b) ≤ 2*d
    let F := Subgroup.closure (Set.range fun x : G => x*x)
    let K := Subgroup.closure (Set.range (fun x : F => x.val*x.val) ∪
      Set.range (fun z : F × G => ⁅z.1.val,z.2⁆))
    strip ∧ K=⊥}^27 * 2^(9*b^2) ≤ 2^(2*b^3+6*t*b^2+C*(b+1))

def H2 : Prop := ∀ t : ℕ, ∃ C : ℕ, ∀ b : ℕ,
  let X := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2^b}
  let U := (x : X) × (Fin t → MulAut (x.property.choose : FiniteGrp.{0}))
  Nat.card {u : U // 
    let G : FiniteGrp.{0} := u.1.property.choose
    let d := Nat.log 2 (frattini G).index
    let strip := 1000*(2*b-3*d) ≤ 2*d ∧ 1000*(3*d-2*b) ≤ 2*d
    let F := Subgroup.closure (Set.range fun x : G => x*x)
    let K := Subgroup.closure (Set.range (fun x : F => x.val*x.val) ∪
      Set.range (fun z : F × G => ⁅z.1.val,z.2⁆))
    strip ∧ K≠⊥ ∧ 2^(192*((t+1)*1000)) * Nat.card K ≤ Nat.card F}^27 * 2^(9*b^2) ≤ 2^(2*b^3+6*t*b^2+C*(b+1))

def H3 : Prop := ∀ t : ℕ, ∃ C : ℕ, ∀ b : ℕ,
  let X := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2^b}
  let U := (x : X) × (Fin t → MulAut (x.property.choose : FiniteGrp.{0}))
  Nat.card {u : U // 
    let G : FiniteGrp.{0} := u.1.property.choose
    let d := Nat.log 2 (frattini G).index
    let strip := 1000*(2*b-3*d) ≤ 2*d ∧ 1000*(3*d-2*b) ≤ 2*d
    let F := Subgroup.closure (Set.range fun x : G => x*x)
    let K := Subgroup.closure (Set.range (fun x : F => x.val*x.val) ∪
      Set.range (fun z : F × G => ⁅z.1.val,z.2⁆))
    ¬strip ∨ Nat.card F < 2^(192*((t+1)*1000)) * Nat.card K}^27 * 2^(9*b^2) ≤ 2^(2*b^3+6*t*b^2+C*(b+1))


theorem nonempty_mulEquiv_of_iso {X Y : FiniteGrp.{0}} (i : X ≅ Y) : Nonempty (X ≃* Y) :=
  ⟨Iso.groupIsoToMulEquiv ((inducedFunctor FiniteGrp.toGrp).mapIso i)⟩

/-- The chosen representative of a class of groups of order `n` has order `n`. -/
theorem card_out {n : ℕ} {x : Quotient (isIsomorphicSetoid FiniteGrp.{0})}
    (hx : x ∈ Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n}) :
    Nat.card (Quotient.out x : FiniteGrp.{0}) = n := by
  obtain ⟨G, hG, rfl⟩ := hx
  have h : Nonempty (Quotient.out (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G) ≅ G) :=
    Quotient.mk_out (s := isIsomorphicSetoid FiniteGrp.{0}) G
  obtain ⟨i⟩ := h
  obtain ⟨e⟩ := nonempty_mulEquiv_of_iso i
  rw [Nat.card_congr e.toEquiv]
  exact hG

/-- There are finitely many classes of groups of order `n`: transporting the multiplication of a
representative to `Fin n` gives a table, and classes with equal tables are equal. -/
theorem classes_finite (n : ℕ) :
    (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n}).Finite := by
  classical
  set S := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n} with hS
  let e : ∀ x : S, (Quotient.out x.1 : FiniteGrp.{0}) ≃ Fin n := fun x =>
    (Finite.equivFin _).trans (finCongr (card_out x.2))
  let tab : S → Fin n → Fin n → Fin n := fun x a b => e x ((e x).symm a * (e x).symm b)
  have hinj : Function.Injective tab := by
    intro x y hxy
    let f : (Quotient.out x.1 : FiniteGrp.{0}) ≃* (Quotient.out y.1 : FiniteGrp.{0}) :=
      { toEquiv := (e x).trans (e y).symm
        map_mul' := fun a b => by
          have h := congrFun (congrFun hxy (e x a)) (e x b)
          simp only [tab, Equiv.symm_apply_apply] at h
          show (e y).symm (e x (a * b)) = (e y).symm (e x a) * (e y).symm (e x b)
          rw [h, Equiv.symm_apply_apply] }
    apply Subtype.ext
    calc x.1 = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out x.1) :=
          (Quotient.out_eq _).symm
      _ = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out y.1) :=
          Quotient.sound ⟨InducedCategory.isoMk (MulEquiv.toGrpIso
            (X := (Quotient.out x.1).toGrp) (Y := (Quotient.out y.1).toGrp) f)⟩
      _ = y.1 := Quotient.out_eq _
  have : Finite S := Finite.of_injective tab hinj
  exact Set.toFinite S

theorem card_le_three_subtypes {U : Type*} [Finite U] (A B D : U → Prop)
    (cover : ∀ u, A u ∨ B u ∨ D u) :
    Nat.card U ≤ Nat.card {u // A u} + Nat.card {u // B u} + Nat.card {u // D u} := by
  classical
  let label (u : U) : ({u // A u} ⊕ {u // B u}) ⊕ {u // D u} :=
    if ha : A u then .inl (.inl ⟨u,ha⟩) else if hb : B u then .inl (.inr ⟨u,hb⟩)
    else .inr ⟨u,(cover u).resolve_left ha |>.resolve_left hb⟩
  let forget : ({u // A u} ⊕ {u // B u}) ⊕ {u // D u} → U :=
    Sum.elim (Sum.elim Subtype.val Subtype.val) Subtype.val
  have hf : Function.LeftInverse forget label := by
    intro u
    dsimp [label]
    split_ifs <;> rfl
  simpa only [Nat.card_sum] using Nat.card_le_card_of_injective label hf.injective


theorem total_moment (h1 : H1) (h2 : H2) (h3 : H3) : ∀ t : ℕ, ∃ C : ℕ, ∀ b : ℕ,
    Nat.card (Σ x : (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 2^b}), (Fin t → MulAut (x.property.choose : FiniteGrp.{0}))) ^ 27
      * 2^(9*b^2) ≤ 2^(2*b^3+6*t*b^2+C*(b+1)) := by
  classical
  intro t
  obtain ⟨C₁,h₁⟩ := h1 t
  obtain ⟨C₂,h₂⟩ := h2 t
  obtain ⟨C₃,h₃⟩ := h3 t
  let C := max (max C₁ C₂) C₃
  refine ⟨C+54, fun b => ?_⟩
  let X := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2^b}
  let G (x : X) : FiniteGrp.{0} := x.property.choose
  let U := (x : X) × (Fin t → MulAut (G x))
  let strip (u : U) := let d := Nat.log 2 (frattini (G u.1)).index
    1000*(2*b-3*d) ≤ 2*d ∧ 1000*(3*d-2*b) ≤ 2*d
  let F (x : X) := Subgroup.closure (Set.range fun v : G x => v*v)
  let K (x : X) := Subgroup.closure (Set.range (fun v : F x => v.val*v.val) ∪
    Set.range (fun z : F x × G x => ⁅z.1.val,z.2⁆))
  let w (u : U) := 2^(192*((t+1)*1000)) * Nat.card (K u.1)
  let A (u : U) := strip u ∧ K u.1 = ⊥
  let B (u : U) := strip u ∧ K u.1 ≠ ⊥ ∧ w u ≤ Nat.card (F u.1)
  let D (u : U) := ¬strip u ∨ Nat.card (F u.1) < w u
  let W := 2^(2*b^3+6*t*b^2+C*(b+1))
  let I₁ := Nat.card {u : U // A u}
  let I₂ := Nat.card {u : U // B u}
  let I₃ := Nat.card {u : U // D u}
  let M := max (max I₁ I₂) I₃
  letI : Finite X := classes_finite (2^b) |>.to_subtype
  letI (Y : FiniteGrp.{0}) : Finite (MulAut Y) :=
    Finite.of_injective (fun f : MulAut Y => (f : Y → Y)) DFunLike.coe_injective
  have cover : Nat.card U ≤ 4*M := by
    have bound := card_le_three_subtypes A B D (by
      intro u
      dsimp only [A,B,D]
      by_cases hs : strip u
      · by_cases hk : K u.1 = ⊥
        · exact .inl ⟨hs,hk⟩
        · by_cases hw : w u ≤ Nat.card (F u.1)
          · exact .inr (.inl ⟨hs,hk,hw⟩)
          · exact .inr (.inr (.inr (Nat.lt_of_not_ge hw)))
      · exact .inr (.inr (.inl hs)))
    change Nat.card U ≤ I₁ + I₂ + I₃ at bound
    dsimp only [M]; omega
  have raise (L : ℕ) (hl : L ≤ C) : 2^(2*b^3+6*t*b^2+L*(b+1)) ≤ W :=
    Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _)
  have cap : M^27 * 2^(9*b^2) ≤ W := by
    have ha : I₁^27 * 2^(9*b^2) ≤ W := (h₁ b).trans (raise _ ((le_max_left ..).trans (le_max_left ..)))
    have hb : I₂^27 * 2^(9*b^2) ≤ W := (h₂ b).trans (raise _ ((le_max_right ..).trans (le_max_left ..)))
    have hd : I₃^27 * 2^(9*b^2) ≤ W := (h₃ b).trans (raise _ (le_max_right ..))
    have hf : M=I₁ ∨ M=I₂ ∨ M=I₃ := by dsimp only [M]; omega
    rcases hf with e|e|e <;> rw [e] <;> assumption

  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left cover 27)).trans
  rw [mul_pow,show (4:ℕ)^27=2^54 by decide, Nat.mul_assoc]
  apply (Nat.mul_le_mul_left (2^54) cap).trans
  dsimp only [W]
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith only [Nat.zero_le b])



/-- The coefficient-nine moment bound implies the coefficient-eight target. -/
theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R1_H2_R1.H1 := by
  classical
  intro h1 h2 h3 t
  obtain ⟨C, hC⟩ := total_moment h1 h2 h3 t
  have mulAutEquiv : ∀ {G H : Type*} [Group G] [Group H],
      G ≃* H → MulAut G ≃ MulAut H :=
    fun {G H} _ _ e =>
      { toFun := fun f => MulEquiv.trans (MulEquiv.symm e) (MulEquiv.trans f e)
        invFun := fun f => MulEquiv.trans e (MulEquiv.trans f (MulEquiv.symm e))
        left_inv := by
          intro f
          ext x
          simp [MulEquiv.trans_apply]
        right_inv := by
          intro f
          ext x
          simp [MulEquiv.trans_apply] }
  have tupleAutEquiv {G H : Type*} [Group G] [Group H]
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
  have chosenIso {b : ℕ}
      (x : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = 2 ^ b}) :
      (Quotient.out x.1 : FiniteGrp.{0}) ≃* (x.property.choose : FiniteGrp.{0}) := by
    let G : FiniteGrp.{0} := x.property.choose
    have hx : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G = x.1 :=
      x.property.choose_spec.2
    have hi : Nonempty (Quotient.out x.1 ≅ G) := by
      rw [← hx]
      exact Quotient.mk_out (s := isIsomorphicSetoid FiniteGrp.{0}) G
    exact Iso.groupIsoToMulEquiv
      ((inducedFunctor FiniteGrp.toGrp).mapIso (Classical.choice hi))
  have sigmaAutEquiv (t b : ℕ) :
      (Σ x : (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
          {G : FiniteGrp.{0} | Nat.card G = 2 ^ b}),
        (Fin t → MulAut (Quotient.out x.1 : FiniteGrp.{0}))) ≃
      (Σ x : (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
          {G : FiniteGrp.{0} | Nat.card G = 2 ^ b}),
        (Fin t → MulAut (x.property.choose : FiniteGrp.{0}))) := by
    exact
      { toFun := fun z => ⟨z.1, tupleAutEquiv (chosenIso z.1) t z.2⟩
        invFun := fun z => ⟨z.1, (tupleAutEquiv (chosenIso z.1) t).symm z.2⟩
        left_inv := by
          rintro ⟨x, f⟩
          simp
        right_inv := by
          rintro ⟨x, f⟩
          simp }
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
