module

public import Erdos1160.ReflectionCentralLayer

/-!
# A central-layer recurrence for reflection actions of prescribed square
-/

@[expose] public section

namespace Erdos1160

open Subgroup

variable {G V W : Type*} [Group G]
  [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W]

/-- Automorphisms with a prescribed binary quotient action and a prescribed
inner automorphism as their square. -/
def FixedSquareBinaryLifts
    (q : (G ⧸ exponentTwoLayer (⊤ : Subgroup G)) ≃* Multiplicative V)
    (A : V →ₗ[ZMod 2] V) (x : G) : Type _ :=
  {a : MulAut G // (∀ g : G, Multiplicative.toAdd (q (QuotientGroup.mk (a g))) =
    A (Multiplicative.toAdd (q (QuotientGroup.mk g)))) ∧ a ^ 2 = MulAut.conj x}

private def characteristicQuotientAction (Z : Subgroup G) [Z.Characteristic] :
    MulAut G →* MulAut (G ⧸ Z) where
  toFun a := QuotientGroup.congr _ _ a (characteristic_iff_map_eq.mp inferInstance a)
  map_one' := by
    ext q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z q
    rfl
  map_mul' a b := by
    ext q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z q
    rfl

private theorem characteristicQuotientAction_apply_mk (Z : Subgroup G) [Z.Characteristic]
    (a : MulAut G) (g : G) :
    characteristicQuotientAction Z a (QuotientGroup.mk g) = QuotientGroup.mk (a g) := rfl

private theorem characteristicQuotientAction_conj (Z : Subgroup G) [Z.Characteristic] (x : G) :
    characteristicQuotientAction Z (MulAut.conj x) = MulAut.conj (QuotientGroup.mk x : G ⧸ Z) := by
  ext y
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z y
  change characteristicQuotientAction Z (MulAut.conj x) (QuotientGroup.mk g) =
    MulAut.conj (QuotientGroup.mk x : G ⧸ Z) (QuotientGroup.mk g)
  rw [characteristicQuotientAction_apply_mk]
  change QuotientGroup.mk' Z (x * g * x⁻¹) = _
  simp only [map_mul, map_inv, MulAut.conj_apply]
  rfl

/-- A central binary quotient reduces the fixed-square lift problem to that
quotient. The multiplicative cost of the layer uses the rank of the
displacement on the elementary quotient, which has the same coordinates. -/
theorem card_fixed_square_binary_lifts_le_central_layer [Finite G] [Finite V] [Finite W]
    (Z : Subgroup G) [Z.Characteristic] (hZ : Z ≤ center G)
    (hR : Z ≤ exponentTwoLayer (⊤ : Subgroup G))
    (q : (G ⧸ exponentTwoLayer (⊤ : Subgroup G)) ≃* Multiplicative V)
    (q' : ((G ⧸ Z) ⧸ exponentTwoLayer (⊤ : Subgroup (G ⧸ Z))) ≃* Multiplicative V)
    (hqq : ∀ g : G, q' (QuotientGroup.mk (QuotientGroup.mk g : G ⧸ Z)) = q (QuotientGroup.mk g))
    (eZ : Z ≃* Multiplicative W)
    (A : V →ₗ[ZMod 2] V) (hA : A.comp A = LinearMap.id) (x : G) :
    Nat.card (FixedSquareBinaryLifts q A x) ≤
      Nat.card (FixedSquareBinaryLifts q' A (QuotientGroup.mk x)) *
        2 ^ ((Module.finrank (ZMod 2) V -
          Module.finrank (ZMod 2) (A + LinearMap.id).range) * Module.finrank (ZMod 2) W) := by
  classical
  let X := FixedSquareBinaryLifts q A x
  let Y := FixedSquareBinaryLifts q' A (QuotientGroup.mk x)
  let : Finite X := Finite.of_injective (fun b : X => (b.val : G → G))
    (fun _ _ h => Subtype.ext (DFunLike.coe_injective h))
  let : Finite Y := Finite.of_injective (fun b : Y => (b.val : (G ⧸ Z) → (G ⧸ Z)))
    (fun _ _ h => Subtype.ext (DFunLike.coe_injective h))
  let L := 2 ^ ((Module.finrank (ZMod 2) V -
    Module.finrank (ZMod 2) (A + LinearMap.id).range) * Module.finrank (ZMod 2) W)
  let π : X → Y := fun b => ⟨characteristicQuotientAction Z b.val, by
    constructor
    · intro u
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z u
      change Multiplicative.toAdd (q' (QuotientGroup.mk
        (characteristicQuotientAction Z b.val (QuotientGroup.mk g)))) = _
      rw [characteristicQuotientAction_apply_mk, hqq]
      exact (b.property.1 g).trans (congrArg (A ∘ Multiplicative.toAdd) (hqq g).symm)
    · rw [← map_pow, b.property.2, characteristicQuotientAction_conj]⟩
  have hcount (c : Y) : Nat.card {b : X // π b = c} ≤ L := by
    by_cases hc : Nonempty {b : X // π b = c}
    · let a := hc.some.val
      have ha : π a = c := hc.some.property
      let aZ : Z →* Z := (a.val.toMonoidHom.domRestrict Z).codRestrict Z fun z => by
        change a.val (z : G) ∈ Z
        have he := characteristic_iff_map_eq.mp (inferInstance : Z.Characteristic) a.val
        have hm : a.val (z : G) ∈ Z.map a.val.toMonoidHom := ⟨z, z.property, rfl⟩
        exact (congrArg (fun S : Subgroup G => a.val (z : G) ∈ S) he).mp hm
      let B : W →ₗ[ZMod 2] W :=
        (show W →+ W from (eZ.toMonoidHom.comp (aZ.comp eZ.symm.toMonoidHom)).toAdditive).toZModLinearMap 2
      have heZ (z : Z) : a.val z = (eZ.symm (Multiplicative.ofAdd (B (Multiplicative.toAdd (eZ z)))) : G) := by
        change _ = (eZ.symm (eZ (aZ (eZ.symm (eZ z)))) : G)
        rw [eZ.symm_apply_apply, eZ.symm_apply_apply]
        rfl
      let D := {b : MulAut G // (∀ g : G, (QuotientGroup.mk (b g) : G ⧸ Z) =
        QuotientGroup.mk (a.val g)) ∧ b ^ 2 = a.val ^ 2}
      let code (b : {b : X // π b = c}) : D := ⟨b.val.val, by
        constructor
        · intro g
          have hh := congrArg Subtype.val (b.property.trans ha.symm)
          change characteristicQuotientAction Z b.val.val = characteristicQuotientAction Z a.val at hh
          exact DFunLike.congr_fun hh (QuotientGroup.mk g)
        · exact b.val.property.2.trans a.property.2.symm⟩
      have hcode : Function.Injective code := by
        intro b b' h
        exact Subtype.ext (Subtype.ext (congrArg (fun y : D => y.val) h))
      exact (Nat.card_le_card_of_injective code hcode).trans
        (card_fixed_square_lifts_central_binary_layer_le Z hZ hR q eZ a.val A B hA a.property.1 heZ)
    · let : IsEmpty {b : X // π b = c} := not_nonempty_iff.mp hc
      rw [Nat.card_of_isEmpty]
      exact Nat.zero_le _
  let : Fintype Y := Fintype.ofFinite _
  calc
    Nat.card X = Nat.card (Σ c : Y, {b : X // π b = c}) :=
      (Nat.card_congr (Equiv.sigmaFiberEquiv π)).symm
    _ = ∑ c : Y, Nat.card {b : X // π b = c} := Nat.card_sigma
    _ ≤ ∑ _ : Y, L := Finset.sum_le_sum fun c _ => hcount c
    _ = Nat.card Y * L := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, Nat.nsmul_eq_mul]

end Erdos1160

/-- info: 'Erdos1160.card_fixed_square_binary_lifts_le_central_layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_fixed_square_binary_lifts_le_central_layer
