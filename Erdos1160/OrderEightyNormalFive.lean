module

public import Erdos1160.OrderFortyEightNormalThree
import Erdos1160.SylowCore
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Marked complements for the normal Sylow five family at order eighty

An action on the cyclic group of order five is a character to a cyclic
four group. A character whose image lies in the subgroup of order two
is covered by the marked binary table. Only the onto characters need
the separate chart.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

private abbrev Four := Multiplicative (ZMod 4)
private abbrev Five := CyclicPrime 5

private theorem five_card : Nat.card Five = 5 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private noncomputable def automorphism_five_mulEquiv_four : MulAut Five ≃* Four := by
  have hUnits : IsCyclic (ZMod (Nat.card Five))ˣ := by
    rw [five_card]
    exact ZMod.isCyclic_units_prime Nat.prime_five
  let : IsCyclic (MulAut Five) := (IsCyclic.mulAutMulEquiv Five).isCyclic.mpr hUnits
  have hAut : Nat.card (MulAut Five) = 4 := by
    rw [IsCyclic.card_mulAut, five_card]
    decide
  have hFour : Nat.card Four = 4 := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  exact mulEquivOfCyclicCardEq (hAut.trans hFour.symm)

private def intoEvenFour (x : CentralTwo) : Four :=
  Multiplicative.ofAdd (2 * (x.toAdd.val : ZMod 4))

private def evenFourHom : CentralTwo →* Four where
  toFun := intoEvenFour
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

private theorem even_four_hom_injective : Function.Injective evenFourHom := by
  have h : ∀ x y : CentralTwo, intoEvenFour x = intoEvenFour y → x = y := by decide +kernel
  exact fun _ _ hxy => h _ _ hxy

private theorem exists_even_four_preimage : ∀ y : Four,
    (¬ (y.toAdd = 1 ∨ y.toAdd = 3)) → ∃ x : CentralTwo, intoEvenFour x = y := by
  decide +kernel

private theorem binary_character_of_no_odd {P : Type*} [Group P] (χ : P →* Four)
    (hχ : ¬ ∃ x, (χ x).toAdd = 1 ∨ (χ x).toAdd = 3) :
    ∃ b : P →* CentralTwo, evenFourHom.comp b = χ := by
  have h (x : P) : ∃ a : CentralTwo, evenFourHom a = χ x :=
    exists_even_four_preimage (χ x) (fun hx => hχ ⟨x, hx⟩)
  let b : P →* CentralTwo :=
    { toFun := fun x => (h x).choose
      map_one' := by
        apply even_four_hom_injective
        rw [(h 1).choose_spec, map_one, map_one]
      map_mul' := fun x y => by
        apply even_four_hom_injective
        rw [(h (x * y)).choose_spec, map_mul χ, map_mul evenFourHom,
          (h x).choose_spec, (h y).choose_spec] }
  exact ⟨b, MonoidHom.ext fun x => (h x).choose_spec⟩

/-- The 42 binary marked models and a chart of the onto characters bound the
number of order-eighty classes with a normal Sylow five subgroup. -/
theorem normal_five_eighty_classes_le_of_onto_cover {n : ℕ}
    (M : Fin n → FiniteGrp.{0}) (mark : ∀ j, M j →* Multiplicative (ZMod 4))
    (hcover : ∀ (P : Type) [Group P] [Finite P], Nat.card P = 16 →
      ∀ χ : P →* Multiplicative (ZMod 4),
        (∃ x, (χ x).toAdd = 1 ∨ (χ x).toAdd = 3) →
          ∃ j, ∃ e : P ≃* M j, ∀ x, mark j (e x) = χ x) :
    gWith (HasNormalPrime 5) 80 ≤ 42 + n := by
  classical
  let I := Fin 42 ⊕ Fin n
  let src : I → FiniteGrp.{0}
    | Sum.inl j => FiniteGrp.of (OrderSixteenMarkedRep j)
    | Sum.inr j => M j
  let χmodel : (i : I) → src i →* Four
    | Sum.inl j => evenFourHom.comp (orderSixteenMarkedCharacter j)
    | Sum.inr j => mark j
  have hMarked (P : Type) [Group P] [Finite P] (hP : Nat.card P = 16) (χ : P →* Four) :
      ∃ i : I, ∃ e : P ≃* src i, ∀ x, χmodel i (e x) = χ x := by
    by_cases hχ : ∃ x, (χ x).toAdd = 1 ∨ (χ x).toAdd = 3
    · obtain ⟨j, e, he⟩ := hcover P hP χ hχ
      exact ⟨Sum.inr j, e, he⟩
    · obtain ⟨b, hb⟩ := binary_character_of_no_odd χ hχ
      obtain ⟨j, e, he⟩ := order_sixteen_marked_cover P hP b
      refine ⟨Sum.inl j, e, fun x => ?_⟩
      change evenFourHom (orderSixteenMarkedCharacter j (e x)) = χ x
      rw [he x]
      exact DFunLike.congr_fun hb x
  let μ := automorphism_five_mulEquiv_four
  let act (i : I) : src i →* MulAut Five := μ.symm.toMonoidHom.comp (χmodel i)
  let (P : Type) [Group P] [Finite P] (φ : P →* MulAut Five) : Finite (Five ⋊[φ] P) :=
    Finite.of_equiv (Five × P) SemidirectProduct.equivProd.symm
  let code (i : I) := cls (FiniteGrp.of (Five ⋊[act i] (src i)))
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hsub : classesWith (HasNormalPrime 5) 80 ⊆ Set.range code := by
    rintro _ ⟨G, ⟨hG, N, hNnormal, hN⟩, rfl⟩
    let : N.Normal := hNnormal
    let P : Sylow 2 G := Classical.choice inferInstance
    have hP : Nat.card P = 16 :=
      (sylow_card_index_of_card_eq_prime_pow_mul P (a := 4) (k := 5) hG (by decide)).1
    have hc : N.IsComplement' (P : Subgroup G) :=
      Subgroup.isComplement'_of_coprime (by rw [hN, hP, hG]) (by rw [hN, hP]; decide)
    let eN : N ≃* Five := mulEquivOfPrimeCardEq hN five_card
    let φ := N.normalizerMonoidHom.comp (Subgroup.inclusion
      (show (P : Subgroup G) ≤ Subgroup.normalizer (N : Set G) from N.normalizer_eq_top ▸ le_top))
    let φ' := (MulAut.congr eN).toMonoidHom.comp (φ.comp (MulEquiv.refl P).symm.toMonoidHom)
    let f := (SemidirectProduct.mulEquivSubgroup hc).symm.trans
      (SemidirectProduct.congr' (φ₁ := φ) eN (MulEquiv.refl P))
    obtain ⟨j, e, he⟩ := hMarked P hP (μ.toMonoidHom.comp φ')
    have hact (x : P) : act j (e x) = φ' x := μ.injective (by
      simpa only [act, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.apply_symm_apply] using he x)
    let m := SemidirectProduct.congr (φ₁ := φ') (φ₂ := act j) (MulEquiv.refl Five) e fun x => by
      rw [hact]
      exact MulEquiv.ext fun _ => rfl
    exact ⟨j, (cls_eq_iff _ _).2 ⟨(f.trans m).symm⟩⟩
  calc
    gWith (HasNormalPrime 5) 80 ≤ (Set.range code).ncard := Set.ncard_le_ncard hsub (Set.finite_range code)
    _ ≤ Nat.card I := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = 42 + n := by simp [I]

end Erdos1160

/-- info: 'Erdos1160.normal_five_eighty_classes_le_of_onto_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_five_eighty_classes_le_of_onto_cover
