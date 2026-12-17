module

public import Erdos1160.Definitions
import Erdos1160.NormalPrimeEightMarkedCover
import Erdos1160.OrderEightBinaryMarked
import Erdos1160.OrderEightQuaternaryChart
import Erdos1160.OrderFiftySix
import Erdos1160.OrderFiftySixNormalTwoTight
import Erdos1160.PrimeTimesSmaller

/-!
# Small mixed-prime bounds from marked order-eight complements

The normal prime kernels at orders 56 and 88 have binary actions. At
order 104 there are also two marked onto actions to the cyclic four group.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

private def binaryModel (j : Fin 12) : FiniteGrp.{0} :=
  FiniteGrp.of (OrderEightParent (orderEightBinaryGroupId j))

private theorem normal_prime_eight_binary_le {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ht : p.totient = 2 * m) (hm : ¬ 2 ∣ m) :
    gWith (HasNormalPrime p) (p * 8) ≤ 12 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S : Sylow 2 (MulAut (CyclicPrime p)) := Classical.choice inferInstance
  obtain ⟨u⟩ := nonempty_sylow_two_cyclicPrime_mulEquiv (a := 1) hp S ht hm
  exact (normal_prime_eight_classes_le_of_marked_cover hp hp2 S u binaryModel
    orderEightBinaryCharacter order_eight_binary_marked_cover).trans_eq (Nat.card_fin 12)

private theorem g_le_normal_prime_eight_of_lt {p : ℕ} (hp : p.Prime) (hlt : 8 < p) :
    g (p * 8) ≤ gWith (HasNormalPrime p) (p * 8) := by
  apply Set.ncard_le_ncard ?_ (classesWith_finite _ _)
  rintro _ ⟨G, hG, rfl⟩
  exact ⟨G, ⟨hG, exists_normal_prime_of_card_mul_of_lt hp (by decide) hlt hG⟩, rfl⟩

/-- At most thirteen isomorphism classes of groups have order fifty-six. -/
theorem g_fifty_six_le_thirteen : g 56 ≤ 13 := by
  let A := classesWith (HasNormalPrime 7) 56
  let B := classesWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalPrime 7 G) 56
  have hCover : cls '' {G : FiniteGrp.{0} | Nat.card G = 56} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    by_cases h7 : HasNormalPrime 7 G
    · exact Or.inl ⟨G, ⟨hG, h7⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, (order_fifty_six_has_normal_sylow G hG).resolve_left h7, h7⟩, rfl⟩
  have hA : A.ncard ≤ 12 := normal_prime_eight_binary_le (m := 3) Nat.prime_seven
    (by decide) (by decide) (by decide)
  have hB : B.ncard ≤ 1 := normal_sylow_two_non_normal_seven_fifty_six_classes_le_one
  calc
    g 56 ≤ (A ∪ B).ncard := Set.ncard_le_ncard hCover
      ((classesWith_finite _ 56).union (classesWith_finite _ 56))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ 13 := Nat.add_le_add hA hB

/-- At most twelve isomorphism classes of groups have order eighty-eight. -/
theorem g_eighty_eight_le_twelve : g 88 ≤ 12 :=
  (g_le_normal_prime_eight_of_lt Nat.prime_eleven (by decide)).trans
    (normal_prime_eight_binary_le (m := 5) Nat.prime_eleven (by decide) (by decide) (by decide))

private abbrev Four := Multiplicative (ZMod 4)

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

/-- At most fourteen isomorphism classes of groups have order 104. -/
theorem g_one_hundred_four_le_fourteen : g 104 ≤ 14 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : Nat.Prime 13 := by decide
  let S : Sylow 2 (MulAut (CyclicPrime 13)) := Classical.choice inferInstance
  obtain ⟨u⟩ := nonempty_sylow_two_cyclicPrime_mulEquiv (a := 2) (m := 3) hp S
    (by decide) (by decide)
  let I := Fin 12 ⊕ Fin 2
  let src : I → FiniteGrp.{0}
    | Sum.inl j => binaryModel j
    | Sum.inr j => FiniteGrp.of (OrderEightParent (orderEightQuaternaryGroupId j))
  let mark : ∀ i, src i →* Four
    | Sum.inl j => evenFourHom.comp (orderEightBinaryCharacter j)
    | Sum.inr j => orderEightQuaternaryCharacter j
  have hCover (P : Type) [Group P] [Finite P] (hP : Nat.card P = 8) (χ : P →* Four) :
      ∃ j, ∃ e : P ≃* src j, ∀ x, mark j (e x) = χ x := by
    by_cases hχ : ∃ x, (χ x).toAdd = 1 ∨ (χ x).toAdd = 3
    · obtain ⟨j, e, he⟩ := order_eight_onto_quaternary_marked_cover P hP χ hχ
      exact ⟨Sum.inr j, e, he⟩
    · obtain ⟨b, hb⟩ := binary_character_of_no_odd χ hχ
      obtain ⟨j, e, he⟩ := order_eight_binary_marked_cover P hP b
      refine ⟨Sum.inl j, e, fun x => ?_⟩
      change evenFourHom (orderEightBinaryCharacter j (e x)) = χ x
      rw [he x]
      exact DFunLike.congr_fun hb x
  change g (13 * 8) ≤ 14
  calc
    g (13 * 8) ≤ gWith (HasNormalPrime 13) (13 * 8) := g_le_normal_prime_eight_of_lt hp (by decide)
    _ ≤ Nat.card I := normal_prime_eight_classes_le_of_marked_cover hp
      (by decide) S u src mark hCover
    _ = 14 := by simp [I]

end Erdos1160

/-- info: 'Erdos1160.g_fifty_six_le_thirteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_fifty_six_le_thirteen

/-- info: 'Erdos1160.g_eighty_eight_le_twelve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_eighty_eight_le_twelve

/-- info: 'Erdos1160.g_one_hundred_four_le_fourteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_one_hundred_four_le_fourteen
