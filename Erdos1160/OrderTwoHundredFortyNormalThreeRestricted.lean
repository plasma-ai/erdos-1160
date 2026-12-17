module

public import Erdos1160.NormalPrimeRestrictedComplements
import all Erdos1160.SolvableOrderTwoHundredForty
import Erdos1160.OrderEightyNormalTwoTight
import Erdos1160.OrderEightySylow
import Erdos1160.SylowCore

/-!
# Groups of order 240 with normal Sylow three and nonnormal Sylow five
-/

@[expose] public section

namespace Erdos1160

private theorem complement_has_nonnormal_five (G : FiniteGrp.{0}) (N K : Subgroup G)
    (hG : Nat.card G = 240) (hno : ¬ HasNormalPrime 5 G) (hNn : N.Normal)
    (hN : Nat.card N = 3) (hC : N.IsComplement' K) :
    ¬ HasNormalPrime 5 (FiniteGrp.of K) := by
  rintro ⟨U, hUn, hU⟩
  let T : Subgroup K := U
  have hT : Nat.card T = 5 := hU
  have hTn : T.Normal := hUn
  let : N.Normal := hNn
  let e := (SemidirectProduct.mulEquivSubgroup hC).symm
  let π : G →* K := SemidirectProduct.rightHom.comp e.toMonoidHom
  have hπ : Function.Surjective π := SemidirectProduct.rightHom_surjective.comp e.surjective
  let P := T.comap π
  let : P.Normal := hTn.comap π
  have hK : Nat.card K = 80 := by
    have h := N.card_mul_index
    rw [hN, hG, hC.symm.index_eq_card] at h
    omega
  have hi : P.index = 16 := by
    change (T.comap π).index = 16
    rw [T.index_comap_of_surjective hπ, T.index_eq_card_div, hK, hT]
  have hP : Nat.card P = 15 := by
    have h := P.card_mul_index
    rw [hi, hG] at h
    omega
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨A, hAn, hA⟩ := exists_normal_prime_of_card_mul_of_lt Nat.prime_five (m := 3)
    (by decide) (by decide) hP
  let S : Sylow 5 P := Sylow.ofCard A (by rw [hA, hP]; decide +kernel)
  let : A.Characteristic := S.characteristic_of_normal hAn
  exact hno ⟨A.map P.subtype, inferInstance,
    (Subgroup.card_map_of_injective P.subtype_injective).trans hA⟩

/-- At most sixteen classes have normal Sylow three and nonnormal Sylow five. -/
theorem gWith_order240_normal_three_nonnormal_five_le :
    gWith (fun G => HasNormalPrime 3 G ∧ ¬ HasNormalPrime 5 G) 240 ≤ 16 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h80 : gWith (fun G => ¬ HasNormalPrime 5 G) 80 ≤ 1 := by
    refine (Set.ncard_le_ncard ?_ (classesWith_finite _ 80)).trans
      normal_sylow_two_non_normal_five_eighty_classes_le_one
    rintro c ⟨G, ⟨hG, hG5⟩, hcls⟩
    exact ⟨G, ⟨hG, (order_eighty_has_normal_sylow G hG).resolve_left hG5, hG5⟩, hcls⟩
  have h := normal_prime_classes_le_of_restricted_complements 3 80 16
    (fun G => ¬ HasNormalPrime 5 G) (fun G => ¬ HasNormalPrime 5 G) (by decide)
    complement_has_nonnormal_five card_actions_on_three_of_card_eighty_le
  exact h.trans (Nat.mul_le_mul_left 16 h80)

end Erdos1160

/-- info: 'Erdos1160.gWith_order240_normal_three_nonnormal_five_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order240_normal_three_nonnormal_five_le
