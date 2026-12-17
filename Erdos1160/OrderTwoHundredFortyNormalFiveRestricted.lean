module

public import Erdos1160.NormalPrimeRestrictedComplementActions
import Erdos1160.OrderFortyEightNonnormalThreeActions
import Erdos1160.OrderFifteenCyclic
import Erdos1160.SylowCore

/-!
# Groups of order 240 with normal Sylow five and nonnormal Sylow three
-/

@[expose] public section

namespace Erdos1160

private theorem complement_has_nonnormal_three (G : FiniteGrp.{0}) (N K : Subgroup G)
    (hG : Nat.card G = 240) (hno : ¬ HasNormalPrime 3 G) (hNn : N.Normal)
    (hN : Nat.card N = 5) (hC : N.IsComplement' K) :
    ¬ HasNormalPrime 3 (FiniteGrp.of K) := by
  rintro ⟨U, hUn, hU⟩
  let T : Subgroup K := U
  have hT : Nat.card T = 3 := hU
  have hTn : T.Normal := hUn
  let : N.Normal := hNn
  let e := (SemidirectProduct.mulEquivSubgroup hC).symm
  let π : G →* K := SemidirectProduct.rightHom.comp e.toMonoidHom
  have hπ : Function.Surjective π := SemidirectProduct.rightHom_surjective.comp e.surjective
  let P := T.comap π
  let : P.Normal := hTn.comap π
  have hK : Nat.card K = 48 := by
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
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : IsCyclic P := isCyclic_of_card_fifteen hP
  let S : Sylow 3 P := default
  have hA : Nat.card S = 3 := by
    simpa only [pow_one] using (sylow_card_index_of_card_eq_prime_pow_mul S (a := 1) (k := 5)
      hP (by decide)).1
  let A : Subgroup P := S
  have hAn : A.Normal := inferInstance
  let : A.Characteristic := S.characteristic_of_normal hAn
  exact hno ⟨A.map P.subtype, inferInstance,
    (Subgroup.card_map_of_injective P.subtype_injective).trans hA⟩

/-- Nonnormal Sylow three restricts the normal Sylow five family at order 240
to at most 84 classes. -/
theorem gWith_order240_normal_five_nonnormal_three_le :
    gWith (fun G => HasNormalPrime 5 G ∧ ¬ HasNormalPrime 3 G) 240 ≤ 84 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h := normal_prime_classes_le_of_restricted_complement_actions 5 48 4
    (fun G => ¬ HasNormalPrime 3 G) (fun G => ¬ HasNormalPrime 3 G) (by decide)
    complement_has_nonnormal_three (fun P hP hP3 =>
      card_actions_of_order_forty_eight_on_five_le_four P hP hP3)
  exact h.trans (Nat.mul_le_mul_left 4 gWith_order48_nonnormal_three_le)

end Erdos1160
