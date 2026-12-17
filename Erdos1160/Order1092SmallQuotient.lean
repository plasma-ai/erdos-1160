module

public import Erdos1160.NormalPrime

import all Erdos1160.OrderTenTwiceOddNormalPrime
import Erdos1160.PrimeSquareAutOrder
import all Erdos1160.SolvableOrderFourHundredEighty

/-!
# Normal Sylow thirteen subgroups in the small quotients of order 1092

Transfer across a Sylow two subgroup gives an odd normal complement.
The Sylow thirteen subgroup is characteristic in that complement.
-/

@[expose] public section

open CategoryTheory Subgroup

namespace Erdos1160

/-- Every group of order 182 has a normal subgroup of order thirteen. -/
theorem order182_has_normal_thirteen (G : FiniteGrp.{0}) (hG : Nat.card G = 182) :
    HasNormalPrime 13 G := by
  refine hasNormalPrime_of_twice_odd_complement G (p := 13) (m := 7)
    (by decide) (by decide) (by decide) ?_ hG
  intro H hH
  exact exists_normal_prime_of_card_mul_of_lt (by decide : Nat.Prime 13)
    (by decide : 0 < 7) (by decide) hH

/-- Every group of order 364 has a normal subgroup of order thirteen. -/
theorem order364_has_normal_thirteen (G : FiniteGrp.{0}) (hG : Nat.card G = 364) :
    HasNormalPrime 13 G := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := default
  have hP : Nat.card P = 4 ∧ P.index = 91 :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 91) hG (by decide)
  let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) hP.1
  let N := normalizer (P : Set G)
  let C := centralizer (P : Set G)
  have hAut : C.relIndex N ∣ Nat.card (MulAut P) := by
    have h := card_dvd_of_injective _ (QuotientGroup.kerLift_injective P.normalizerMonoidHom)
    rwa [normalizerMonoidHom_ker, ← index, ← relIndex] at h
  have h6 : C.relIndex N ∣ 6 := hAut.trans (card_mulAut_prime_square_dvd Nat.prime_two hP.1)
  have h91 : C.relIndex N ∣ 91 := hP.2 ▸
    ((relIndex_dvd_of_le_left N P.le_centralizer).trans (relIndex_dvd_index_of_le le_normalizer))
  have hone : C.relIndex N = 1 :=
    Nat.dvd_one.mp (show C.relIndex N ∣ 1 from Nat.dvd_gcd h6 h91)
  have hcentral : N ≤ C := relIndex_eq_one.mp hone
  let K := (MonoidHom.transferSylow P hcentral).ker
  have hcomp : K.IsComplement' (P : Subgroup G) :=
    MonoidHom.ker_transferSylow_isComplement' P hcentral
  have hK : Nat.card K = 91 := hcomp.index_eq_card.symm.trans hP.2
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let R : Sylow 13 K := default
  have hR : Nat.card R = 13 ∧ R.index = 7 :=
    sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 7) hK (by decide)
  have hdiv : Nat.card (Sylow 13 K) ∣ 7 := hR.2 ▸ R.card_dvd_index
  have hle := Nat.le_of_dvd (by decide : 0 < 7) hdiv
  have hm := card_sylow_modEq_one 13 K
  change Nat.card (Sylow 13 K) % 13 = 1 % 13 at hm
  let : Subsingleton (Sylow 13 K) := Finite.card_le_one_iff_subsingleton.mp (by omega)
  let : (R : Subgroup K).Characteristic := R.characteristic_of_normal R.normal_of_subsingleton
  exact ⟨(R : Subgroup K).map K.subtype, inferInstance,
    (Subgroup.card_map_of_injective K.subtype_injective).trans hR.1⟩

/-- Every group of order 546 has a normal subgroup of order thirteen. -/
theorem order546_has_normal_thirteen (G : FiniteGrp.{0}) (hG : Nat.card G = 546) :
    HasNormalPrime 13 G :=
  hasNormalPrime_of_twice_odd_complement G (p := 13) (m := 21)
    (by decide) (by decide) (by decide)
    (hasNormalPrime_of_unique_count_fin (by decide) (by decide) (by decide) (by decide +kernel)) hG

/-- A normal subgroup of order two, three, or six in a group of order
1092 forces a normal subgroup of order thirteen. -/
theorem order1092_normal_thirteen_of_small_kernel (G : FiniteGrp.{0}) (hG : Nat.card G = 1092)
    (K : Subgroup G) [K.Normal] (hK : Nat.card K = 2 ∨ Nat.card K = 3 ∨ Nat.card K = 6) :
    HasNormalPrime 13 G := by
  let Q := FiniteGrp.of (G ⧸ K)
  have hQ : HasNormalPrime 13 Q := by
    rcases hK with h | h | h
    · have hcard : Nat.card Q = 546 := by
        change Nat.card (G ⧸ K) = 546
        rw [← K.index_eq_card, K.index_eq_card_div, hG, h]
      exact order546_has_normal_thirteen Q hcard
    · have hcard : Nat.card Q = 364 := by
        change Nat.card (G ⧸ K) = 364
        rw [← K.index_eq_card, K.index_eq_card_div, hG, h]
      exact order364_has_normal_thirteen Q hcard
    · have hcard : Nat.card Q = 182 := by
        change Nat.card (G ⧸ K) = 182
        rw [← K.index_eq_card, K.index_eq_card_div, hG, h]
      exact order182_has_normal_thirteen Q hcard
  obtain ⟨T, hTnormal, hT⟩ := hQ
  have hcop : Nat.Coprime 13 (Nat.card K) := by
    rcases hK with h | h | h <;> rw [h] <;> decide
  have hkpos : 0 < Nat.card K := Nat.card_pos
  have hkle : Nat.card K ≤ 6 := by omega
  refine normal_prime_of_quotient_prime K (by decide : Nat.Prime 13) rfl hcop ?_ T hTnormal hT
  intro d hd hm
  have hle := (Nat.le_of_dvd hkpos hd).trans hkle
  change d % 13 = 1 % 13 at hm
  omega

end Erdos1160

/--
info: 'Erdos1160.order1092_normal_thirteen_of_small_kernel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1092_normal_thirteen_of_small_kernel
