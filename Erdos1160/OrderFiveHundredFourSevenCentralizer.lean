module

public import Erdos1160.OrderFiveHundredFourSimpleSylow
public import Mathlib.GroupTheory.Transfer

/-!
# Seven-element centralizers at order five hundred four

A Sylow seven centralizer is either the Sylow subgroup or its normalizer.
Burnside transfer rules out the second case in a simple group.
-/

@[expose] public section

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G] [IsSimpleGroup G] [Fact (Nat.Prime 7)]

/-- A Sylow seven subgroup in a simple group of order five hundred four is self-centralizing. -/
theorem centralizer_sylow_seven_of_order504_eq (hG : Nat.card G = 504) (P : Sylow 7 G) :
    Subgroup.centralizer (P : Set G) = (P : Subgroup G) := by
  let C := Subgroup.centralizer (P : Set G)
  let N := Subgroup.normalizer (P : Set G)
  have hP := sylowSeven_card_of_order504 hG P
  have hN := order_five_hundred_four_simple_card_normalizer_seven hG P
  let : IsCyclic P := isCyclic_of_prime_card hP
  let : CommGroup P := IsCyclic.commGroup
  have hPC : (P : Subgroup G) ≤ C := Subgroup.le_centralizer _
  have hCN : C ≤ N := Subgroup.centralizer_le_normalizer _
  have hCd : Nat.card C ∣ 14 := hN ▸ Subgroup.card_dvd_of_le hCN
  have hPd : 7 ∣ Nat.card C := hP ▸ Subgroup.card_dvd_of_le hPC
  have hcases : ∀ n : Fin 15, n.val ∣ 14 → 7 ∣ n.val → n.val = 7 ∨ n.val = 14 := by
    decide +kernel
  obtain hC | hC :=
    hcases ⟨Nat.card C, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hCd)⟩ hCd hPd
  · exact (Subgroup.eq_of_le_of_card_ge hPC (hC.trans hP.symm).le).symm
  · have heq : C = N := Subgroup.eq_of_le_of_card_ge hCN (hN.trans hC.symm).le
    have hNC : N ≤ C := heq.ge
    let K := (MonoidHom.transferSylow P hNC).ker
    have hindex : P.index = 72 :=
      (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 72) hG (by decide)).2
    have hK : Nat.card K = 72 :=
      (MonoidHom.ker_transferSylow_isComplement' P hNC).index_eq_card.symm.trans hindex
    obtain hbot | htop := IsSimpleGroup.eq_bot_or_eq_top_of_normal K
    · rw [hbot, Subgroup.card_bot] at hK
      omega
    · rw [htop, Subgroup.card_top, hG] at hK
      omega

/-- A nonidentity element of a Sylow seven subgroup has that subgroup as its full centralizer. -/
theorem centralizer_nonidentity_of_sylow_seven_eq (hG : Nat.card G = 504) (P : Sylow 7 G)
    {x : G} (hx : x ∈ P) (hne : x ≠ 1) :
    Subgroup.centralizer ({x} : Set G) = (P : Subgroup G) := by
  have hP := sylowSeven_card_of_order504 hG P
  have hxd := hP ▸ (P : Subgroup G).orderOf_dvd_natCard hx
  have hxo := ((Nat.dvd_prime Nat.prime_seven).mp hxd).resolve_left
    (fun he => hne (orderOf_eq_one_iff.mp he))
  have hgen : Subgroup.zpowers x = (P : Subgroup G) :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hx)
      (hP.trans ((Nat.card_zpowers x).trans hxo).symm).le
  rw [← Subgroup.centralizer_closure, ← Subgroup.zpowers_eq_closure, hgen]
  exact centralizer_sylow_seven_of_order504_eq hG P

end Erdos1160

/-- info: 'Erdos1160.centralizer_nonidentity_of_sylow_seven_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.centralizer_nonidentity_of_sylow_seven_eq
