module

public import Erdos1160.NormalPrime
public import Erdos1160.OddPartThreeSplitCount
import Erdos1160.NineSolvable
import Erdos1160.OrderNineOverTwoGroup
import Erdos1160.SolvableOddCoreQuotient
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Normal subgroups at order 144

The quotient by the Sylow two core has a normal Hall subgroup of order nine.
Unless the Sylow two subgroup is already normal, its core has order at most
eight. The preimage of the Hall subgroup then supplies a normal odd subgroup.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private theorem exists_normal_three_or_nine_of_small_normal_two
    {G : Type} [Group G] [Finite G] (K : Subgroup G) [K.Normal]
    (hKpow : IsPGroup 2 K) (hKle : Nat.card K ≤ 8)
    (H : Subgroup (G ⧸ K)) [H.Normal] (hH : Nat.card H = 9) :
    ∃ L : Subgroup G, L.Normal ∧ (Nat.card L = 3 ∨ Nat.card L = 9) := by
  let π := QuotientGroup.mk' K
  let W := H.comap π
  let : W.Normal := Subgroup.normal_comap π
  have hKW : K ≤ W := QuotientGroup.le_comap_mk' K H
  let J := K.subgroupOf W
  let hJn : J.Normal := (inferInstance : K.Normal).subgroupOf W
  let eJ := Subgroup.subgroupOfEquivOfLe hKW
  have hi : J.index = 9 := by
    change K.relIndex W = 9
    have hπK : π.ker = K := QuotientGroup.ker_mk' K
    rw [← hπK, Subgroup.relIndex_ker W π]
    change Nat.card ((H.comap π).map π) = 9
    rw [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective K) H]
    exact hH
  have hj : Nat.card J ≤ 8 := (Nat.card_congr eJ.toEquiv).trans_le hKle
  let : J.Normal := hJn
  obtain ⟨L, hLc, hL⟩ := exists_characteristic_three_or_nine_of_small_normal_two
    J (hKpow.of_equiv eJ.symm) hj hi
  let : L.Characteristic := hLc
  have hc : Nat.card (L.map W.subtype) = Nat.card L :=
    Subgroup.card_map_of_injective W.subtype_injective
  exact ⟨L.map W.subtype, inferInstance, hL.imp (hc.trans ·) (hc.trans ·)⟩

/-- Each group of order 144 has a normal Sylow two subgroup or a normal
subgroup of order three or nine. -/
theorem order_one_hundred_forty_four_normal_sylow_or_three
    (G : FiniteGrp.{0}) (hG : Nat.card G = 144) :
    HasNormalSylowTwo G ∨ HasNormalPrime 3 G ∨
      ∃ L : Subgroup G, L.Normal ∧ Nat.card L = 9 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := default
  let K := P.normalCore
  by_cases he : K = (P : Subgroup G)
  · exact Or.inl ⟨P, he ▸ (inferInstance : K.Normal)⟩
  have hKlt : K < (P : Subgroup G) := lt_of_le_of_ne P.normalCore_le he
  have hP : Nat.card P = 16 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 4) (k := 9) hG (by decide)).1
  have hKlt16 : Nat.card K < 16 := hP ▸ Subgroup.card_lt_of_lt hKlt
  have hKd : Nat.card K ∣ 2 ^ 4 := by
    change Nat.card K ∣ 16
    rw [← hP]
    exact Subgroup.card_dvd_of_le P.normalCore_le
  obtain ⟨i, hi, hc⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hKd
  have hi3 : i ≤ 3 := by
    by_contra! h
    have hge : 16 ≤ Nat.card K := hc ▸ Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have hKle : Nat.card K ≤ 8 :=
    hc ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hi3
  have hKpow : IsPGroup 2 K := P.isPGroup'.to_le P.normalCore_le
  let : Group.IsSolvable G := isSolvable_of_card_two_pow_mul_nine (a := 4) hG
  obtain ⟨b, _, hQ, _⟩ := exists_card_sylow_core_quotient P
    (a := 4) (k := 9) hG (by decide)
  have hcore (N : Subgroup (G ⧸ K)) (hn : N.Normal) (hp : IsPGroup 2 N) : N = ⊥ :=
    normal_pgroup_eq_bot_sylowCore_quotient P N hp
  obtain ⟨H, hHn, hH, _, _⟩ :=
    exists_normal_abelian_odd_hall_of_card_two_pow_mul_nine_or_fifteen
      (a := b) (q := 9) (Or.inl rfl) hQ hcore
  let : H.Normal := hHn
  obtain ⟨L, hLn, hL⟩ :=
    exists_normal_three_or_nine_of_small_normal_two K hKpow hKle H hH
  exact Or.inr (hL.imp (fun h => ⟨L, hLn, h⟩) (fun h => ⟨L, hLn, h⟩))

/-- info: 'Erdos1160.order_one_hundred_forty_four_normal_sylow_or_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order_one_hundred_forty_four_normal_sylow_or_three

end Erdos1160
