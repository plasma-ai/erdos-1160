module

public import Erdos1160.NormalPrime
public import Erdos1160.OddPartThreeSplitCount
public import Erdos1160.OrderNineOverTwoGroup
import all Erdos1160.OrderFortyEightNormalTwo
import Erdos1160.NineSolvable
import Erdos1160.SolvableOddCoreQuotient

/-!
# Normal subgroups at order 288

The Sylow two core has order at most sixteen unless it is the entire Sylow
subgroup. A core of order at most eight, or a nonelementary core of order
sixteen, gives a characteristic odd subgroup in the preimage of the normal
odd Hall subgroup of the core quotient.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private theorem exists_normal_three_or_nine_over_normal_two
    {G : Type} [Group G] [Finite G] (K : Subgroup G) [K.Normal]
    (hKpow : IsPGroup 2 K) (hAut : ¬ 9 ∣ Nat.card (MulAut K))
    (H : Subgroup (G ⧸ K)) [H.Normal] (hH : Nat.card H = 9) :
    ∃ L : Subgroup G, L.Normal ∧ (Nat.card L = 3 ∨ Nat.card L = 9) := by
  let π := QuotientGroup.mk' K
  let W := H.comap π
  let : W.Normal := Subgroup.normal_comap π
  have hKW : K ≤ W := QuotientGroup.le_comap_mk' K H
  let J := K.subgroupOf W
  let : J.Normal := (inferInstance : K.Normal).subgroupOf W
  let eJ := Subgroup.subgroupOfEquivOfLe hKW
  have hi : J.index = 9 := by
    change K.relIndex W = 9
    rw [← QuotientGroup.ker_mk' K, Subgroup.relIndex_ker W π]
    change Nat.card ((H.comap π).map π) = 9
    rwa [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective K) H]
  have hJAut : ¬ 9 ∣ Nat.card (MulAut J) := by
    rw [Nat.card_congr (MulAut.congr eJ).toEquiv]
    exact hAut
  obtain ⟨L, hLc, hL⟩ := exists_characteristic_three_or_nine_of_normal_two_of_aut_bound
    J (hKpow.of_equiv eJ.symm) hi hJAut
  let : L.Characteristic := hLc
  have hc : Nat.card (L.map W.subtype) = Nat.card L :=
    Subgroup.card_map_of_injective W.subtype_injective
  exact ⟨L.map W.subtype, inferInstance, hL.imp (hc.trans ·) (hc.trans ·)⟩

private theorem eq_binaryFour_or_nine_not_dvd_mulAut (P : FiniteGrp.{0})
    (hcard : Nat.card P = 16) :
    Nonempty (P ≃* Multiplicative (Fin 4 → ZMod 2)) ∨ ¬ 9 ∣ Nat.card (MulAut P) := by
  classical
  by_cases hP : cls P = cls BinaryFour
  · exact Or.inl ((cls_eq_iff _ _).mp hP)
  right
  intro h9
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Finite (MulAut P) := Finite.of_injective
    (fun e : MulAut P => (e : P → P)) DFunLike.coe_injective
  let S : Sylow 3 (MulAut P) := default
  have hS := order_sixteen_sylow_three_part_le hcard S
  simp only [hP, ↓reduceIte] at hS
  have hdiv : 9 ∣ Nat.card S := S.pow_dvd_card_of_pow_dvd_card (n := 2) h9
  exact (by omega : ¬ 9 ≤ Nat.card S) (Nat.le_of_dvd Nat.card_pos hdiv)

/-- At order 288 there is a normal Sylow two, a normal subgroup of order
three or nine, or a normal elementary abelian subgroup of order sixteen. -/
theorem order_two_hundred_eighty_eight_normal_cases (G : FiniteGrp.{0})
    (hG : Nat.card G = 288) :
    HasNormalSylowTwo G ∨ HasNormalPrime 3 G ∨
      (∃ L : Subgroup G, L.Normal ∧ Nat.card L = 9) ∨
      ∃ K : Subgroup G, ∃ _ : K.Normal,
        Nonempty (K ≃* Multiplicative (Fin 4 → ZMod 2)) ∧ Nat.card (G ⧸ K) = 18 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := default
  let K := P.normalCore
  by_cases he : K = (P : Subgroup G)
  · exact Or.inl ⟨P, he ▸ (inferInstance : K.Normal)⟩
  have hP : Nat.card P = 32 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 5) (k := 9) hG (by decide)).1
  have hKlt : Nat.card K < 32 := hP ▸ Subgroup.card_lt_of_lt (lt_of_le_of_ne P.normalCore_le he)
  have hKd : Nat.card K ∣ 2 ^ 5 := by
    change Nat.card K ∣ 32
    rw [← hP]
    exact Subgroup.card_dvd_of_le P.normalCore_le
  obtain ⟨i, hi, hc⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hKd
  have hi4 : i ≤ 4 := by
    by_contra! h
    have hge : 32 ≤ Nat.card K := hc ▸ Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have hKpow : IsPGroup 2 K := P.isPGroup'.to_le P.normalCore_le
  have hKcase : (Nonempty (K ≃* Multiplicative (Fin 4 → ZMod 2)) ∧ Nat.card K = 16) ∨
      ¬ 9 ∣ Nat.card (MulAut K) := by
    by_cases hi3 : i ≤ 3
    · exact Or.inr (nine_not_dvd_card_mulAut_of_small_two_group hKpow
        (hc ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hi3))
    have hk16 : Nat.card K = 16 := hc.trans (by rw [show i = 4 by omega]; decide)
    exact (eq_binaryFour_or_nine_not_dvd_mulAut (FiniteGrp.of K) hk16).imp
      (fun h => ⟨h, hk16⟩) id
  rcases hKcase with ⟨heK, hK⟩ | hAut
  · refine Or.inr (Or.inr (Or.inr ⟨K, inferInstance, heK, ?_⟩))
    rw [← Subgroup.index_eq_card]
    have hidx := K.card_mul_index
    rw [hK, hG] at hidx
    omega
  let : Group.IsSolvable G := isSolvable_of_card_two_pow_mul_nine (a := 5) hG
  obtain ⟨b, _, hQ, _⟩ := exists_card_sylow_core_quotient P
    (a := 5) (k := 9) hG (by decide)
  have hcore (N : Subgroup (G ⧸ K)) (hn : N.Normal) (hp : IsPGroup 2 N) : N = ⊥ :=
    normal_pgroup_eq_bot_sylowCore_quotient P N hp
  obtain ⟨H, hHn, hH, _, _⟩ :=
    exists_normal_abelian_odd_hall_of_card_two_pow_mul_nine_or_fifteen
      (a := b) (q := 9) (Or.inl rfl) hQ hcore
  let : H.Normal := hHn
  obtain ⟨L, hLn, hL⟩ := exists_normal_three_or_nine_over_normal_two K hKpow hAut H hH
  rcases hL with h | h
  · exact Or.inr (Or.inl ⟨L, hLn, h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨L, hLn, h⟩))

/-- info: 'Erdos1160.order_two_hundred_eighty_eight_normal_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order_two_hundred_eighty_eight_normal_cases

end Erdos1160
