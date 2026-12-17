module

public import Erdos1160.Order6300RegularFive
public import Erdos1160.Order6300TrivialIntersection
import all Erdos1160.Order1980Simple
import all Erdos1160.PrimeSylowNormalizerIncidence
import all Erdos1160.Order1040InvolutionBudget

@[expose] public section

open Subgroup Finset

namespace Erdos1160.SeedThirteen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem order6300_seven_normalizer_cases (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 6300)
    (Q : Sylow 7 G) (t : G) (hfus : ∀ y : G, orderOf y = 2 → IsConj t y)
    (hsmall : Nat.card (centralizer ({t} : Set G)) ≤ 12) :
    2 ∣ Nat.card (normalizer (Q : Set G)) ∧
    (Nat.card (centralizer (Q : Set G)) ≤ 21 ∨ Order6300SmallAction G ∨ HasRegularPrimeGeneratorModel 25 7 G) := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hns : ¬ Group.IsSolvable G := by
    intro hh
    let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr hh)
    have hp : (Nat.card G).Prime := IsSimpleGroup.prime_card
    rw [hG] at hp
    have he := (Nat.dvd_prime hp).mp (by decide : 2 ∣ 6300)
    omega
  have h7 := actual_incidence_conditions 4 (by decide : 2 < 6300) hG
    (by decide : 6300 = 7 * 900) (by decide) hns Q
  let C := centralizer (Q : Set G)
  let N := normalizer (Q : Set G)
  have ht : ∀ d ∈ socleFactoredDivisors 900, primeSylowIncidenceConditions 4 6300 7 d →
      6300 / d = 28 ∨ 6300 / d = 126 := by decide +kernel
  rw [socleFactoredDivisors_eq] at ht
  have hN : Nat.card N = 28 ∨ Nat.card N = 126 := h7.2.1 ▸ ht _ h7.2.2.1 h7.2.2.2
  refine ⟨by rcases hN with h | h <;> rw [h] <;> decide, ?_⟩
  have hodd : ¬ 2 ∣ Nat.card C := by
    intro h
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := C) 2 h
    let y : G := a
    have hy : orderOf y = 2 := (Subgroup.orderOf_coe a).trans ha
    let D := centralizer ({y} : Set G)
    have hQ : Q.toSubgroup ≤ D := by
      intro z hz
      exact mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp a.property z hz)
    have h2 : 2 ∣ Nat.card D := hy ▸ D.orderOf_dvd_natCard (show y ∈ D from mem_centralizer_singleton_iff.mpr rfl)
    have h7D : 7 ∣ Nat.card D := h7.1 ▸ card_dvd_of_le hQ
    have h14 := Nat.le_of_dvd Nat.card_pos ((by decide : Nat.Coprime 2 7).mul_dvd_of_dvd_of_dvd h2 h7D)
    have hle := (card_centralizer_eq_of_isConj (hfus y hy)).symm.le.trans hsmall
    change Nat.card D ≤ 12 at hle
    omega
  have hCN : Nat.card C ∣ Nat.card N := card_dvd_of_le (centralizer_le_normalizer _)
  let : IsCyclic Q := isCyclic_of_prime_card h7.1
  let : IsMulCommutative Q := (inferInstance : IsCyclic Q).isMulCommutative
  have h7C : 7 ∣ Nat.card C := h7.1 ▸ card_dvd_of_le (le_centralizer (H := Q.toSubgroup))
  by_cases hc : Nat.card C ≤ 21
  · exact Or.inl hc
  apply Or.inr
  have h63 : Nat.card C = 63 := by
    have hx : ∀ k ∈ ({28,126} : Finset ℕ), ∀ d ∈ socleFactoredDivisors k,
        ¬ 2 ∣ d → 7 ∣ d → ¬ d ≤ 21 → d = 63 := by decide +kernel
    have hm : Nat.card N ∈ ({28,126} : Finset ℕ) := by rcases hN with h | h <;> simp [h]
    exact hx _ hm _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hCN, Nat.card_pos.ne'⟩) hodd h7C hc
  let A : Sylow 3 C := default
  let U := A.toSubgroup.map C.subtype
  have hU : Nat.card U = 9 := (card_map_of_injective C.subtype_injective).trans
    (sylow_card_index_of_card_eq_prime_pow_mul A (a := 2) (k := 7) h63 (by decide)).1
  let T := (A.isPGroup'.map C.subtype).toSylow (show ¬ 3 ∣ U.index by rw [index_eq_card_div, hU, hG]; decide)
  let B := centralizer (T : Set G)
  let M := normalizer (T : Set G)
  have hT : Nat.card T = 9 := hU
  let : IsMulCommutative T := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hT
  have h9 : 9 ∣ Nat.card B := hT ▸ card_dvd_of_le (le_centralizer (H := T.toSubgroup))
  have hTC : T.toSubgroup ≤ C := map_subtype_le _
  have h7B : 7 ∣ Nat.card B := h7.1 ▸ card_dvd_of_le (le_centralizer_iff.mp hTC)
  have h63B := (by decide : Nat.Coprime 7 9).mul_dvd_of_dvd_of_dvd h7B h9
  have hproper : B < M := lt_of_le_of_ne (centralizer_le_normalizer _) (fun he =>
    noncentral_sylow_normalizer_of_simple T (by rw [hT]; decide) (by rw [index_eq_card_div, hT, hG]; decide) he.ge)
  have h63M : 63 ∣ Nat.card M := h63B.trans (card_dvd_of_le hproper.le)
  have hgt : 63 < Nat.card M := (Nat.le_of_dvd Nat.card_pos h63B).trans_lt (card_lt_of_lt hproper)
  have hprod := M.card_mul_index.trans hG
  obtain ⟨a, ha⟩ := h63M
  rw [ha, Nat.mul_assoc] at hprod
  have hd : M.index ∣ 100 := ⟨a, (show a * M.index = 100 by omega).symm.trans (Nat.mul_comm _ _)⟩
  have hi : M.index < 100 := by
    have h := (Nat.mul_le_mul_right M.index (show 64 ≤ Nat.card M by omega)).trans_eq (M.card_mul_index.trans hG)
    omega
  have hh : M ≠ ⊤ := by
    intro he
    let : T.toSubgroup.Normal := normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal T.toSubgroup with he | he
    · rw [he, card_bot] at hT
      contradiction
    · rw [he, card_top, hG] at hT
      contradiction
  have hm : M.index ≡ 1 [MOD 3] := T.card_eq_index_normalizer ▸ card_sylow_modEq_one 3 G
  have htest : ∀ d ∈ socleFactoredDivisors 100, d < 100 → d ≡ 1 [MOD 3] → d ≤ 21 ∨ d = 25 := by decide +kernel
  rcases htest _ (socleFactoredDivisors_eq 100 ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩) hi hm with h | h
  · exact Or.inl ⟨inferInstance, exists_embedding_perm_of_le h (exists_embedding_of_simple_subgroup_index M hh rfl)⟩
  · exact Or.inr (order6300_regular_five_of_index G hG M h)

end Erdos1160.SeedThirteen
