module

public import Erdos1160.OddFiveComplementSeven
public import Erdos1160.LinkedSylowNormalizerIncidence
import all Erdos1160.PrimeSylowNormalizerIncidence
import all Erdos1160.Order1260SimpleDivisors
import Erdos1160.SylowMarkedTwoGenerators
import Erdos1160.SeedThirteenPrimeSocleDivisors

@[expose] public section

open Subgroup

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem order11340_generators (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 11340)
    (hns : ¬ Group.IsSolvable G) :
    ∃ z t : G, orderOf z = 7 ∧ orderOf t = 5 ∧ zpowers z ⊔ zpowers t = ⊤ := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have h₅ (S : Sylow 5 G) := actual_incidence_conditions 9 (by decide : 2 < 11340) hG
    (by decide : 11340 = 5 * 2268) (by decide) hns S
  have h₇ (S : Sylow 7 G) := actual_incidence_conditions 9 (by decide : 2 < 11340) hG
    (by decide : 11340 = 7 * 1620) (by decide) hns S
  let P : Sylow 7 G := default
  have hlink := linkedSylowIncidence_of_actual (fun S => (h₅ S).1) (fun S => (h₅ S).2.1) P (h₇ P).1 (h₇ P).2.1
  have hrow : ∀ a ∈ (2268 : ℕ).divisors, primeSylowIncidenceConditions 9 11340 5 a →
      ∀ b ∈ (1620 : ℕ).divisors, primeSylowIncidenceConditions 9 11340 7 b →
        linkedSylowIncidence 11340 5 7 a b → b = 540 := by decide +kernel
  have hr := hrow _ (h₅ default).2.2.1 (h₅ default).2.2.2 _ (h₇ P).2.2.1 (h₇ P).2.2.2 hlink
  have hN := (h₇ P).2.1
  rw [hr] at hN
  change Nat.card (normalizer (P : Set G)) = 21 at hN
  obtain ⟨w,hw⟩ := exists_prime_orderOf_dvd_card' (G := P) 7 (by rw [(h₇ P).1])
  let z : G := w.val
  have hz : orderOf z = 7 := (Subgroup.orderOf_coe w).trans hw
  obtain ⟨t,ht⟩ := exists_prime_orderOf_dvd_card' (G := G) 5 (hG ▸ (by decide : 5 ∣ 11340))
  refine ⟨z,t,hz,ht,?_⟩
  let H := zpowers z ⊔ zpowers t
  have hP : zpowers z = P.toSubgroup := eq_of_le_of_card_ge (zpowers_le.mpr w.property) (by rw [Nat.card_zpowers,hz,(h₇ P).1])
  have hPH : P.toSubgroup ≤ H := hP ▸ (show zpowers z ≤ H from le_sup_left)
  have hTH : zpowers t ≤ H := le_sup_right
  by_contra hne
  obtain ⟨f,hf⟩ := exists_embedding_of_simple_subgroup_index H hne rfl
  have hd := Subgroup.card_dvd_of_injective f hf
  rw [Nat.card_perm,Nat.card_fin,H.index_eq_card_div,hG] at hd
  have hcard := (card_lt_of_lt (lt_top_iff_ne_top.mpr hne)).trans_eq (card_top.trans hG)
  let A := P.subtype hPH
  let M := normalizer (A : Set H)
  have hA : Nat.card A = 7 := (Nat.card_congr (subgroupOfEquivOfLe hPH).toEquiv).trans (h₇ P).1
  have hi : A.index = Nat.card H / 7 := by rw [Subgroup.index_eq_card_div,hA]
  have hM : Nat.card M = Nat.card H / Nat.card (Sylow 7 H) := by
    have he := M.card_mul_index
    rw [← A.card_eq_index_normalizer] at he
    rw [← he,Nat.mul_div_cancel _ Nat.card_pos]
  have hmapA : A.toSubgroup.map H.subtype = P.toSubgroup := map_subgroupOf_eq_of_le hPH
  have hmapM : M.map H.subtype ≤ normalizer (P : Set G) := by
    rw [← P.coe_coe,← hmapA]
    exact le_normalizer_map H.subtype
  have hMd := card_dvd_of_le hmapM
  rw [card_map_of_injective H.subtype_injective,hN,hM] at hMd
  have h5 := card_dvd_of_le hTH
  rw [Nat.card_zpowers,ht] at h5
  have h7 := card_dvd_of_le hPH
  rw [(h₇ P).1] at h7
  have htab : ∀ d ∈ SeedThirteen.socleFactoredDivisors 11340, d < 11340 → (11340 / d ≤ 32 → 11340 ∣ (11340 / d).factorial) →
      5 ∣ d → 7 ∣ d → ∀ r ∈ (d / 7).divisors, r ≡ 1 [MOD 7] → d / r ∣ 21 →
        (d = 105 ∨ d = 315) ∧ r ≠ 1 := by decide +kernel
  rw [SeedThirteen.socleFactoredDivisors_eq] at htab
  obtain ⟨hsize,hnum⟩ := htab _ (Nat.mem_divisors.mpr ⟨hG ▸ H.card_subgroup_dvd_card,by decide⟩)
    hcard (fun _ => hd) h5 h7 _ (Nat.mem_divisors.mpr ⟨hi ▸ A.card_dvd_index,hi ▸ A.toSubgroup.index_ne_zero_of_finite⟩)
    (card_sylow_modEq_one 7 H) hMd
  apply hnum
  rcases hsize with hc | hc
  · exact seven_sylow_count_one_of_odd_five_complement (m := 3) (k := 21) hc
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact seven_sylow_count_one_of_odd_five_complement (m := 9) (k := 63) hc
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

end Erdos1160.SeedFourteen
