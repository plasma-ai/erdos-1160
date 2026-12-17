module

public import Erdos1160.PrimeLineNormalizer
public import Erdos1160.SeedThirteenPrimeSocleDivisors
import all Erdos1160.PrimeSylowNormalizerIncidence

@[expose] public section

open Subgroup Finset

namespace Erdos1160.SeedThirteen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem false_of_simple_order6600 (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 6600) :
    False := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hns : ¬ Group.IsSolvable G := by
    intro hh
    let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr hh)
    have hp : (Nat.card G).Prime := IsSimpleGroup.prime_card
    rw [hG] at hp
    have he := (Nat.dvd_prime hp).mp (by decide : 2 ∣ 6600)
    omega
  have h11 (P : Sylow 11 G) := actual_incidence_conditions 4 (by decide : 2 < 6600) hG
    (by decide : 6600 = 11 * 600) (by decide) hns P
  have h3 (P : Sylow 3 G) := actual_incidence_conditions 4 (by decide : 2 < 6600) hG
    (by decide : 6600 = 3 * 2200) (by decide) hns P
  have ht11 : ∀ d ∈ socleFactoredDivisors 600, primeSylowIncidenceConditions 4 6600 11 d → d = 100 := by decide +kernel
  have ht3 : ∀ d ∈ socleFactoredDivisors 2200, primeSylowIncidenceConditions 4 6600 3 d →
      11 ∣ 6600 / d → ¬ 5 ∣ 6600 / d := by decide +kernel
  rw [socleFactoredDivisors_eq] at ht11 ht3
  have hN11 (P : Sylow 11 G) : Nat.card (normalizer (P : Set G)) = 66 := by
    rw [(h11 P).2.1, ht11 _ (h11 P).2.2.1 (h11 P).2.2.2]
  let P : Sylow 11 G := default
  obtain ⟨T, hT⟩ := exists_reciprocal_sylow_normalizer_for_line (q := 3) P.toSubgroup (h11 P).1
    (by decide) (fun Q => (h3 Q).1) (by change 3 ∣ Nat.card (normalizer (P : Set G)); rw [hN11]; decide)
  rw [(h3 T).2.1] at hT
  have hN3 (Q : Sylow 3 G) : ¬ 5 ∣ Nat.card (normalizer (Q : Set G)) := by
    rw [(h3 Q).2.1]
    exact ht3 _ (h3 Q).2.2.1 (h3 Q).2.2.2 hT
  obtain ⟨L, hL, hlarge⟩ := exists_five_line_of_large_normalizer (m := 264) hG (by decide) (by decide) (by decide +kernel)
  let N := normalizer (L : Set G)
  have hnot3 : ¬ 3 ∣ Nat.card N := by
    intro h
    obtain ⟨Q, hQ⟩ := exists_reciprocal_sylow_normalizer_for_line (q := 3) L hL (by decide) (fun Q => (h3 Q).1) h
    exact hN3 Q hQ
  have hnot11 : ¬ 11 ∣ Nat.card N := by
    intro h
    obtain ⟨Q, hQ⟩ := exists_reciprocal_sylow_normalizer_for_line (q := 11) L hL (by decide) (fun Q => (h11 Q).1) h
    rw [hN11 Q] at hQ
    exact (by decide : ¬ 5 ∣ 66) hQ
  have ht : ∀ d ∈ socleFactoredDivisors 6600, ¬ 3 ∣ d → ¬ 11 ∣ d → d ≤ 200 := by decide +kernel
  have hsmall := ht _ (socleFactoredDivisors_eq 6600 ▸ Nat.mem_divisors.mpr ⟨hG ▸ N.card_subgroup_dvd_card, by decide⟩) hnot3 hnot11
  exact (by decide : ¬ 275 ≤ 200) (hlarge.trans hsmall)

theorem gWith_order6600_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 6600 = 0 := by
  have he : {G : FiniteGrp.{0} | Nat.card G = 6600 ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG, hi⟩
    exact @false_of_simple_order6600 G hi hG
  simp [gWith, he]

end Erdos1160.SeedThirteen
