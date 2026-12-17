module

public import Erdos1160.FreeCosetPrimeNormalizer
import Erdos1160.SharedSylowDegreeBound
import Erdos1160.Order6336SimpleObstruction
import Erdos1160.Order3168Solvable
import all Erdos1160.PrimeSylowNormalizerIncidence
import all Erdos1160.SeedThirteenPrimeDegreeRows
import all Erdos1160.SeedFourteenAdditionalIncidenceRows

public section

open Equiv Finset Subgroup
open Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem false_of_order12672_simple (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 12672) (hns : ¬ Group.IsSolvable G) : False := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let P : Sylow 11 G := default
  have h11 := actual_incidence_conditions 4 (by decide : 2 < 12672) hG
    (by decide : 12672 = 11 * 1152) (by decide) hns P
  have ht : ∀ d ∈ socleFactoredDivisors 1152, primeSylowIncidenceConditions 4 12672 11 d →
      d = 144 := by decide +kernel
  rw [socleFactoredDivisors_eq] at ht
  have hN : Nat.card (normalizer (P : Set G)) = 88 := by
    rw [h11.2.1, ht _ h11.2.2.1 h11.2.2.2]
  obtain ⟨K, hK, hK128, hK33⟩ := exists_subgroup_of_shared_sylow_bound
    (p := 2) (a := 7) (m := 99) (u := 128) (v := 64) (D := 33)
    Nat.prime_two hG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  let X := G ⧸ K
  let : Fintype X := Fintype.ofFinite X
  let f := MulAction.toPermHom G X
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal K.normalCore).resolve_right
    (fun he => hK (top_le_iff.mp (he ▸ K.normalCore_le)))
  have hf : Function.Injective f := (MonoidHom.ker_eq_bot_iff f).mp (K.normalCore_eq_ker.symm.trans hcore)
  have hd := card_dvd_of_injective f hf
  rw [Nat.card_perm, hG, ← K.index_eq_card] at hd
  have hind := K.card_mul_index
  rw [hG] at hind
  have h99 : K.index ∣ 99 := by
    obtain ⟨u, hu⟩ := hK128
    rw [hu, Nat.mul_assoc] at hind
    exact ⟨u, (show u * K.index = 99 by omega).symm.trans (Nat.mul_comm _ _)⟩
  have htest : ∀ d ∈ (99 : ℕ).divisors, d ≤ 33 → 12672 ∣ d.factorial → d = 11 ∨ d = 33 := by
    decide +kernel
  rcases htest _ (Nat.mem_divisors.mpr ⟨h99, by decide⟩) hK33 hd with h | h
  · have hx := card_normalizer_dvd_of_prime_degree (by decide : Nat.Prime 11)
      (Nat.card_eq_fintype_card.symm.trans (K.index_eq_card.symm.trans h)) f hf P.toSubgroup h11.1
    exact (by decide : ¬ 88 ∣ 11 * (11 - 1)) (hN ▸ hx)
  · rw [h] at hind
    have hc : Nat.card K = 384 := by omega
    have hx := two_mul_normalizer_dvd_of_free_cosets P h11.1 (k := 3) (by decide)
      (by rw [hG]; decide) K hK h (by rw [hc]; decide)
    exact (by decide : ¬ 88 * 2 ∣ 11 ^ 3 * Nat.factorial 3 * (11 - 1)) (hN ▸ hx)

/-- Every group of order 12672 is solvable. -/
theorem nonsolvable_zero_12672 : gWith (fun G => ¬ Group.IsSolvable G) 12672 = 0 := by
  apply zero_of_additional_exclusions (by decide) {3168, 6336, 12672} (by decide +kernel)
  intro G _ hns hg
  simp only [mem_insert, mem_singleton] at hg
  rcases hg with h | h | h
  · exact hns (isSolvable_of_order3168 G h)
  · exact false_of_simple_order6336 G h
  · exact false_of_order12672_simple G h hns

end Erdos1160.SeedFourteen
