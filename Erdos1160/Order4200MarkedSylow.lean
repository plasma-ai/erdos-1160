module

public import Erdos1160.SeedThirteenMarkedSylowRows
public import Erdos1160.FiveSquareSharedIndex
public import Erdos1160.SeedThirteenProperLiftRows0
import all Erdos1160.SeedThirteenMarkedSylowRows
import all Erdos1160.SeedThirteenInverseFusionRows
import Mathlib.GroupTheory.Perm.Centralizer
import Erdos1160.Order2100SimpleDivisors
import Erdos1160.Order2940SimpleDivisors
import Erdos1160.Order2400SimpleDivisors
import Erdos1160.Order2800Solvable

@[expose] public section

open Finset Equiv Subgroup

namespace Erdos1160.SeedThirteen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem gWith_order4200_simple_le : gWith (fun G => IsSimpleGroup G) 4200 ≤ 795745067024793600 := by
  have hperm : Nat.card {z : Perm (Fin 14) // orderOf z = 7} ≤ 892045440 := by
    have h := card_prime_order_permutations_le_two_types (by decide : Nat.Prime 7) (by decide : 14 < 3 * 7)
    rw [Perm.card_of_cycleType, Perm.card_of_cycleType, Fintype.card_fin] at h
    exact h.trans (by decide +kernel)
  apply (gWith_simple_le_marked_sylow_two_generators (A := Perm (Fin 14)) (p := 5) (q := 7) (u := 25)
    (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_).trans
  · exact (Nat.pow_le_pow_left hperm 2).trans_eq (by decide)
  · intro G hG P
    let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    exact (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 168) hG (by decide)).1
  · rw [Nat.card_perm, Nat.card_fin]
    decide +kernel
  · rw [← socleFactoredDivisors_eq]
    decide +kernel
  · intro G hi hG
    obtain ⟨d, hd, hh⟩ := @action_degrees_of_simple_order4200 G hi hG
    have he : d = 14 := by simpa only [List.mem_toFinset, List.mem_singleton] using hd
    exact he ▸ hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem radical_free_order4200_le : gWith (fun G => solvableRadical G = ⊥) 4200 ≤ 795745075740370408 := by
  let S : Finset ℕ := [60, 168, 840].toFinset
  have hc : ∀ d ∈ socleFactoredDivisors 4200, d ≠ 4200 → d ∈ S ∨ d = 120 ∨ d = 420 ∨ d = 1400 ∨ d = 2100 ∨ impossibleProper d := by decide +kernel
  have hs (H : FiniteGrp.{0}) (hi : IsSimpleGroup H) (hns : ¬ Group.IsSolvable H)
      (hd : Nat.card H ∣ 4200) : Nat.card H = 4200 ∨ Nat.card H ∈ S := by
    let : IsSimpleGroup H := hi
    by_cases he : Nat.card H = 4200
    · exact Or.inl he
    apply Or.inr
    rcases hc _ (socleFactoredDivisors_eq 4200 ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩) he with hm | h | h | h | h | h
    · exact hm
    · have h60 := card_eq_sixty_of_simple_dvd_2400 H hns (h ▸ (by decide : 120 ∣ 2400))
      rw [h60]
      decide
    · have h60 := card_eq_sixty_of_simple_dvd_2940 (G := H) hns (h ▸ (by decide : 420 ∣ 2940))
      rw [h60]
      decide
    · exact (hns (isSolvable_of_card_dvd_2800 H (h ▸ (by decide : 1400 ∣ 2800)))).elim
    · have h60 := order2100_simple_divisor_eq_sixty H (h ▸ (by decide : 2100 ∣ 2100)) hns
      rw [h60]
      decide
    · exact (impossibleProper_sound h (sylowNecessary_of_simple H hns)).elim
  have hsub : S ⊆ markedFactorOrders := by decide
  have hterm : S ⊆ properTerminalOrders := by decide +kernel
  have h := radical_free_le_simple_add_proper_socle_cost (by decide : 1 < 4200) S markedAutCap properTerminalCap
    (by decide) hs (by decide +kernel) (fun H hi _ hm => markedAutCap_bound H hi (hsub hm))
    (fun a ha => (simple_nonabelian_le_radical_free a).trans (properTerminalCap_sound (hterm ha)))
    gWith_order4200_simple_le
  exact h.trans_eq (by decide +kernel)

theorem gWith_order4200_nonsolvable_le : gWith (fun G => ¬ Group.IsSolvable G) 4200 ≤ 795745081735435744 :=
  proper_lifts_4200.trans ((Nat.add_le_add_right radical_free_order4200_le _).trans_eq (by decide))

end Erdos1160.SeedThirteen
