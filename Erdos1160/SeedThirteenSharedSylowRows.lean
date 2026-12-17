module

public import Erdos1160.SharedSylowPrimeIndexRows
public import Erdos1160.SeedThirteenProperLiftRows0
public import Erdos1160.SeedThirteenProperLiftRows4
public import Erdos1160.SeedThirteenProperLiftRows7
import all Erdos1160.SeedThirteenPrimeSocleCost
import all Erdos1160.SeedThirteenInverseFusionRows
import Erdos1160.Order2400SimpleDivisors
import Erdos1160.Order2700SimpleDivisors
import Erdos1160.Order2800Solvable
import Erdos1160.Order2808Solvable
import Erdos1160.Order3528SimpleDivisors
import Erdos1160.OrderSevenHundredFiftySix

@[expose] public section

open Finset Subgroup

namespace Erdos1160.SeedThirteen

private theorem radical_free_zero_of_unique_simple_order {n s : ℕ} (hn : 1 < n)
    (hs : ∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ Group.IsSolvable H → Nat.card H ∣ n → Nat.card H = s)
    (hsA : s ∈ simpleSocleOrders) (hprod : ¬ s * s ∣ n) (haut : ¬ n ∣ simpleAutMultiple s) :
    gWith (fun G => solvableRadical G = ⊥) n = 0 := by
  have he : {G : FiniteGrp.{0} | Nat.card G = n ∧ solvableRadical G = ⊥} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG, hR⟩
    obtain ⟨t, ht, _, hd⟩ := exists_single_simple_radical_quotient_bounds (S := {s})
      (fun H hi hns hd => mem_singleton.mpr (hs H hi hns hd))
      (fun H hi h => @simpleAutMultiple_dvd_bound H hi (mem_singleton.mp h ▸ hsA))
      (fun a ha b hb => by simpa only [mem_singleton.mp ha, mem_singleton.mp hb] using hprod)
      G hG (nonsolvable_of_radical_free (hG ▸ hn) hR)
    rw [hR, ← Subgroup.index_eq_card, Subgroup.index_bot, hG, mem_singleton.mp ht] at hd
    exact haut hd
  simp [gWith, he]

private theorem nonsolvable_zero_of_all_simple_solvable {n : ℕ}
    (hs : ∀ H : FiniteGrp.{0}, Nat.card H ∣ n → IsSimpleGroup H → Group.IsSolvable H) :
    gWith (fun G => ¬ Group.IsSolvable G) n = 0 := by
  have he : {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ Group.IsSolvable G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG, hns⟩
    exact hns (isSolvable_of_simple_divisor_orders hs G hG)
  simp [gWith, he]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem simple_order_4212 (H : FiniteGrp.{0}) (hi : IsSimpleGroup H)
    (hns : ¬ Group.IsSolvable H) (hd : Nat.card H ∣ 4212) : False := by
  let : IsSimpleGroup H := hi
  by_cases he : Nat.card H = 4212
  · exact (false_of_simple_order4212 H he hns).elim
  have hc : ∀ d ∈ socleFactoredDivisors 4212, d ≠ 4212 → d = 1404 ∨ impossibleProper d := by
    decide +kernel
  rcases hc _ (socleFactoredDivisors_eq 4212 ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩) he with h | h
  · exact hns (isSolvable_of_card_dvd_order2808 H (h ▸ (by decide : 1404 ∣ 2808)))
  · exact (impossibleProper_sound h (sylowNecessary_of_simple H hns)).elim

theorem radical_free_order4212_eq_zero : gWith (fun G => solvableRadical G = ⊥) 4212 = 0 :=
  radical_free_zero_of_unique_simple_order (s := 60) (by decide)
    (fun H hi hns hd => (simple_order_4212 H hi hns hd).elim) (by decide) (by decide) (by decide)

theorem gWith_order4212_nonsolvable_eq_zero : gWith (fun G => ¬ Group.IsSolvable G) 4212 = 0 := by
  apply nonsolvable_zero_of_all_simple_solvable
  intro H hd hi
  by_contra hn
  exact simple_order_4212 H hi hn hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem simple_order_4500 (H : FiniteGrp.{0}) (hi : IsSimpleGroup H)
    (hns : ¬ Group.IsSolvable H) (hd : Nat.card H ∣ 4500) : Nat.card H = 60 := by
  let : IsSimpleGroup H := hi
  by_cases he : Nat.card H = 4500
  · exact (false_of_simple_order4500 H he).elim
  have hc : ∀ d ∈ socleFactoredDivisors 4500, d ≠ 4500 → d = 60 ∨ d = 900 ∨ impossibleProper d := by
    decide +kernel
  rcases hc _ (socleFactoredDivisors_eq 4500 ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩) he with h | h | h
  · exact h
  · exact card_eq_sixty_of_simple_dvd_2700 H hns (h ▸ (by decide : 900 ∣ 2700))
  · exact (impossibleProper_sound h (sylowNecessary_of_simple H hns)).elim

theorem radical_free_order4500_eq_zero : gWith (fun G => solvableRadical G = ⊥) 4500 = 0 :=
  radical_free_zero_of_unique_simple_order (s := 60) (by decide)
    simple_order_4500 (by decide) (by decide) (by decide)

theorem gWith_order4500_nonsolvable_le : gWith (fun G => ¬ Group.IsSolvable G) 4500 ≤ 18170918116500 := by
  simpa only [radical_free_order4500_eq_zero, Nat.zero_add] using proper_lifts_4500

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem simple_order_5292 (H : FiniteGrp.{0}) (hi : IsSimpleGroup H)
    (hns : ¬ Group.IsSolvable H) (hd : Nat.card H ∣ 5292) : False := by
  let : IsSimpleGroup H := hi
  by_cases he : Nat.card H = 5292
  · exact (false_of_simple_order5292 H he).elim
  have hc : ∀ d ∈ socleFactoredDivisors 5292, d ≠ 5292 → d = 756 ∨ d = 1764 ∨ impossibleProper d := by
    decide +kernel
  rcases hc _ (socleFactoredDivisors_eq 5292 ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩) he with h | h | h
  · exact order756_not_simple h hi
  · rcases card_cases_of_simple_dvd_3528 H hns (h ▸ (by decide : 1764 ∣ 3528)) with h' | h' <;> omega
  · exact (impossibleProper_sound h (sylowNecessary_of_simple H hns)).elim

theorem radical_free_order5292_eq_zero : gWith (fun G => solvableRadical G = ⊥) 5292 = 0 :=
  radical_free_zero_of_unique_simple_order (s := 60) (by decide)
    (fun H hi hns hd => (simple_order_5292 H hi hns hd).elim) (by decide) (by decide) (by decide)

theorem gWith_order5292_nonsolvable_eq_zero : gWith (fun G => ¬ Group.IsSolvable G) 5292 = 0 := by
  apply nonsolvable_zero_of_all_simple_solvable
  intro H hd hi
  by_contra hn
  exact simple_order_5292 H hi hn hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem simple_order_6000 (H : FiniteGrp.{0}) (hi : IsSimpleGroup H)
    (hns : ¬ Group.IsSolvable H) (hd : Nat.card H ∣ 6000) : Nat.card H = 60 := by
  let : IsSimpleGroup H := hi
  by_cases he : Nat.card H = 6000
  · exact (false_of_simple_order6000 H he).elim
  have hc : ∀ d ∈ socleFactoredDivisors 6000, d ≠ 6000 → d = 60 ∨ d = 120 ∨ d = 1200 ∨ impossibleProper d := by
    decide +kernel
  rcases hc _ (socleFactoredDivisors_eq 6000 ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩) he with h | h | h | h
  · exact h
  · exact card_eq_sixty_of_simple_dvd_2400 H hns (h ▸ (by decide : 120 ∣ 2400))
  · exact card_eq_sixty_of_simple_dvd_2400 H hns (h ▸ (by decide : 1200 ∣ 2400))
  · exact (impossibleProper_sound h (sylowNecessary_of_simple H hns)).elim

theorem radical_free_order6000_eq_zero : gWith (fun G => solvableRadical G = ⊥) 6000 = 0 :=
  radical_free_zero_of_unique_simple_order (s := 60) (by decide)
    simple_order_6000 (by decide) (by decide) (by decide)

theorem gWith_order6000_nonsolvable_le : gWith (fun G => ¬ Group.IsSolvable G) 6000 ≤ 151679740952144000 := by
  simpa only [radical_free_order6000_eq_zero, Nat.zero_add] using proper_lifts_6000

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem simple_order_7000 (H : FiniteGrp.{0}) (hi : IsSimpleGroup H)
    (hns : ¬ Group.IsSolvable H) (hd : Nat.card H ∣ 7000) : False := by
  let : IsSimpleGroup H := hi
  by_cases he : Nat.card H = 7000
  · exact (false_of_simple_order7000 H he).elim
  have hc : ∀ d ∈ socleFactoredDivisors 7000, d ≠ 7000 → d = 1400 ∨ impossibleProper d := by
    decide +kernel
  rcases hc _ (socleFactoredDivisors_eq 7000 ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩) he with h | h
  · exact hns (isSolvable_of_card_dvd_2800 H (h ▸ (by decide : 1400 ∣ 2800)))
  · exact (impossibleProper_sound h (sylowNecessary_of_simple H hns)).elim

theorem radical_free_order7000_eq_zero : gWith (fun G => solvableRadical G = ⊥) 7000 = 0 :=
  radical_free_zero_of_unique_simple_order (s := 60) (by decide)
    (fun H hi hns hd => (simple_order_7000 H hi hns hd).elim) (by decide) (by decide) (by decide)

theorem gWith_order7000_nonsolvable_eq_zero : gWith (fun G => ¬ Group.IsSolvable G) 7000 = 0 := by
  apply nonsolvable_zero_of_all_simple_solvable
  intro H hd hi
  by_contra hn
  exact simple_order_7000 H hi hn hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem simple_order_7644 (H : FiniteGrp.{0}) (hi : IsSimpleGroup H)
    (hns : ¬ Group.IsSolvable H) (hd : Nat.card H ∣ 7644) : Nat.card H = 1092 := by
  let : IsSimpleGroup H := hi
  by_cases he : Nat.card H = 7644
  · exact (false_of_simple_order7644 H he).elim
  have hc : ∀ d ∈ socleFactoredDivisors 7644, d ≠ 7644 → d = 1092 ∨ impossibleProper d := by
    decide +kernel
  rcases hc _ (socleFactoredDivisors_eq 7644 ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩) he with h | h
  · exact h
  · exact (impossibleProper_sound h (sylowNecessary_of_simple H hns)).elim

theorem radical_free_order7644_eq_zero : gWith (fun G => solvableRadical G = ⊥) 7644 = 0 :=
  radical_free_zero_of_unique_simple_order (s := 1092) (by decide)
    simple_order_7644 (by decide) (by decide) (by decide)

theorem gWith_order7644_nonsolvable_le : gWith (fun G => ¬ Group.IsSolvable G) 7644 ≤ 2843568 := by
  simpa only [radical_free_order7644_eq_zero, Nat.zero_add] using proper_lifts_7644

end Erdos1160.SeedThirteen
