module

public import Erdos1160.MarkedSylowSimpleCounts
public import Erdos1160.SingleSimpleSocleFullTerm
public import Erdos1160.SeedThirteenProperLiftRows3
public import Erdos1160.SeedThirteenProperLiftRows6
import all Erdos1160.SeedThirteenInverseFusionRows
import Erdos1160.Order2800Solvable
import Erdos1160.Order2400SimpleDivisors
import Erdos1160.Order2940SimpleDivisors
import Erdos1160.Order3528SimpleDivisors
import Erdos1160.SimplePrimeGenerationRank

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

private def markedAutCap (s : ℕ) : ℕ :=
  if s = 840 ∨ s = 1008 then s ^ 3 else simpleAutMultiple s

private def markedFactorOrders : Finset ℕ := [60, 168, 336, 504, 840, 1008].toFinset

private theorem markedAutCap_bound (H : FiniteGrp.{0}) (hi : IsSimpleGroup H) (hc : Nat.card H ∈ markedFactorOrders) :
    Nat.card (MulAut H) ≤ markedAutCap (Nat.card H) := by
  let : IsSimpleGroup H := hi
  by_cases he : Nat.card H = 840 ∨ Nat.card H = 1008
  · have hd : 7 ∣ Nat.card H := by rcases he with h | h <;> rw [h] <;> decide
    have hh := prime_pow_rank_le_card_of_simple (by decide : Nat.Prime 7) hd
    have hsmall : Group.rank H ≤ 3 := by
      by_contra! h
      have hpow := (Nat.pow_le_pow_right (by decide : 0 < 7) h).trans hh
      rcases he with he | he <;> rw [he] at hpow <;> omega
    simpa only [markedAutCap, ite_eq_left he] using
      (card_mulAut_le_card_pow_rank H).trans (Nat.pow_le_pow_right Nat.card_pos hsmall)
  · have ht : ∀ s ∈ markedFactorOrders, ¬ (s = 840 ∨ s = 1008) → s ∈ simpleSocleOrders ∧ 0 < simpleAutMultiple s := by decide
    obtain ⟨hs, hp⟩ := ht _ hc he
    simpa only [markedAutCap, ite_eq_right he] using Nat.le_of_dvd hp (simpleAutMultiple_dvd_bound H hs)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem radical_free_order5600_le : gWith (fun G => solvableRadical G = ⊥) 5600 ≤ 795745067024793600 := by
  let S : Finset ℕ := [].toFinset
  have hc : ∀ d ∈ socleFactoredDivisors 5600, d ≠ 5600 → d ∈ S ∨ d = 1400 ∨ d = 2800 ∨ impossibleProper d := by decide +kernel
  have hs (H : FiniteGrp.{0}) (hi : IsSimpleGroup H) (hns : ¬ Group.IsSolvable H)
      (hd : Nat.card H ∣ 5600) : Nat.card H = 5600 ∨ Nat.card H ∈ S := by
    let : IsSimpleGroup H := hi
    by_cases he : Nat.card H = 5600
    · exact Or.inl he
    apply Or.inr
    rcases hc _ (socleFactoredDivisors_eq 5600 ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩) he with hm | h | h | h
    · exact hm
    · exact (hns (isSolvable_of_card_dvd_2800 H (h ▸ (by decide : 1400 ∣ 2800)))).elim
    · exact (hns (isSolvable_of_card_dvd_2800 H (h ▸ (by decide : 2800 ∣ 2800)))).elim
    · exact (impossibleProper_sound h (sylowNecessary_of_simple H hns)).elim
  have hsub : S ⊆ markedFactorOrders := by decide
  have hterm : S ⊆ properTerminalOrders := by decide +kernel
  have h := radical_free_le_simple_add_proper_socle_cost (by decide : 1 < 5600) S markedAutCap properTerminalCap
    (by decide) hs (by decide +kernel) (fun H hi _ hm => markedAutCap_bound H hi (hsub hm))
    (fun a ha => (simple_nonabelian_le_radical_free a).trans (properTerminalCap_sound (hterm ha)))
    gWith_order5600_simple_le
  exact h.trans_eq (by decide +kernel)

theorem gWith_order5600_nonsolvable_le : gWith (fun G => ¬ Group.IsSolvable G) 5600 ≤ 798393465771256832 :=
  proper_lifts_5600.trans ((Nat.add_le_add_right radical_free_order5600_le _).trans_eq (by decide))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem radical_free_order5880_le : gWith (fun G => solvableRadical G = ⊥) 5880 ≤ 178175756714016216808 := by
  let S : Finset ℕ := [60, 168, 840].toFinset
  have hc : ∀ d ∈ socleFactoredDivisors 5880, d ≠ 5880 → d ∈ S ∨ d = 120 ∨ d = 420 ∨ d = 2940 ∨ impossibleProper d := by decide +kernel
  have hs (H : FiniteGrp.{0}) (hi : IsSimpleGroup H) (hns : ¬ Group.IsSolvable H)
      (hd : Nat.card H ∣ 5880) : Nat.card H = 5880 ∨ Nat.card H ∈ S := by
    let : IsSimpleGroup H := hi
    by_cases he : Nat.card H = 5880
    · exact Or.inl he
    apply Or.inr
    rcases hc _ (socleFactoredDivisors_eq 5880 ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩) he with hm | h | h | h | h
    · exact hm
    · have h60 := card_eq_sixty_of_simple_dvd_2400 H hns (h ▸ (by decide : 120 ∣ 2400))
      rw [h60]
      decide
    · have h60 := card_eq_sixty_of_simple_dvd_2940 (G := H) hns (h ▸ (by decide : 420 ∣ 2940))
      rw [h60]
      decide
    · have h60 := card_eq_sixty_of_simple_dvd_2940 (G := H) hns (h ▸ (by decide : 2940 ∣ 2940))
      rw [h60]
      decide
    · exact (impossibleProper_sound h (sylowNecessary_of_simple H hns)).elim
  have hsub : S ⊆ markedFactorOrders := by decide
  have hterm : S ⊆ properTerminalOrders := by decide +kernel
  have h := radical_free_le_simple_add_proper_socle_cost (by decide : 1 < 5880) S markedAutCap properTerminalCap
    (by decide) hs (by decide +kernel) (fun H hi _ hm => markedAutCap_bound H hi (hsub hm))
    (fun a ha => (simple_nonabelian_le_radical_free a).trans (properTerminalCap_sound (hterm ha)))
    gWith_order5880_simple_le
  exact h.trans_eq (by decide +kernel)

theorem gWith_order5880_nonsolvable_le : gWith (fun G => ¬ Group.IsSolvable G) 5880 ≤ 178175759514547708576 :=
  proper_lifts_5880.trans ((Nat.add_le_add_right radical_free_order5880_le _).trans_eq (by decide))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem radical_free_order7056_le : gWith (fun G => solvableRadical G = ⊥) 7056 ≤ 7409940437710431305970280 := by
  let S : Finset ℕ := [168, 336, 504, 1008].toFinset
  have hc : ∀ d ∈ socleFactoredDivisors 7056, d ≠ 7056 → d ∈ S ∨ d = 1764 ∨ d = 3528 ∨ impossibleProper d := by decide +kernel
  have hs (H : FiniteGrp.{0}) (hi : IsSimpleGroup H) (hns : ¬ Group.IsSolvable H)
      (hd : Nat.card H ∣ 7056) : Nat.card H = 7056 ∨ Nat.card H ∈ S := by
    let : IsSimpleGroup H := hi
    by_cases he : Nat.card H = 7056
    · exact Or.inl he
    apply Or.inr
    rcases hc _ (socleFactoredDivisors_eq 7056 ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩) he with hm | h | h | h
    · exact hm
    · rcases card_cases_of_simple_dvd_3528 H hns (h ▸ (by decide : 1764 ∣ 3528)) with h | h <;> rw [h] <;> decide
    · rcases card_cases_of_simple_dvd_3528 H hns (h ▸ (by decide : 3528 ∣ 3528)) with h | h <;> rw [h] <;> decide
    · exact (impossibleProper_sound h (sylowNecessary_of_simple H hns)).elim
  have hsub : S ⊆ markedFactorOrders := by decide
  have hterm : S ⊆ properTerminalOrders := by decide +kernel
  have h := radical_free_le_simple_add_proper_socle_cost (by decide : 1 < 7056) S markedAutCap properTerminalCap
    (by decide) hs (by decide +kernel) (fun H hi _ hm => markedAutCap_bound H hi (hsub hm))
    (fun a ha => (simple_nonabelian_le_radical_free a).trans (properTerminalCap_sound (hterm ha)))
    gWith_order7056_simple_le
  exact h.trans_eq (by decide +kernel)

theorem gWith_order7056_nonsolvable_le : gWith (fun G => ¬ Group.IsSolvable G) 7056 ≤ 7409940441458960379257448 :=
  proper_lifts_7056.trans ((Nat.add_le_add_right radical_free_order7056_le _).trans_eq (by decide))

end Erdos1160.SeedThirteen
