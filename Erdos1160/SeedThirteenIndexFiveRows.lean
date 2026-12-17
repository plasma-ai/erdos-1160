module

public import Erdos1160.IndexFiveMarkedSimpleCounts
public import Erdos1160.SingleSimpleSocleFullTerm
public import Erdos1160.ProperSimplePrimeGeneratorCaps
public import Erdos1160.SeedThirteenProperLiftRows1
public import Erdos1160.SeedThirteenProperLiftRows2
import all Erdos1160.SeedThirteenInverseFusionRows
import Erdos1160.Order2400SimpleDivisors
import Erdos1160.Order2700SimpleDivisors
import Erdos1160.Order2880RadicalQuotients
import Erdos1160.Order3600Simple

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

private def indexFiveAutCap (s : ℕ) : ℕ := if s = 1080 then 429981696 else simpleAutMultiple s

private theorem indexFiveAutCap_bound (H : FiniteGrp.{0}) (hi : IsSimpleGroup H)
    (ha : ¬ IsMulCommutative H) (hc : Nat.card H ∈ [60, 360, 1080].toFinset) :
    Nat.card (MulAut H) ≤ indexFiveAutCap (Nat.card H) := by
  let : IsSimpleGroup H := hi
  by_cases he : Nat.card H = 1080
  · have hns : ¬ Group.IsSolvable H := fun h => ha ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr h⟩⟩
    simpa only [indexFiveAutCap, ite_eq_left he] using card_mulAut_simple_1080_le H he hns
  · have ht : ∀ s ∈ [60, 360, 1080].toFinset, s ≠ 1080 → s ∈ simpleSocleOrders ∧ 0 < simpleAutMultiple s := by decide
    obtain ⟨hs, hp⟩ := ht _ hc he
    simpa only [indexFiveAutCap, ite_eq_right he] using Nat.le_of_dvd hp (simpleAutMultiple_dvd_bound H hs)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem radical_free_order4800_le : gWith (fun G => solvableRadical G = ⊥) 4800 ≤ 25141503019537458118688 := by
  let S : Finset ℕ := [60].toFinset
  have hc : ∀ d ∈ socleFactoredDivisors 4800, d ≠ 4800 → d ∈ S ∨ d ∣ 2400 ∨ d ∣ 2700 ∨ d = 960 ∨ impossibleProper d := by decide +kernel
  have hs (H : FiniteGrp.{0}) (hi : IsSimpleGroup H) (hns : ¬ Group.IsSolvable H)
      (hd : Nat.card H ∣ 4800) : Nat.card H = 4800 ∨ Nat.card H ∈ S := by
    let : IsSimpleGroup H := hi
    by_cases he : Nat.card H = 4800
    · exact Or.inl he
    apply Or.inr
    rcases hc _ (socleFactoredDivisors_eq 4800 ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩) he with hm | h | h | h | h
    · exact hm
    · rw [card_eq_sixty_of_simple_dvd_2400 H hns h]
      decide
    · rw [card_eq_sixty_of_simple_dvd_2700 H hns h]
      decide
    · have hh := card_cases_of_simple_dvd_2880 H hns (h ▸ (by decide : 960 ∣ 2880))
      rw [h] at hh
      exact (by decide : _ → False) hh |>.elim
    · exact (impossibleProper_sound h (sylowNecessary_of_simple H hns)).elim
  have hsub : S ⊆ [60, 360, 1080].toFinset := by decide
  have hterm : S ⊆ properTerminalOrders := by decide +kernel
  have h := radical_free_le_simple_add_proper_socle_cost (by decide : 1 < 4800) S indexFiveAutCap properTerminalCap
    (by decide) hs (by decide +kernel) (fun H hi ha hm => indexFiveAutCap_bound H hi ha (hsub hm))
    (fun a ha => (simple_nonabelian_le_radical_free a).trans (properTerminalCap_sound (hterm ha)))
    gWith_order4800_simple_le
  exact h.trans_eq (by decide +kernel)

theorem gWith_order4800_nonsolvable_le : gWith (fun G => ¬ Group.IsSolvable G) 4800 ≤ 25227697326076233089056 :=
  proper_lifts_4800.trans ((Nat.add_le_add_right radical_free_order4800_le _).trans_eq (by decide))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem radical_free_order5400_le : gWith (fun G => solvableRadical G = ⊥) 5400 ≤ 63031189043861080512127048 := by
  let S : Finset ℕ := [60, 360, 1080].toFinset
  have hc : ∀ d ∈ socleFactoredDivisors 5400, d ≠ 5400 → d ∈ S ∨ d ∣ 2400 ∨ d ∣ 2700 ∨ d = 1800 ∨ impossibleProper d := by decide +kernel
  have hs (H : FiniteGrp.{0}) (hi : IsSimpleGroup H) (hns : ¬ Group.IsSolvable H)
      (hd : Nat.card H ∣ 5400) : Nat.card H = 5400 ∨ Nat.card H ∈ S := by
    let : IsSimpleGroup H := hi
    by_cases he : Nat.card H = 5400
    · exact Or.inl he
    apply Or.inr
    rcases hc _ (socleFactoredDivisors_eq 5400 ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩) he with hm | h | h | h | h
    · exact hm
    · rw [card_eq_sixty_of_simple_dvd_2400 H hns h]
      decide
    · rw [card_eq_sixty_of_simple_dvd_2700 H hns h]
      decide
    · have hh := card_cases_of_simple_dvd_3600 H hns (h ▸ (by decide : 1800 ∣ 3600))
      rw [h] at hh
      exact (by decide : _ → False) hh |>.elim
    · exact (impossibleProper_sound h (sylowNecessary_of_simple H hns)).elim
  have hsub : S ⊆ [60, 360, 1080].toFinset := by decide
  have hterm : S ⊆ properTerminalOrders := by decide +kernel
  have h := radical_free_le_simple_add_proper_socle_cost (by decide : 1 < 5400) S indexFiveAutCap properTerminalCap
    (by decide) hs (by decide +kernel) (fun H hi ha hm => indexFiveAutCap_bound H hi ha (hsub hm))
    (fun a ha => (simple_nonabelian_le_radical_free a).trans (properTerminalCap_sound (hterm ha)))
    gWith_order5400_simple_le
  exact h.trans_eq (by decide +kernel)

theorem gWith_order5400_nonsolvable_le : gWith (fun G => ¬ Group.IsSolvable G) 5400 ≤ 63031189071073150054495720 :=
  proper_lifts_5400.trans ((Nat.add_le_add_right radical_free_order5400_le _).trans_eq (by decide))

end Erdos1160.SeedThirteen
