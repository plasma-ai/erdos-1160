module

public import Erdos1160.OddParts
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Sylow

import Erdos1160.SolvableChiefFactor
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# Odd Hall subgroups in finite solvable groups
-/

@[expose] public section

namespace Erdos1160

/-- Every finite solvable group has an odd Hall subgroup. -/
theorem exists_odd_hall_of_solvable {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] : ∃ H : Subgroup G, Nat.card H = oddPart (Nat.card G) := by
  classical
  induction hcard : Nat.card G using Nat.strong_induction_on generalizing G with
  | h n ih =>
    rcases subsingleton_or_nontrivial G with hG | hG
    · let : Subsingleton G := hG
      refine ⟨⊥, ?_⟩
      rw [Subgroup.card_bot, ← hcard, Nat.card_of_subsingleton (1 : G)]
      simpa using (oddPart_two_pow 0).symm
    · let : Nontrivial G := hG
      obtain ⟨N, p, r, hNnormal, _, hNne, _, hp, _, hN, _⟩ :=
        exists_minimal_normal_elementary_abelian (⊤ : Subgroup G) top_ne_bot
      let : N.Normal := hNnormal
      have hQlt : Nat.card (G ⧸ N) < n := by
        rw [← hcard, Subgroup.card_eq_card_quotient_mul_card_subgroup N]
        exact (lt_mul_iff_one_lt_right Nat.card_pos).mpr (N.one_lt_card_iff_ne_bot.mpr hNne)
      obtain ⟨T, hT⟩ := ih (Nat.card (G ⧸ N)) hQlt (G := G ⧸ N) rfl
      let K := T.comap (QuotientGroup.mk' N)
      have hKindex : K.index = T.index :=
        T.index_comap_of_surjective (QuotientGroup.mk'_surjective N)
      have hK : Nat.card K = Nat.card N * Nat.card T := by
        have hk := K.card_mul_index
        rw [hKindex] at hk
        have hn := N.card_mul_index
        rw [N.index_eq_card, ← T.card_mul_index, ← Nat.mul_assoc] at hn
        have htpos : 0 < T.index := by rw [T.index_eq_card]; exact Nat.card_pos
        exact Nat.eq_of_mul_eq_mul_right htpos (hk.trans hn.symm)
      have hodd : oddPart n = oddPart (Nat.card N) * Nat.card T := by
        rw [← hcard, ← N.card_mul_index, N.index_eq_card, hT]
        exact Nat.ordCompl_mul _ _ 2
      by_cases hp2 : p = 2
      · have hNtwo : Nat.card N = 2 ^ r := hp2 ▸ hN
        have hNK : N ≤ K := by
          rw [← QuotientGroup.ker_mk' N]
          exact T.ker_le_comap (QuotientGroup.mk' N)
        let A := N.subgroupOf K
        have hA : Nat.card A = 2 ^ r :=
          (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNK).toEquiv).trans hNtwo
        have hAindex : A.index = Nat.card T := by
          have ha := A.card_mul_index
          rw [hA, hK, hNtwo] at ha
          exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) ha
        have hcop : Nat.Coprime (Nat.card A) A.index := by
          rw [hA, hAindex, hT]
          exact (Nat.coprime_two_left.mpr (odd_oddPart (Nat.card_pos (α := G ⧸ N)).ne')).pow_left r
        obtain ⟨H, hH⟩ := Subgroup.exists_right_complement'_of_coprime hcop
        rw [hNtwo, oddPart_two_pow, one_mul] at hodd
        exact ⟨H.map K.subtype, (Subgroup.card_map_of_injective K.subtype_injective).trans
          (hH.symm.index_eq_card.symm.trans (hAindex.trans hodd.symm))⟩
      · have hNodd : ¬ 2 ∣ Nat.card N := by
          rw [hN]
          exact fun h => hp2 (Nat.prime_eq_prime_of_dvd_pow Nat.prime_two hp h).symm
        have hNpart : oddPart (Nat.card N) = Nat.card N :=
          (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr hNodd)
        rw [hNpart] at hodd
        exact ⟨K, hK.trans hodd.symm⟩

/-- Every specified Sylow two subgroup of a finite solvable group has an
odd Hall complement. -/
theorem exists_odd_hall_complement_sylow_two_of_solvable {G : Type*} [Group G]
    [Finite G] [Group.IsSolvable G] (P : Sylow 2 G) :
    ∃ H : Subgroup G, Nat.card H = oddPart (Nat.card G) ∧ H.IsComplement' (P : Subgroup G) := by
  obtain ⟨H, hH⟩ := exists_odd_hall_of_solvable (G := G)
  refine ⟨H, hH, Subgroup.isComplement'_of_coprime ?_ ?_⟩
  · rw [hH, P.card_eq_multiplicity, mul_comm]
    exact two_pow_mul_oddPart _
  · rw [hH, P.card_eq_multiplicity]
    exact ((Nat.coprime_two_left.mpr (odd_oddPart (Nat.card_pos (α := G)).ne')).pow_left _).symm

end Erdos1160

/-- info: 'Erdos1160.exists_odd_hall_of_solvable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_odd_hall_of_solvable

/-- info: 'Erdos1160.exists_odd_hall_complement_sylow_two_of_solvable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_odd_hall_complement_sylow_two_of_solvable
