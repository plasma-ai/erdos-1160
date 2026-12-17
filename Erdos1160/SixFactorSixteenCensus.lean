module

public import Erdos1160.SixFactorSixteenSimpleOrders
public import Erdos1160.StrictHighSixFactorRemainder
import Erdos1160.OrderThreeHundredThirtySix
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # The six-factor simple census when sixteen divides the order -/

@[expose] public section

open Finset

namespace Erdos1160

/-- A uniform order-independent bound for the first binary-heavy six-factor branch. -/
theorem gWith_six_factor_simple_le_of_sixteen_dvd {d : ℕ} (h6 : d.primeFactorsList.length = 6) (h16 : 16 ∣ d) :
    gWith (fun S => IsSimpleGroup S ∧ ¬ IsMulCommutative S) d ≤ 93864 := by
  classical
  by_cases h : (classesWith (fun S => IsSimpleGroup S ∧ ¬ IsMulCommutative S) d).Nonempty
  · obtain ⟨_, S, ⟨hs, hsimple, hnc⟩, rfl⟩ := h
    let : IsSimpleGroup S := hsimple
    have hn : ¬ Group.IsSolvable S := fun hh => hnc ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hh⟩⟩
    have hd := card_eq_336_of_simple_length_six_of_sixteen_dvd S hn (hs.symm ▸ h6) (hs.symm ▸ h16)
    have he := hs.symm.trans hd
    rw [he]
    exact (Set.ncard_le_ncard (Set.image_mono (fun _ h => h.1)) (classes_finite _)).trans g_three_hundred_thirty_six_le_93864
  · change (classesWith _ d).ncard ≤ _
    rw [Set.not_nonempty_iff_eq_empty.mp h, Set.ncard_empty]
    decide

/-- Only the two smaller binary valuations can require an external six-factor simple census.
Starting at seven prime factors the remaining allowance increases to the tenth power. -/
theorem simple_type_census_of_six_and_ten_bound
    (h6 : ∀ d, d.primeFactorsList.length = 6 → 3 ≤ d.primeFactors.card → (8 ∣ d ∨ 12 ∣ d) → ¬ 16 ∣ d →
      gWith (fun S => IsSimpleGroup S ∧ ¬ IsMulCommutative S) d ≤ d ^ 8)
    (h7 : ∀ d, 7 ≤ d.primeFactorsList.length → 3 ≤ d.primeFactors.card → (8 ∣ d ∨ 12 ∣ d) →
      gWith (fun S => IsSimpleGroup S ∧ ¬ IsMulCommutative S) d ≤ d ^ 10) (d : ℕ) :
    gWith (fun S => IsSimpleGroup S ∧ ¬ IsMulCommutative S) d ≤ d ^ (2 * d.primeFactorsList.length - 4) := by
  classical
  by_cases hpos : d = 0
  · subst d
    simpa using simple_type_census_of_factor_length_le_four (d := 0) (by simp)
  by_cases h : (classesWith (fun S => IsSimpleGroup S ∧ ¬ IsMulCommutative S) d).Nonempty
  · obtain ⟨_, S, ⟨hs, hsimple, hnc⟩, rfl⟩ := h
    let : IsSimpleGroup S := hsimple
    have hn : ¬ Group.IsSolvable S := fun hh => hnc ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hh⟩⟩
    have hpr : 3 ≤ d.primeFactors.card := by
      have hx := mt (isSolvable_of_primeFactors_card_le_two S) hn
      rw [hs] at hx
      omega
    have hd := hs ▸ eight_or_twelve_dvd_card_of_nonsolvable S hn
    by_cases h4 : d.primeFactorsList.length ≤ 4
    · exact (simple_type_census_of_factor_length_le_four h4).trans (Nat.one_le_pow _ _ (by omega))
    by_cases h5 : d.primeFactorsList.length = 5
    · exact (simple_type_census_of_factor_length_five h5).trans (Nat.pow_le_pow_right (by omega) (by omega))
    by_cases hlen : d.primeFactorsList.length = 6
    · by_cases h16 : 16 ∣ d
      · have he := hs.symm.trans (card_eq_336_of_simple_length_six_of_sixteen_dvd S hn (hs.symm ▸ hlen) (hs.symm ▸ h16))
        exact (gWith_six_factor_simple_le_of_sixteen_dvd hlen h16).trans (by rw [hlen, he]; decide)
      exact (h6 d hlen hpr hd h16).trans (Nat.pow_le_pow_right (by omega) (by omega))
    exact (h7 d (by omega) hpr hd).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · change (classesWith _ d).ncard ≤ _
    rw [Set.not_nonempty_iff_eq_empty.mp h, Set.ncard_empty]
    exact Nat.zero_le _

/-- This disjunction holds for the actual noncatalogue direct factor of each strict high terminal. -/
theorem six_factor_terminal_divisor_cases {D : FiniteGrp.{0}} (h : HasNoncatalogueSixFactor D) :
    ∃ (k : ℕ) (F : Fin (k + 1) → FiniteGrp.{0}), Nonempty (socle D ≃* (∀ i, F i)) ∧
      (∀ i, IsSimpleGroup (F i) ∧ ¬ IsMulCommutative (F i)) ∧
      ∃ i, ¬ IsAlternatingOrProjectiveTwoFactor (F i) ∧
        let d := Nat.card (F i)
        d ∣ Nat.card D ∧ 336 ≤ d ∧
          (7 ≤ d.primeFactorsList.length ∨ (d.primeFactorsList.length = 6 ∧ ¬ 16 ∣ d) ∨ d = 336) ∧
          3 ≤ d.primeFactors.card ∧ (8 ∣ d ∨ 12 ∣ d) ∧ FrobeniusSimpleOrderCondition d := by
  obtain ⟨k, F, he, hF, i, hc, hdiv, h336, hlen, hpr, hb, hw⟩ := h
  let : IsSimpleGroup (F i) := (hF i).1
  have hn : ¬ Group.IsSolvable (F i) := fun hh => (hF i).2 ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hh⟩⟩
  refine ⟨k, F, he, hF, i, hc, hdiv, h336, ?_, hpr, hb, hw⟩
  by_cases h7 : 7 ≤ (Nat.card (F i)).primeFactorsList.length
  · exact Or.inl h7
  have h6 : (Nat.card (F i)).primeFactorsList.length = 6 := by omega
  by_cases h16 : 16 ∣ Nat.card (F i)
  · exact Or.inr (Or.inr (card_eq_336_of_simple_length_six_of_sixteen_dvd _ hn h6 h16))
  · exact Or.inr (Or.inl ⟨h6, h16⟩)

end Erdos1160

/-- info: 'Erdos1160.simple_type_census_of_six_and_ten_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.simple_type_census_of_six_and_ten_bound
