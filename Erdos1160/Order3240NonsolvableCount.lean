module

public import Erdos1160.Order3240RadicalFree
public import Erdos1160.SolvableRadicalChiefFactorRecurrence
import all Erdos1160.Order1680NonsolvableCount
import all Erdos1160.Order2160NonsolvableCount
import all Erdos1160.Order3960NonsolvableReduction
import all Erdos1160.SolvableRadicalChiefFactorFiniteCount
import Erdos1160.FiniteOddNonsolvableCounts
import Erdos1160.Order1620RadicalFree
import Erdos1160.Order1080Count
import Mathlib.Data.Fin.VecNotation

/-! # A bound for nonsolvable groups of order 3240 -/

@[expose] public section

namespace Erdos1160

private theorem order3240_radical_quotient_cover (G : FiniteGrp.{0}) (hG : Nat.card G = 3240)
    (hn : ¬ Group.IsSolvable G) :
    HasSolvableRadicalQuotientOrder 60 G ∨ HasSolvableRadicalQuotientOrder 120 G ∨
    HasSolvableRadicalQuotientOrder 360 G ∨ HasSolvableRadicalQuotientOrder 1080 G := by
  let R := solvableRadical G
  let Q := FiniteGrp.of (G ⧸ R)
  have hd : Nat.card Q ∣ 3240 := hG ▸ R.card_quotient_dvd_card
  have hns : ¬ Group.IsSolvable Q := by
    intro he
    let : Group.IsSolvable (G ⧸ R) := he
    exact hn (Group.isSolvable_of_subgroup_quotient R)
  have hp : 1 < Nat.card Q := by
    by_contra! hh
    let : Subsingleton (G ⧸ R) := Finite.card_le_one_iff_subsingleton.mp hh
    exact hns (inferInstanceAs (Group.IsSolvable (G ⧸ R)))
  have hrad : ∀ N : Subgroup Q, N.Normal → Group.IsSolvable N → N = ⊥ :=
    quotient_solvableRadical_no_solvable_normal_subgroup G
  have test : ∀ n ∈ (3240 : ℕ).divisors,
      n ∣ 2160 ∨ n ∣ 1620 ∨ n.primeFactors.card ≤ 2 ∨ n = 3240 := by decide +kernel
  have hd' : Nat.card Q ∣ 2160 := by
    rcases test _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) with h | h | h | h
    · exact h
    · rcases card_eq_60_or_180_or_540_of_radical_free_dvd_1620 h hp hrad with he | he | he <;>
        rw [he] <;> decide
    · exact (hns (isSolvable_of_primeFactors_card_le_two Q h)).elim
    · exact (not_order3240_radical_free h hrad).elim
  change Nat.card Q = 60 ∨ Nat.card Q = 120 ∨ Nat.card Q = 360 ∨ Nat.card Q = 1080
  rcases order2160_terminal_order Q hd' hns hp hrad with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact ((by decide : ¬ 720 ∣ 3240) (h ▸ hd)).elim
  · exact Or.inr (Or.inr (Or.inr h))
  · exact ((by decide : ¬ 2160 ∣ 3240) (h ▸ hd)).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem order3240_lift_values :
    refinedRadicalChiefLiftMultiplier 60 6 3240 = 629894880 ∧
    refinedRadicalChiefLiftMultiplier 120 5 3240 = 42833448 ∧
    refinedRadicalChiefLiftMultiplier 360 4 3240 = 1522152 ∧
    refinedRadicalChiefLiftMultiplier 1080 2 3240 = 5832 := by decide +kernel

/-- There are at most 29,384,790,574,825,800 nonsolvable classes of order 3240. -/
theorem gWith_order3240_nonsolvable_le :
    gWith (fun G => ¬ Group.IsSolvable G) 3240 ≤ 29384790574825800 := by
  let F : Fin 4 → FiniteGrp.{0} → Prop := ![HasSolvableRadicalQuotientOrder 60,
    HasSolvableRadicalQuotientOrder 120, HasSolvableRadicalQuotientOrder 360,
    HasSolvableRadicalQuotientOrder 1080]
  have h := gWith_le_sum_of_cover (fun G => ¬ Group.IsSolvable G) F 3240 (by
    intro G hG hn
    rcases order3240_radical_quotient_cover G hG hn with h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  change _ ≤ gWith (HasSolvableRadicalQuotientOrder 60) 3240 +
    (gWith (HasSolvableRadicalQuotientOrder 120) 3240 +
    (gWith (HasSolvableRadicalQuotientOrder 360) 3240 +
      gWith (HasSolvableRadicalQuotientOrder 1080) 3240)) at h
  have aux {d f B M : ℕ} (hB : gWith (fun G => solvableRadical G = ⊥) d ≤ B)
      (hdf : 3240 ≤ 2 ^ f * d) (hM : refinedRadicalChiefLiftMultiplier d f 3240 = M) :
      gWith (HasSolvableRadicalQuotientOrder d) 3240 ≤ B * M := by
    have hh := gWith_radical_quotient_le_chief_lift_multiplier refinedRadicalChiefActionCount
      d f 3240 (refined_radical_chief_factor_bounds _) (by decide) hdf
    rw [show radicalChiefLiftMultiplier refinedRadicalChiefActionCount d f 3240 = M from hM,
      gWith_radical_quotient_order_self] at hh
    exact hh.trans (Nat.mul_le_mul_right _ hB)
  obtain ⟨v60, v120, v360, v1080⟩ := order3240_lift_values
  have h1080 := gWith_radical_quotient_le_of_refined_terminal_cap 1080 2 3240 5038478449896 5832
    (by decide) g_order1080_le (by decide) v1080
  exact h.trans (Nat.add_le_add (aux gWith_order_sixty_radical_free_le_one (by decide) v60)
    (Nat.add_le_add (aux gWith_order_one_hundred_twenty_radical_free_le_one (by decide) v120)
    (Nat.add_le_add (aux gWith_radical_free_360_le (by decide) v360) h1080)))

end Erdos1160

/-- info: 'Erdos1160.gWith_order3240_nonsolvable_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order3240_nonsolvable_le
