module

public import Erdos1160.Order3024Mover
import all Erdos1160.Order3024Mover
public import Erdos1160.SolvableRadicalChiefFactorRecurrence
import all Erdos1160.SolvableRadicalChiefFactorFiniteCount
import all Erdos1160.OddExtensionFibers
import all Erdos1160.Order1512Sylow
import Erdos1160.Order1512NonsolvableCount
import Erdos1160.OrderFiveHundredFourNormalizerCosetBound
import Erdos1160.OrderOneHundredSixtyEight
import Erdos1160.OrderOneThousandEight
import Erdos1160.OrderThreeHundredThirtySix
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Data.Fin.VecNotation

@[expose] public section

open Equiv Finset Subgroup

namespace Erdos1160

private theorem gWith_order3024_radical_free_le :
    gWith (fun G => solvableRadical G = ⊥) 3024 ≤ 17417532568633344000 := by
  classical
  let : ∀ c : Order3024.Cube, Finite (Order3024.Mover c) := fun c => by
    unfold Order3024.Mover
    infer_instance
  let model (z : Order3024.Binary × (Σ c : Order3024.Cube, Order3024.Mover c)) :=
    cls (FiniteGrp.of ↥(Order3024.markedGroup z.1 z.2.1 ⊔ zpowers z.2.2.val))
  have hcover : classesWith (fun G => solvableRadical G = ⊥) 3024 ⊆ Set.range model := by
    rintro _ ⟨G, ⟨hG, hR⟩, rfl⟩
    have hr (N : Subgroup G) (hn : N.Normal) (hs : Group.IsSolvable N) : N = ⊥ := by
      let : N.Normal := hn
      let : Group.IsSolvable N := hs
      exact eq_bot_iff.mpr (hR ▸ le_solvableRadical N)
    obtain ⟨b, c, t, ⟨e⟩⟩ := Order3024.exists_mover_model G hG hr
    exact ⟨(b, ⟨c, t⟩), ((cls_eq_iff G _).mpr ⟨e⟩).symm⟩
  have hsum : Nat.card (Σ c : Order3024.Cube, Order3024.Mover c) ≤
      Nat.card Order3024.Cube * 308558896128000 := by
    rw [Nat.card_sigma]
    calc
      _ ≤ ∑ _c : Order3024.Cube, 308558896128000 :=
        Finset.sum_le_sum fun _ _ => Order3024.mover_card_le _
      _ = _ := by simp [Nat.card_eq_fintype_card]
  calc
    _ ≤ (Set.range model).ncard := Set.ncard_le_ncard hcover (Set.finite_range _)
    _ ≤ Nat.card (Order3024.Binary × (Σ c : Order3024.Cube, Order3024.Mover c)) :=
      Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := model))
    _ ≤ Nat.card Order3024.Binary * (Nat.card Order3024.Cube * 308558896128000) := by
      rw [Nat.card_prod]
      exact Nat.mul_le_mul_left _ hsum
    _ = _ := by rw [Order3024.code_card.1, Order3024.code_card.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem order3024_multipliers :
    refinedRadicalChiefLiftMultiplier 168 5 3024 = 2612736 ∧
    refinedRadicalChiefLiftMultiplier 336 4 3024 = 23760 ∧
    refinedRadicalChiefLiftMultiplier 504 3 3024 = 41472 ∧
    refinedRadicalChiefLiftMultiplier 1008 2 3024 = 432 ∧
    refinedRadicalChiefLiftMultiplier 1512 1 3024 = 64 := by decide +kernel

/-- The bound counts the radical-free groups through their Sylow seven action
and lifts the five smaller radical quotients through solvable chief factors. -/
theorem gWith_order3024_nonsolvable_le :
    gWith (fun G => ¬ Group.IsSolvable G) 3024 ≤ 17420412701068057728 := by
  let F : Fin 6 → FiniteGrp.{0} → Prop := ![HasSolvableRadicalQuotientOrder 168,
    HasSolvableRadicalQuotientOrder 336, HasSolvableRadicalQuotientOrder 504,
    HasSolvableRadicalQuotientOrder 1008, HasSolvableRadicalQuotientOrder 1512,
    HasSolvableRadicalQuotientOrder 3024]
  have h := gWith_le_sum_of_cover (fun G => ¬ Group.IsSolvable G) F 3024 (by
    intro G hG hn
    let R := solvableRadical G
    let Q := G ⧸ R
    have hd : Nat.card Q ∣ 3024 := hG ▸ R.card_quotient_dvd_card
    have hnQ : ¬ Group.IsSolvable Q := by
      intro hs
      let : Group.IsSolvable (G ⧸ R) := hs
      exact hn (Group.isSolvable_of_subgroup_quotient R)
    have hc : ∀ m ∈ (3024 : ℕ).divisors, m ∣ 756 ∨ m ∣ 432 ∨ m ∣ 112 ∨
        m = 168 ∨ m = 336 ∨ m = 504 ∨ m = 1008 ∨ m = 1512 ∨ m = 3024 := by decide +kernel
    rcases hc _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) with h | h | h | h | h | h | h | h | h
    · exact (hnQ (isSolvable_of_card_dvd_756 h)).elim
    · exact (hnQ (isSolvable_of_card_dvd_two_prime_powers1512 Nat.prime_two Nat.prime_three
        (a := 4) (b := 3) h)).elim
    · exact (hnQ (isSolvable_of_card_dvd_two_prime_powers1512 Nat.prime_two Nat.prime_seven
        (a := 4) (b := 1) h)).elim
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
    · exact ⟨5, h⟩)
  have hs : gWith (fun G => ¬ Group.IsSolvable G) 3024 ≤
      gWith (HasSolvableRadicalQuotientOrder 168) 3024 + gWith (HasSolvableRadicalQuotientOrder 336) 3024 +
      gWith (HasSolvableRadicalQuotientOrder 504) 3024 + gWith (HasSolvableRadicalQuotientOrder 1008) 3024 +
      gWith (HasSolvableRadicalQuotientOrder 1512) 3024 + gWith (HasSolvableRadicalQuotientOrder 3024) 3024 := by
    simpa [F, Fin.sum_univ_succ, add_assoc] using h
  obtain ⟨m₁, m₂, m₃, m₄, m₅⟩ := order3024_multipliers
  have h₁ := gWith_radical_quotient_le_of_refined_terminal_cap 168 5 3024 1400 2612736
    (by decide) g_one_hundred_sixty_eight_le_1400 (by decide) m₁
  have h₂ := gWith_radical_quotient_le_of_refined_terminal_cap 336 4 3024 93864 23760
    (by decide) g_three_hundred_thirty_six_le_93864 (by decide) m₂
  have h₃ := gWith_radical_quotient_le_of_refined_terminal_cap 504 3 3024 873880 41472
    (by decide) g_five_hundred_four_le_873880 (by decide) m₃
  have h₄ := gWith_radical_quotient_le_of_refined_terminal_cap 1008 2 3024 451524544 432
    (by decide) g_one_thousand_eight_le (by decide) m₄
  have hB : gWith (fun G => solvableRadical G = ⊥) 1512 ≤ 44998363226880 := by
    apply (Higman.gWith_le_of_order_cover (P := fun G => solvableRadical G = ⊥)
      (Q := fun G => ¬ Group.IsSolvable G) ?_).trans gWith_order1512_nonsolvable_le
    intro G hG hr hsG
    let : Group.IsSolvable G := hsG
    have hle : (⊤ : Subgroup G) ≤ ⊥ := hr ▸ le_solvableRadical (⊤ : Subgroup G)
    have hc := congrArg (fun N : Subgroup G => Nat.card N) (le_antisymm hle bot_le)
    rw [Subgroup.card_top, Subgroup.card_bot, hG] at hc
    omega
  have h₅ := gWith_radical_quotient_le_chief_lift_multiplier refinedRadicalChiefActionCount
    1512 1 3024 (refined_radical_chief_factor_bounds _) (by decide) (by decide)
  rw [show radicalChiefLiftMultiplier refinedRadicalChiefActionCount 1512 1 3024 = 64 from m₅,
    gWith_radical_quotient_order_self] at h₅
  have h₅' := h₅.trans (Nat.mul_le_mul_right 64 hB)
  rw [gWith_radical_quotient_order_self] at hs
  have h₆ := gWith_order3024_radical_free_le
  omega

end Erdos1160

/-- info: 'Erdos1160.gWith_order3024_nonsolvable_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order3024_nonsolvable_le
