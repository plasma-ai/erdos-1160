module

public import Erdos1160.Order2160Sylow
public import Erdos1160.SolvableRadicalChiefFactorRecurrence
import all Erdos1160.OddExtensionFibers
import Erdos1160.Order1080Count
import all Erdos1160.Order1260SolvableNormal
import all Erdos1160.Order1440NonsolvableCount
import Erdos1160.Order1620RadicalFree
import all Erdos1160.Order1680NonsolvableCount
import Erdos1160.OrderFiveHundredFortySylow
import Erdos1160.Order720Count
import Erdos1160.OrderThreeHundredSixtySharp
import all Erdos1160.SolvableRadicalChiefFactorFiniteCount
import Mathlib.Data.Fin.VecNotation

/-! # Proper radical quotient contributions at order 2160 -/

@[expose] public section

namespace Erdos1160

private theorem order2160_terminal_order (Q : FiniteGrp.{0}) (hd : Nat.card Q ∣ 2160)
    (hns : ¬ Group.IsSolvable Q) (hp : 1 < Nat.card Q)
    (hrad : ∀ N : Subgroup Q, N.Normal → Group.IsSolvable N → N = ⊥) :
    Nat.card Q = 60 ∨ Nat.card Q = 120 ∨ Nat.card Q = 360 ∨ Nat.card Q = 720 ∨
      Nat.card Q = 1080 ∨ Nat.card Q = 2160 := by
  have hpr : 2 < (Nat.card Q).primeFactors.card :=
    lt_of_not_ge fun h => hns (isSolvable_of_primeFactors_card_le_two Q h)
  have htest : ∀ d : Fin 2161, (d : ℕ) ∣ 2160 → 2 < (d : ℕ).primeFactors.card →
      (d : ℕ) ∣ 1440 ∨ (d : ℕ) ∣ 1620 ∨ (d : ℕ) = 1080 ∨ (d : ℕ) = 2160 := by decide +kernel
  rcases htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd hpr with h | h | h | h
  · rcases order1440_terminal_order_of_radical_free Q h hns hrad with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · rw [h] at hd
      norm_num at hd
  · rcases card_eq_60_or_180_or_540_of_radical_free_dvd_1620 h hp hrad with h | h | h
    · exact Or.inl h
    · obtain ⟨N, hN, hNb, hs⟩ := exists_nontrivial_solvable_normal_of_normal_180 Q ⊤
        (Subgroup.card_top.trans h)
      exact (hNb (hrad N hN hs)).elim
    · rcases order540_normal_five_or_nine h with ⟨N, hn, hc⟩ | ⟨N, hn, hc⟩
      all_goals
        have hs : Group.IsSolvable N := isSolvable_of_primeFactors_card_le_two (FiniteGrp.of N)
          (by change (Nat.card N).primeFactors.card ≤ 2; rw [hc]; decide +kernel)
        have he := (Subgroup.eq_bot_iff_card N).mp (hrad N hn hs)
        omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

theorem order2160_radical_quotient_cover (G : FiniteGrp.{0}) (hG : Nat.card G = 2160)
    (hns : ¬ Group.IsSolvable G) :
    HasSolvableRadicalQuotientOrder 60 G ∨ HasSolvableRadicalQuotientOrder 120 G ∨
      HasSolvableRadicalQuotientOrder 360 G ∨ HasSolvableRadicalQuotientOrder 720 G ∨
      HasSolvableRadicalQuotientOrder 1080 G ∨ HasSolvableRadicalQuotientOrder 2160 G := by
  let R := solvableRadical G
  let Q := FiniteGrp.of (G ⧸ R)
  have hd : Nat.card Q ∣ 2160 := hG ▸ R.card_quotient_dvd_card
  have hq : ¬ Group.IsSolvable Q := by
    intro h
    let : Group.IsSolvable (G ⧸ R) := h
    exact hns (Group.isSolvable_of_subgroup_quotient R)
  have hp : 1 < Nat.card Q := by
    by_contra! h
    let : Subsingleton (G ⧸ R) := Finite.card_le_one_iff_subsingleton.mp h
    exact hq (inferInstanceAs (Group.IsSolvable (G ⧸ R)))
  exact order2160_terminal_order Q hd hq hp (quotient_solvableRadical_no_solvable_normal_subgroup G)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem order2160_lift_values :
    refinedRadicalChiefLiftMultiplier 60 6 2160 = 236252160 ∧
    refinedRadicalChiefLiftMultiplier 120 5 2160 = 2529792 ∧
    refinedRadicalChiefLiftMultiplier 360 3 2160 = 41472 ∧
    refinedRadicalChiefLiftMultiplier 720 2 2160 = 432 ∧
    refinedRadicalChiefLiftMultiplier 1080 1 2160 = 64 := by decide +kernel

theorem gWith_order2160_nonsolvable_le_radical_free_add :
    gWith (fun G => ¬ Group.IsSolvable G) 2160 ≤
      322815079025328 + gWith (fun G => solvableRadical G = ⊥) 2160 := by
  let F : Fin 6 → FiniteGrp.{0} → Prop := ![HasSolvableRadicalQuotientOrder 60,
    HasSolvableRadicalQuotientOrder 120, HasSolvableRadicalQuotientOrder 360,
    HasSolvableRadicalQuotientOrder 720, HasSolvableRadicalQuotientOrder 1080,
    HasSolvableRadicalQuotientOrder 2160]
  have h := gWith_le_sum_of_cover (fun G => ¬ Group.IsSolvable G) F 2160 (by
    intro G hG hn
    rcases order2160_radical_quotient_cover G hG hn with h | h | h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
    · exact ⟨5, h⟩)
  have h' : gWith (fun G => ¬ Group.IsSolvable G) 2160 ≤
      gWith (HasSolvableRadicalQuotientOrder 60) 2160 + gWith (HasSolvableRadicalQuotientOrder 120) 2160 +
      gWith (HasSolvableRadicalQuotientOrder 360) 2160 + gWith (HasSolvableRadicalQuotientOrder 720) 2160 +
      gWith (HasSolvableRadicalQuotientOrder 1080) 2160 + gWith (HasSolvableRadicalQuotientOrder 2160) 2160 := by
    simpa [F, Fin.sum_univ_succ, add_assoc] using h
  rw [gWith_radical_quotient_order_self] at h'
  have aux {d f M : ℕ} (hB : gWith (fun G => solvableRadical G = ⊥) d ≤ 1)
      (hdf : 2160 ≤ 2 ^ f * d) (hM : refinedRadicalChiefLiftMultiplier d f 2160 = M) :
      gWith (HasSolvableRadicalQuotientOrder d) 2160 ≤ M := by
    have h := gWith_radical_quotient_le_chief_lift_multiplier refinedRadicalChiefActionCount
      d f 2160 (refined_radical_chief_factor_bounds _) (by decide) hdf
    rw [show radicalChiefLiftMultiplier refinedRadicalChiefActionCount d f 2160 = M from hM,
      gWith_radical_quotient_order_self] at h
    exact h.trans ((Nat.mul_le_mul_right _ hB).trans_eq (one_mul M))
  obtain ⟨hm₁, hm₂, hm₃, hm₄, hm₅⟩ := order2160_lift_values
  have h₁ := aux gWith_order_sixty_radical_free_le_one (by decide) hm₁
  have h₂ := aux gWith_order_one_hundred_twenty_radical_free_le_one (by decide) hm₂
  have h₃ := gWith_radical_quotient_le_of_refined_terminal_cap 360 3 2160 285194 41472
    (by decide) g_three_hundred_sixty_le_285194 (by decide) hm₃
  have h₄ := gWith_radical_quotient_le_of_refined_terminal_cap 720 2 2160 787944177 432
    (by decide) g_order720_le (by decide) hm₄
  have h₅ := gWith_radical_quotient_le_of_refined_terminal_cap 1080 1 2160 5038478449896 64
    (by decide) g_order1080_le (by decide) hm₅
  omega

def HasOrder2160PermutationResidual (G : FiniteGrp.{0}) : Prop :=
  solvableRadical G = ⊥ ∧
    (Nat.card (Sylow 5 G) = 36 ∨ Nat.card (Sylow 5 G) = 216) ∧
    ∃ H : Subgroup G, H.normalCore = ⊥ ∧ (H.index = 10 ∨ H.index = 20)

theorem gWith_order2160_nonsolvable_le_permutation_residual :
    gWith (fun G => ¬ Group.IsSolvable G) 2160 ≤
      322815079025328 + gWith HasOrder2160PermutationResidual 2160 := by
  have hsub : classesWith (fun G => solvableRadical G = ⊥) 2160 ⊆
      classesWith HasOrder2160PermutationResidual 2160 := by
    rintro _ ⟨G, ⟨hG, hb⟩, rfl⟩
    have hrad (N : Subgroup G) (hn : N.Normal) (hs : Group.IsSolvable N) : N = ⊥ := by
      let : N.Normal := hn
      let : Group.IsSolvable N := hs
      exact le_antisymm ((le_solvableRadical N).trans_eq hb) bot_le
    exact ⟨G, ⟨hG, hb, order2160_radical_free_sylow_five_count hG hrad,
      order2160_radical_free_index_ten_or_twenty hG hrad⟩, rfl⟩
  exact gWith_order2160_nonsolvable_le_radical_free_add.trans
    (Nat.add_le_add_left (Set.ncard_le_ncard hsub (classesWith_finite _ _)) _)

end Erdos1160
