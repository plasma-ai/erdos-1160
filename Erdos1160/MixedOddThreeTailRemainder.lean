module

public import Erdos1160.MixedClassTwoImageTail

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

/-- The proved mixed odd-part-three region, at binary core exponents at least 512. -/
def HasVerifiedMixedOddThreeTail (n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ a : ℕ, 512 ≤ a ∧ n = 2 ^ a * 6 ∧
    (HasExtremeMixedOddThreeCoreRank a G ∨ HasMixedClassTwoSmallImageCore a G)

@[simp]
theorem hasVerifiedMixedOddThreeTail_iff (a : ℕ) (G : FiniteGrp.{0}) :
    HasVerifiedMixedOddThreeTail (2 ^ a * 6) G ↔
      512 ≤ a ∧ (HasExtremeMixedOddThreeCoreRank a G ∨ HasMixedClassTwoSmallImageCore a G) := by
  constructor
  · rintro ⟨b, hb, he, hG⟩
    have hab : a = b := Nat.pow_right_injective (by decide : 1 < (2 : ℕ))
      (Nat.mul_right_cancel (by decide : 0 < 6) he)
    subst b
    exact ⟨hb, hG⟩
  · rintro ⟨ha, hG⟩
    exact ⟨a, ha, rfl, hG⟩

set_option exponentiation.threshold 512 in
/-- Every group order below the tail cutoff remains outside the proved region. -/
theorem not_hasVerifiedMixedOddThreeTail_of_lt {n : ℕ} (hn : n < 2 ^ 512 * 6)
    (G : FiniteGrp.{0}) : ¬ HasVerifiedMixedOddThreeTail n G := by
  rintro ⟨a, ha, rfl, _⟩
  have hp : (2 : ℕ) ^ 512 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  exact (not_lt_of_ge (Nat.mul_le_mul_right 6 hp)) hn

open Classical in
/-- The mixed odd-part-three remainder keeps every lower order and excludes
the proved region at binary core exponents at least 512. -/
def MixedOddPartThreeRemainderBound (T : ℕ) : Prop :=
  ∀ m, T ≤ m →
    64 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 3,
      gWith (fun G => (¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G) ∧
        ¬ HasVerifiedMixedOddThreeTail n G) n) ≤ g (2 ^ m)

private theorem sum_verified_mixed_odd_three_le (m : ℕ) :
    (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 3,
      gWith (HasVerifiedMixedOddThreeTail n) n) ≤
    ∑ a ∈ Icc 512 (m - 3), gWith
      (fun G => HasExtremeMixedOddThreeCoreRank a G ∨ HasMixedClassTwoSmallImageCore a G)
      (2 ^ a * 6) := by
  classical
  let S := (Ico 1 (2 ^ m)).filter fun n => oddPart n = 3
  let T := S.filter fun n => ∃ a : ℕ, 512 ≤ a ∧ n = 2 ^ a * 6
  let f (n : ℕ) := gWith (HasVerifiedMixedOddThreeTail n) n
  have hsum : (∑ n ∈ S, f n) = ∑ n ∈ T, f n := by
    symm
    apply sum_subset (filter_subset _ _)
    intro n hn hnt
    have hnone : ∀ G, ¬ HasVerifiedMixedOddThreeTail n G := by
      rintro G ⟨a, ha, he, _⟩
      exact hnt (mem_filter.mpr ⟨hn, a, ha, he⟩)
    simp [f, gWith, hnone]
  have hsubset : T ⊆ (Icc 512 (m - 3)).image (fun a => 2 ^ a * 6) := by
    intro n hn
    obtain ⟨hns, a, ha, he⟩ := mem_filter.mp hn
    have hlt := (mem_Ico.mp (mem_filter.mp hns).1).2
    rw [he] at hlt
    have hpow : (2 : ℕ) ^ (a + 2) ≤ 2 ^ a * 6 := by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ (by decide)
    have ham := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (hpow.trans_lt hlt)
    exact mem_image.mpr ⟨a, mem_Icc.mpr ⟨ha, by omega⟩, he.symm⟩
  calc
    _ = ∑ n ∈ T, f n := hsum
    _ ≤ ∑ n ∈ (Icc 512 (m - 3)).image (fun a => 2 ^ a * 6), f n :=
      sum_le_sum_of_subset hsubset
    _ = ∑ a ∈ Icc 512 (m - 3), f (2 ^ a * 6) := by
      exact sum_image fun a _ b _ h => Nat.pow_right_injective (by decide : 1 < (2 : ℕ))
        (Nat.mul_right_cancel (by decide : 0 < 6) h)
    _ = _ := by
      apply sum_congr rfl
      intro a ha
      have hcut := (mem_Icc.mp ha).1
      have he : HasVerifiedMixedOddThreeTail (2 ^ a * 6) =
          (fun G => HasExtremeMixedOddThreeCoreRank a G ∨ HasMixedClassTwoSmallImageCore a G) := by
        funext G
        apply propext
        simp [hcut]
      exact congrArg (fun p => gWith p (2 ^ a * 6)) he

set_option exponentiation.threshold 512 in
/-- The proved mixed tail pays half of the original factor-32 budget. -/
theorem mixed_odd_three_bound_of_tail_remainder (m : ℕ) (hm : 515 ≤ m)
    (hrem : 64 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 3,
      gWith (fun G => (¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G) ∧
        ¬ HasVerifiedMixedOddThreeTail n G) n) ≤ g (2 ^ m)) :
    32 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 3,
      gWith (fun G => ¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G) n) ≤ g (2 ^ m) := by
  let P (G : FiniteGrp.{0}) := ¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G
  let R (n : ℕ) (G : FiniteGrp.{0}) := P G ∧ ¬ HasVerifiedMixedOddThreeTail n G
  let S := (Ico 1 (2 ^ m)).filter fun n => oddPart n = 3
  have hterm (n : ℕ) : gWith P n ≤ gWith (R n) n + gWith (HasVerifiedMixedOddThreeTail n) n := by
    have hcover : classesWith P n ⊆
        classesWith (R n) n ∪ classesWith (HasVerifiedMixedOddThreeTail n) n := by
      rintro _ ⟨G, ⟨hG, hP⟩, rfl⟩
      by_cases ht : HasVerifiedMixedOddThreeTail n G
      · exact Or.inr ⟨G, ⟨hG, ht⟩, rfl⟩
      · exact Or.inl ⟨G, ⟨hG, hP, ht⟩, rfl⟩
    exact (Set.ncard_le_ncard hcover ((classesWith_finite _ _).union
      (classesWith_finite _ _))).trans (Set.ncard_union_le _ _)
  have hall : (∑ n ∈ S, gWith P n) ≤
      (∑ n ∈ S, gWith (R n) n) + ∑ n ∈ S, gWith (HasVerifiedMixedOddThreeTail n) n := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun n _ => hterm n
  have h64 : (64 : ℕ) ≤ 2 ^ 510 := calc
    _ = (2 : ℕ) ^ 6 := rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 6 ≤ 510)
  have hcovered : 64 * (∑ n ∈ S, gWith (HasVerifiedMixedOddThreeTail n) n) ≤ g (2 ^ m) :=
    (Nat.mul_le_mul h64 (sum_verified_mixed_odd_three_le m)).trans
      (mul_sum_mixed_rank_or_class_two_small_image_le m hm)
  change 64 * (∑ n ∈ S, gWith (R n) n) ≤ g (2 ^ m) at hrem
  change 32 * (∑ n ∈ S, gWith P n) ≤ g (2 ^ m)
  omega

/-- The narrower mixed bound supplies the three field of OddPartRemainders. -/
theorem oddPartRemainders_three_of_mixed_tail_remainder {T : ℕ} (hT : 515 ≤ T)
    (hrem : MixedOddPartThreeRemainderBound T) :
    ∀ m, T ≤ m →
      32 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 3,
        gWith (fun G => ¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G) n) ≤ g (2 ^ m) :=
  fun m hm => mixed_odd_three_bound_of_tail_remainder m (hT.trans hm) (hrem m hm)

end Erdos1160

/-- info: 'Erdos1160.oddPartRemainders_three_of_mixed_tail_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.oddPartRemainders_three_of_mixed_tail_remainder
