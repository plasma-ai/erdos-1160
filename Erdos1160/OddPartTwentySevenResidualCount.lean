module

public import Erdos1160.OddPartTwentySevenNonnormalCount
public import Erdos1160.OddPartTwentySevenNormalCount
public import Erdos1160.OddTwentySevenIndexTwoCover
public import Erdos1160.TernaryPlaneIndexTwoCore

/-!
# The residual class count at odd part 27
-/

@[expose] public section

namespace Erdos1160

local instance oddPartTwentySevenResidualCountPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance oddPartTwentySevenResidualCountPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Groups of odd part 27 outside the normal solvable Hall family and
the normal Sylow two family with nilpotent complement. -/
def OddPartTwentySevenResidual (G : FiniteGrp.{0}) : Prop :=
  ¬ HasNormalSolvable 27 G ∧ ¬ HasNormalSylowTwoWithNilpotentComplement 27 G

private theorem oddPartTwentySevenResidual_cover {a : ℕ} (G : FiniteGrp.{0})
    (hG : Nat.card G = 2 ^ a * 27) (h : OddPartTwentySevenResidual G) :
    OddPartTwentySevenNormalResidual G ∨ (3 ≤ a ∧ OddPartTwentySevenIntermediate (a - 3) G) ∨
      (4 ≤ a ∧ OddPartTwentySevenIndexTwo (a - 4) G) := by
  by_cases hn : HasNormalSylowThreeInBinaryCoreQuotient G
  · exact Or.inl ⟨h.1, h.2, hn⟩
  let B : Sylow 2 G := Classical.choice inferInstance
  let P : Sylow 3 G := Classical.choice inferInstance
  have hB : ¬ B.toSubgroup.Normal := by
    intro hBn
    have hnd : ¬ 3 ∣ 2 ^ a := fun h => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
    have hP := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 3)
      (hG.trans (mul_comm _ _)) hnd).1
    exact h.2 ⟨⟨B, hBn⟩, P.toSubgroup, hP, P.isPGroup'.isNilpotent⟩
  obtain ⟨u, _, hua, hcore, hQ⟩ := odd_part_twenty_seven_core_data B hG hB
  let : Group.IsSolvable G := isSolvable_of_card_two_pow_mul_prime_cube (p := 3) hG
  let Q := G ⧸ B.normalCore
  let S : Sylow 3 Q := Classical.choice inferInstance
  have hS (T : Sylow 3 Q) : ¬ T.toSubgroup.Normal := fun hT => hn ⟨B, T, hT⟩
  have hcoreQ (N : Subgroup Q) (hN : N.Normal) (hNp : IsPGroup 2 N) : N = ⊥ := by
    let : N.Normal := hN
    exact normal_pgroup_eq_bot_sylowCore_quotient B N hNp
  have hcases := solvable_odd_twenty_seven_nonnormal_sylow_three_order_cases S hQ hcoreQ (hS S)
  rcases hcases.1 with rfl | rfl
  · let : B.normalCore.Characteristic := sylow_normalCore_characteristic B
    exact Or.inr (Or.inl ⟨hua, oddPartTwentySevenIntermediate_of_quotient
      B.normalCore hcore (MulEquiv.refl Q) hQ hcoreQ S (hS S)⟩)
  · obtain ⟨Q₀, hQ₀normal, hQ₀index, hQ₀, _⟩ :=
      exists_order_two_hundred_sixteen_core_of_nonnormal_sylow_three_of_card_four_hundred_thirty_two
        S hQ hcoreQ (hS S)
    let : Q₀.Normal := hQ₀normal
    let f := QuotientGroup.mk' B.normalCore
    have hker : Nat.card f.ker = 2 ^ (a - 4) := by rw [QuotientGroup.ker_mk', hcore]
    obtain ⟨G₀, hG₀normal, hG₀index, hG₀, K, hKchar, hK, _, ⟨e⟩, hcore₀, hn₀⟩ :=
      exists_indexTwo_subgroup_core_quotient f (QuotientGroup.mk'_surjective B.normalCore)
        hker hcoreQ Q₀ hQ₀index hS
    let : G₀.Normal := hG₀normal
    let S₀ : Sylow 3 Q₀ := Classical.choice inferInstance
    have hP := @oddPartTwentySevenIntermediate_of_quotient (FiniteGrp.of G₀) (a - 4) Q₀
      _ _ _ K hKchar hK e hQ₀ hcore₀ S₀ (hn₀ S₀)
    have hG₀quot : Nat.card (G ⧸ G₀) = 2 := G₀.index_eq_card.symm.trans hG₀index
    let eG₀ : G ⧸ G₀ ≃* CyclicPrime 2 := mulEquivOfPrimeCardEq hG₀quot (by simp [CyclicPrime])
    exact Or.inr (Or.inr ⟨hua, FiniteGrp.of G₀, hQ₀ ▸ hG₀, hP, ⟨extensionOfQuotient G₀ eG₀⟩⟩)

private theorem gWith_guarded_le (P : FiniteGrp.{0} → Prop) (n b : ℕ) (c : Prop)
    [Decidable c] (h : c → gWith P n ≤ b) :
    gWith (fun G => c ∧ P G) n ≤ if c then b else 0 := by
  by_cases hc : c
  · rw [ite_eq_left hc]
    simpa only [hc, true_and] using h hc
  · simp [gWith, hc]

/-- At every even order of odd part 27, the residue is covered by the
normal family and the two mixed Sylow quotient sizes. -/
theorem gWith_odd_part_twenty_seven_residual_le (a : ℕ) :
    gWith OddPartTwentySevenResidual (2 ^ a * 27) ≤ oddPartTwentySevenOrderUpperBound a := by
  let n := 2 ^ a * 27
  let A := classesWith OddPartTwentySevenNormalResidual n
  let B := classesWith (fun G => 3 ≤ a ∧ OddPartTwentySevenIntermediate (a - 3) G) n
  let C := classesWith (fun G => 4 ≤ a ∧ OddPartTwentySevenIndexTwo (a - 4) G) n
  have hcover : classesWith OddPartTwentySevenResidual n ⊆ A ∪ B ∪ C := by
    rintro _ ⟨G, ⟨hG, h⟩, rfl⟩
    rcases oddPartTwentySevenResidual_cover G hG h with hA | hB | hC
    · exact Or.inl (Or.inl ⟨G, ⟨hG, hA⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨G, ⟨hG, hB⟩, rfl⟩)
    · exact Or.inr ⟨G, ⟨hG, hC⟩, rfl⟩
  have hA := gWith_odd_part_twenty_seven_normal_residual_le a
  have hB : B.ncard ≤ oddPartTwentySevenNonnormalTerm a 3 2 12 513 := by
    apply gWith_guarded_le
    intro ha
    have he : 216 * 2 ^ (a - 3) = n := by
      dsimp [n]
      rw [show 216 = 2 ^ 3 * 27 by decide, mul_comm, ← mul_assoc, ← pow_add, Nat.sub_add_cancel ha]
    rw [← he]
    simpa only [Nat.mul_comm] using gWith_odd_part_twenty_seven_intermediate_le (a - 3)
  have hC : C.ncard ≤ oddPartTwentySevenNonnormalTerm a 4 3 21 2249 := by
    apply gWith_guarded_le
    intro ha
    have he : 432 * 2 ^ (a - 4) = n := by
      dsimp [n]
      rw [show 432 = 2 ^ 4 * 27 by decide, mul_comm, ← mul_assoc, ← pow_add, Nat.sub_add_cancel ha]
    rw [← he]
    simpa only [Nat.mul_comm] using gWith_odd_part_twenty_seven_index_two_le (a - 4)
  calc
    _ ≤ (A ∪ B ∪ C).ncard := Set.ncard_le_ncard hcover
      (((classesWith_finite _ _).union (classesWith_finite _ _)).union (classesWith_finite _ _))
    _ ≤ (A ∪ B).ncard + C.ncard := Set.ncard_union_le _ _
    _ ≤ A.ncard + B.ncard + C.ncard := Nat.add_le_add_right (Set.ncard_union_le _ _) _
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add hA hB) hC

end Erdos1160

/-- info: 'Erdos1160.gWith_odd_part_twenty_seven_residual_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_odd_part_twenty_seven_residual_le
