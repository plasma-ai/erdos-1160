module

public import Erdos1160.CyclicTwoExtensionCount
public import Erdos1160.OddPartTwentySevenSeventyTwoBaseCount
public import Erdos1160.OddPartTwentySevenSplitLift
public import Erdos1160.OddTwentySevenCyclicThreeCount
public import Erdos1160.OddTwentySevenQuotientRank
public import Erdos1160.TernaryPlaneOrderTwoHundredSixteen

/-!
# Counting the two mixed Sylow core-quotient types at odd part 27
-/

@[expose] public section

namespace Erdos1160

local instance oddPartTwentySevenNonnormalCountPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance oddPartTwentySevenNonnormalCountPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The index-three kernel of the split extension is counted by the order-72
quotient bound. The characteristic binary subgroup also controls lifts
of a subsequent cyclic extension of order two. -/
def OddPartTwentySevenIntermediate (r : ℕ) (E : FiniteGrp.{0}) : Prop :=
  (∃ (N : Subgroup E) (hN : N.Characteristic), letI := hN
    Nat.card N = 2 ^ r ∧ Nat.card (E ⧸ N) = 216 ∧ Group.rank (E ⧸ N) ≤ 8) ∧
  ∃ L : FiniteGrp.{0}, Nat.card L = 72 * 2 ^ r ∧ HasCharacteristicBinaryCoreSeventyTwoSplit r L ∧
    ∃ φ : CyclicPrime 3 →* MulAut L, Nonempty (E ≃* L ⋊[φ] CyclicPrime 3)

/-- The order-216 quotient with trivial binary core and nonnormal Sylow
three gives the counted split family. -/
theorem oddPartTwentySevenIntermediate_of_quotient {E : FiniteGrp.{0}} {r : ℕ}
    {Q : Type} [Group Q] [Finite Q] [Group.IsSolvable Q]
    (N : Subgroup E) [N.Characteristic] (hN : Nat.card N = 2 ^ r)
    (e : E ⧸ N ≃* Q) (hQ : Nat.card Q = 216)
    (hcore : ∀ H : Subgroup Q, H.Normal → IsPGroup 2 H → H = ⊥)
    (S : Sylow 3 Q) (hS : ¬ S.toSubgroup.Normal) :
    OddPartTwentySevenIntermediate r E := by
  obtain ⟨D, H, hD, hH, K, hKnormal, hK, hrank, φ, ⟨v⟩⟩ :=
    split_order_two_hundred_sixteen_of_solvable_odd_twenty_seven_core_of_nonnormal_sylow_three
      S hQ hcore hS
  let : K.Normal := hKnormal
  let f := e.toMonoidHom.comp (QuotientGroup.mk' N)
  have hf : Function.Surjective f := e.surjective.comp (QuotientGroup.mk'_surjective N)
  have hker : Nat.card f.ker = 2 ^ r := by
    have heq : f.ker = N := by
      ext x
      change e (QuotientGroup.mk x) = 1 ↔ x ∈ N
      rw [← e.map_one, e.injective.eq_iff, QuotientGroup.eq_one_iff]
    rwa [heq]
  obtain ⟨L, hL, ⟨K₀, hK₀char, hK₀, ⟨eL⟩⟩, ψ, hψ⟩ :=
    exists_order_twenty_seven_split_lift f hf r hker hcore v hD hH K hK
  have hrankQ := rank_le_five_of_split_nine_over_twenty_four v hD hH K hK hrank
  refine ⟨⟨N, inferInstance, hN, (Nat.card_congr e.toEquiv).trans hQ, ?_⟩,
    FiniteGrp.of L, hL, ?_, ψ, hψ⟩
  · rw [Group.rank_congr e]
    exact hrankQ.trans (by decide)
  · exact @hasCharacteristicBinaryCoreSeventyTwoSplit_of_split r (FiniteGrp.of L) K₀ hK₀char hK₀
      D K _ _ _ _ (φ.comp K.subtype) hD hK hrank eL

/-- Counting the index-three split branch needs only the order-72 count
and the three-part of each kernel's automorphism group. -/
theorem gWith_odd_part_twenty_seven_intermediate_le (r : ℕ) :
    gWith (OddPartTwentySevenIntermediate r) (216 * 2 ^ r) ≤
      g (2 ^ r) * 2 ^ (2 * r.choose 2 + 12 * r + 513) := by
  let P := HasCharacteristicBinaryCoreSeventyTwoSplit r
  have hcount := gWith_cyclicThree_split_classes_le_of_characteristic_binary P r
    (fun L _ hL => exists_characteristic_binary_core_seventy_two hL)
  calc
    _ ≤ gWith (fun E => ∃ L : FiniteGrp.{0}, Nat.card L = 72 * 2 ^ r ∧ P L ∧
          ∃ φ : CyclicPrime 3 →* MulAut L, Nonempty (E ≃* L ⋊[φ] CyclicPrime 3)) (216 * 2 ^ r) := by
        apply Set.ncard_le_ncard _ (classesWith_finite _ _)
        apply Set.image_mono
        exact fun E hE => ⟨hE.1, hE.2.2⟩
    _ ≤ gWith P (72 * 2 ^ r) * 2 ^ (2 * r + 504) := hcount
    _ ≤ (g (2 ^ r) * 2 ^ (2 * r.choose 2 + 10 * r + 9)) * 2 ^ (2 * r + 504) :=
      Nat.mul_le_mul_right _ (gWith_characteristic_binary_core_seventy_two_split_le r)
    _ = _ := by
      rw [mul_assoc, ← pow_add]
      have he : 2 * r.choose 2 + 10 * r + 9 + (2 * r + 504) = 2 * r.choose 2 + 12 * r + 513 := by omega
      rw [he]

/-- An index-two extension of the intermediate family. -/
def OddPartTwentySevenIndexTwo (r : ℕ) (E : FiniteGrp.{0}) : Prop :=
  ∃ L : FiniteGrp.{0}, Nat.card L = 216 * 2 ^ r ∧ OddPartTwentySevenIntermediate r L ∧
    Nonempty (GroupExtension L E (CyclicPrime 2))

private theorem card_binary_aut_mul_card_le (r : ℕ) (L : FiniteGrp.{0})
    (hL : Nat.card L = 216 * 2 ^ r) (h : OddPartTwentySevenIntermediate r L)
    (P : Sylow 2 (MulAut L)) :
    Nat.card P * Nat.card L ≤ 2 ^ (r.choose 2 + 9 * r + 1736) := by
  obtain ⟨K, hKchar, hK, hQ, hRank⟩ := h.1
  let : K.Characteristic := hKchar
  have hA : Nat.card (MulAut (L ⧸ K)) ≤ (2 : ℕ) ^ 1728 := by
    calc
      _ ≤ Nat.card ((L ⧸ K) → L ⧸ K) := Nat.card_le_card_of_injective
        (fun a : MulAut (L ⧸ K) => (a : (L ⧸ K) → L ⧸ K)) DFunLike.coe_injective
      _ = 216 ^ 216 := by rw [Nat.card_fun, hQ]
      _ ≤ (2 ^ 8) ^ 216 := Nat.pow_le_pow_left (by decide) _
      _ = _ := by rw [← pow_mul]
  have hP := card_sylow_two_mulAut_le_of_characteristic_binary K hK P
  have hL' : Nat.card L ≤ (2 : ℕ) ^ (r + 8) := by
    rw [hL, pow_add, Nat.mul_comm (2 ^ r)]
    exact Nat.mul_le_mul_right _ (by decide : 216 ≤ 2 ^ 8)
  calc
    _ ≤ (2 ^ (r.choose 2 + r * Group.rank (L ⧸ K)) * Nat.card (MulAut (L ⧸ K))) *
          Nat.card L := Nat.mul_le_mul_right _ hP
    _ ≤ (2 ^ (r.choose 2 + 8 * r) * 2 ^ 1728) * 2 ^ (r + 8) := by
      refine Nat.mul_le_mul (Nat.mul_le_mul ?_ hA) hL'
      apply Nat.pow_le_pow_right (by decide)
      rw [mul_comm 8 r]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hRank) _
    _ = _ := by
      rw [← pow_add, ← pow_add]
      have he : r.choose 2 + 8 * r + 1728 + (r + 8) = r.choose 2 + 9 * r + 1736 := by omega
      rw [he]

/-- The fixed cyclic extension count adds one normalized automorphism and
one square digit to the count of each index-two kernel. -/
theorem gWith_odd_part_twenty_seven_index_two_le (r : ℕ) :
    gWith (OddPartTwentySevenIndexTwo r) (432 * 2 ^ r) ≤
      g (2 ^ r) * 2 ^ (3 * r.choose 2 + 21 * r + 2249) := by
  have hcount : gWith (OddPartTwentySevenIndexTwo r) (432 * 2 ^ r) ≤
      gWith (OddPartTwentySevenIntermediate r) (216 * 2 ^ r) * 2 ^ (r.choose 2 + 9 * r + 1736) := by
    apply gWith_by_restricted_kernel_le
    · rintro L L' E e ⟨S⟩
      exact ⟨changeKernel e S⟩
    · intro L hL hP
      let S : Sylow 2 (MulAut L) := Classical.choice inferInstance
      have he : 2 * Nat.card L = 432 * 2 ^ r := by rw [hL, ← mul_assoc]; rfl
      rw [← he]
      exact (gWith_cyclicTwo_fixed_kernel_le L S).trans (card_binary_aut_mul_card_le r L hL hP S)
  calc
    _ ≤ _ := hcount
    _ ≤ (g (2 ^ r) * 2 ^ (2 * r.choose 2 + 12 * r + 513)) * 2 ^ (r.choose 2 + 9 * r + 1736) :=
      Nat.mul_le_mul_right _ (gWith_odd_part_twenty_seven_intermediate_le r)
    _ = _ := by
      rw [mul_assoc, ← pow_add]
      have he : 2 * r.choose 2 + 12 * r + 513 + (r.choose 2 + 9 * r + 1736) =
          3 * r.choose 2 + 21 * r + 2249 := by omega
      rw [he]

end Erdos1160

/-- info: 'Erdos1160.gWith_odd_part_twenty_seven_intermediate_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_odd_part_twenty_seven_intermediate_le

/-- info: 'Erdos1160.gWith_odd_part_twenty_seven_index_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_odd_part_twenty_seven_index_two_le
