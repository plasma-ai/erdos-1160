module

public import Erdos1160.OddTwentyOneBinaryExtension
public import Erdos1160.OddTwentyOneCoreQuotientCover
public import Erdos1160.OddTwentyOneSolvableTowerBudget
public import Erdos1160.SolvableOddTwentyOneTower

import Erdos1160.BinaryCharacteristicAutomorphism
import Erdos1160.CyclicTwoExtensionCount
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.RestrictedKernelCount
import Mathlib.Tactic.Ring

/-!
# Counting solvable binary core towers at odd part twenty-one
-/

@[expose] public section

namespace Erdos1160

local instance oddTwentyOneSolvableTowerCountPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem card_sylow_two_aut_mul_card_of_solvable_odd_twenty_one_core_layer
    {r u : ℕ} (L : FiniteGrp.{0}) (hL : Nat.card L = 2 ^ (r + u) * 21)
    (hc : OddTwentyOneSolvableCoreLayer r u L) (P : Sylow 2 (MulAut L)) :
    Nat.card P * Nat.card L ≤ 2 ^ (r.choose 2 + (u + 3) * r + (u + 5) * (u + 3)) := by
  obtain ⟨K, hKchar, hK, hQ, _, _, _⟩ := hc
  let : K.Characteristic := hKchar
  have hRank := rank_le_binary_exponent_add_two_of_odd_twenty_one hQ
  have hQ' : Nat.card (L ⧸ K) ≤ (2 : ℕ) ^ (u + 5) := by
    rw [hQ, pow_add]
    exact Nat.mul_le_mul_left _ (by decide)
  have hA : Nat.card (MulAut (L ⧸ K)) ≤ (2 : ℕ) ^ ((u + 5) * (u + 2)) := by
    calc
      _ ≤ Nat.card (L ⧸ K) ^ Group.rank (L ⧸ K) := card_mulAut_le_card_pow_rank _
      _ ≤ (2 ^ (u + 5)) ^ Group.rank (L ⧸ K) := Nat.pow_le_pow_left hQ' _
      _ ≤ (2 ^ (u + 5)) ^ (u + 2) := Nat.pow_le_pow_right (Nat.two_pow_pos _) hRank
      _ = _ := by rw [pow_mul]
  have hL' : Nat.card L ≤ (2 : ℕ) ^ (r + u + 5) := by
    rw [hL, pow_add (2 : ℕ) (r + u) 5]
    exact Nat.mul_le_mul_left _ (by decide)
  calc
    _ ≤ (2 ^ (r.choose 2 + r * Group.rank (L ⧸ K)) * Nat.card (MulAut (L ⧸ K))) *
          Nat.card L := Nat.mul_le_mul_right _ (card_sylow_two_mulAut_le_of_characteristic_binary K hK P)
    _ ≤ (2 ^ (r.choose 2 + r * (u + 2)) * 2 ^ ((u + 5) * (u + 2))) *
          2 ^ (r + u + 5) := by
        refine Nat.mul_le_mul (Nat.mul_le_mul ?_ hA) hL'
        apply Nat.pow_le_pow_right (by decide)
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hRank) _
    _ = _ := by
        rw [← pow_add, ← pow_add]
        congr 1
        ring

private theorem gWith_solvable_odd_twenty_one_tower_succ_le (r u : ℕ) :
    gWith (OddTwentyOneSolvableCoreTower r (u + 1)) (2 ^ (r + (u + 1)) * 21) ≤
      gWith (OddTwentyOneSolvableCoreTower r u) (2 ^ (r + u) * 21) *
        2 ^ (r.choose 2 + (u + 3) * r + (u + 5) * (u + 3)) := by
  let n := 2 ^ (r + (u + 1)) * 21
  let k := 2 ^ (r + u) * 21
  let R := OddTwentyOneSolvableCoreTower r u
  let P (L E : FiniteGrp.{0}) := Nonempty (GroupExtension L E (CyclicPrime 2))
  have hsub : gWith (OddTwentyOneSolvableCoreTower r (u + 1)) n ≤
      gWith (fun E => ∃ L : FiniteGrp.{0}, Nat.card L = k ∧ R L ∧ P L E) n := by
    apply Set.ncard_le_ncard _ (classesWith_finite _ _)
    apply Set.image_mono
    rintro E ⟨hE, h⟩
    exact ⟨hE, h.2⟩
  apply hsub.trans
  apply gWith_by_restricted_kernel_le
  · rintro L L' E e ⟨S⟩
    exact ⟨changeKernel e S⟩
  · intro L hL hR
    let I : Sylow 2 (MulAut L) := Classical.choice inferInstance
    have horder : 2 * Nat.card L = n := by
      rw [hL]
      dsimp only [n, k]
      rw [← Nat.add_assoc, pow_succ]
      ac_rfl
    rw [← horder]
    exact (gWith_cyclicTwo_fixed_kernel_le L I).trans
      (card_sylow_two_aut_mul_card_of_solvable_odd_twenty_one_core_layer L hL hR.coreLayer I)

private theorem gWith_solvable_odd_twenty_one_tower_zero_le (r : ℕ) :
    gWith (OddTwentyOneSolvableCoreTower r 0) (2 ^ r * 21) ≤
      g (2 ^ r) * 2 ^ (4 * r + 5) := by
  have hsub : gWith (OddTwentyOneSolvableCoreTower r 0) (2 ^ r * 21) ≤
      gWith (OddTwentyOneBinaryExtension r) (2 ^ r * 21) := by
    apply Set.ncard_le_ncard _ (classesWith_finite _ _)
    apply Set.image_mono
    rintro E ⟨hE, h⟩
    obtain ⟨K, hKchar, hK, hQ, _, _, _⟩ := h.coreLayer
    let : K.Characteristic := hKchar
    exact ⟨hE, FiniteGrp.of (E ⧸ K), hQ, hK ▸
      extensionOfKernelOrder_of_quotient K (MulEquiv.refl (E ⧸ K))⟩
  exact hsub.trans (gWith_oddTwentyOneBinaryExtension_le r)

/-- The three solvable quotient levels are counted by a Hall action
followed by at most two cyclic extension counts. -/
theorem gWith_solvable_odd_twenty_one_tower_le (r u : ℕ) (hu : u ≤ 2) :
    gWith (OddTwentyOneSolvableCoreTower r u) (2 ^ (r + u) * 21) ≤
      g (2 ^ r) * 2 ^ oddTwentyOneSolvableTowerWeight r u := by
  have hzero := gWith_solvable_odd_twenty_one_tower_zero_le r
  have hone : gWith (OddTwentyOneSolvableCoreTower r 1) (2 ^ (r + 1) * 21) ≤
      g (2 ^ r) * 2 ^ oddTwentyOneSolvableTowerWeight r 1 := by
    have h := gWith_solvable_odd_twenty_one_tower_succ_le r 0
    rw [Nat.add_zero r] at h
    apply h.trans
    apply (Nat.mul_le_mul_right _ hzero).trans
    rw [mul_assoc, ← pow_add]
    have he : 4 * r + 5 + (r.choose 2 + (0 + 3) * r + (0 + 5) * (0 + 3)) =
        oddTwentyOneSolvableTowerWeight r 1 := by
      change 4 * r + 5 + (r.choose 2 + 3 * r + 15) = r.choose 2 + 7 * r + 20
      omega
    rw [he]
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl
  · exact hzero
  · exact hone
  · apply (gWith_solvable_odd_twenty_one_tower_succ_le r 1).trans
    apply (Nat.mul_le_mul_right _ hone).trans
    rw [mul_assoc, ← pow_add]
    have he : oddTwentyOneSolvableTowerWeight r 1 +
        (r.choose 2 + (1 + 3) * r + (1 + 5) * (1 + 3)) =
        oddTwentyOneSolvableTowerWeight r 2 := by
      change r.choose 2 + 7 * r + 20 + (r.choose 2 + 4 * r + 24) =
        2 * r.choose 2 + 11 * r + 44
      omega
    rw [he]

end Erdos1160

/-- info: 'Erdos1160.gWith_solvable_odd_twenty_one_tower_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_solvable_odd_twenty_one_tower_le
