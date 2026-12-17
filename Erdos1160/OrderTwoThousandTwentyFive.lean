module

public import Erdos1160.PrimeSquareSylowTransfer

import Erdos1160.CoprimeSylowAutomorphismProduct
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.OrderEightyOne
import Erdos1160.PrimeSquareAutOrder

/-!
# Groups of order 2025

The only possible Sylow-five counts are one and eighty-one.
The first gives a normal Sylow five subgroup, and transfer in the
second gives a normal Sylow three subgroup.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- The two possible normal Sylow subgroups bound the group count by
the order-eighty-one count times the sum of the action weights. -/
theorem g_order2025_le_mul_order81 : g 2025 ≤ 212 * g 81 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let A := classesWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 25 ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = 81 ∧ True ∧ HasSplitPresentation N Q E) 2025
  let B := classesWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 81 ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = 25 ∧ True ∧ HasSplitPresentation N Q E) 2025
  have hcounts (d : ℕ) (hd : d ∣ 81) (he : d ≡ 1 [MOD 5]) : d = 1 ∨ d = 81 := by
    have h : ∀ i : Fin 82, i.val ∣ 81 → i.val ≡ 1 [MOD 5] → i.val = 1 ∨ i.val = 81 := by
      decide +kernel
    exact h ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd he
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 2025} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    rcases split_prime_sq_mul_of_sylow_count_eq_one_or_index (p := 5) (m := 81)
      (by decide) hcounts G hG with ⟨N, Q, hN, hQ, hs⟩ | ⟨N, Q, hN, hQ, hs⟩
    · exact Or.inl ⟨G, ⟨hG, N, hN, Q, hQ, trivial, hs⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, N, hN, Q, hQ, trivial, hs⟩, rfl⟩
  have hA : A.ncard ≤ g 25 * (g 81 * 3 ^ 4) := by
    apply gWith_split_le_of_kernel_and_complement_bounds 25 81 2025 (3 ^ 4) (fun _ => True)
      (fun _ _ _ _ => trivial)
    intro N Q hN hQ _
    let S : Sylow 3 (MulAut N) := default
    exact gWith_split_le_of_sylow_aut N Q 2025 3 4 (IsPGroup.of_card (n := 4) hQ)
      (rank_le_of_card_prime_pow Q Nat.prime_three hQ) S
      (card_sylow_three_mulAut_twenty_five_le hN S) (by decide)
  have hB : B.ncard ≤ g 81 * (g 25 * 5 ^ 2) := by
    apply gWith_split_le_of_kernel_and_complement_bounds 81 25 2025 (5 ^ 2) (fun _ => True)
      (fun _ _ _ _ => trivial)
    intro N Q hN hQ _
    let S : Sylow 5 (MulAut N) := default
    have hS := card_sylow_mulAut_le_prod_linear_of_not_dvd_card
      (by rw [hN]; decide) S
    rw [hN] at hS
    exact gWith_split_le_of_sylow_aut N Q 2025 5 2 (IsPGroup.of_card (n := 2) hQ)
      (rank_le_of_card_prime_pow Q Nat.prime_five hQ) S (hS.trans (by decide +kernel)) (by decide)
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le A B
    _ ≤ g 25 * (g 81 * 3 ^ 4) + g 81 * (g 25 * 5 ^ 2) := Nat.add_le_add hA hB
    _ = _ := by rw [show g 25 = 2 from g_prime_sq Nat.prime_five]; omega

/-- There are at most 97944 isomorphism classes of groups of order 2025. -/
theorem g_order2025_le : g 2025 ≤ 97944 :=
  g_order2025_le_mul_order81.trans (Nat.mul_le_mul_left 212 g_eighty_one_le)

/-- info: 'Erdos1160.g_order2025_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_order2025_le

end Erdos1160
