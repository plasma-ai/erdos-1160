module

public import Erdos1160.Order1296NormalKernel

import all Erdos1160.OddExtensionFibers
import Erdos1160.OrderEightyOneCount
import Erdos1160.OrderFortyEightNormalThree
import Erdos1160.OrderFourHundredThirtyTwoSharp
import Erdos1160.OrderOneHundredFortyFourSharp
import Erdos1160.OrderOneHundredSixtyTwoSharp
import all Erdos1160.Order1296ExtensionBounds
import Erdos1160.OrderSixHundredFortyEight
import Erdos1160.OrderThreeHundredTwentyFourCubeOneBound
import Erdos1160.PointwiseSix

/-!
# Groups of order 1296
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem order1296_family_le (p r q B C : ℕ) (hp : p.Prime)
    (horder : p ^ r * q = 1296) (hQ : g q ≤ C)
    (hFixed : ∀ Q : FiniteGrp.{0}, Nat.card Q = q →
      gWith (fun G => Nonempty (GroupExtension (ElementaryAbelianCoordinates p r) G Q))
        1296 ≤ B) :
    gWith (HasOrder1296ElementaryKernel p r) 1296 ≤ C * B := by
  let R (G : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = q ∧
    Nonempty (GroupExtension (ElementaryAbelianCoordinates p r) G Q)
  have hsubset : classesWith (HasOrder1296ElementaryKernel p r) 1296 ⊆ classesWith R 1296 := by
    rintro _ ⟨G, ⟨hG, N, hNn, ⟨e⟩⟩, rfl⟩
    let : N.Normal := hNn
    have hN : Nat.card N = p ^ r := (Nat.card_congr e.toEquiv).trans (card_coordinate_group p r)
    have hQcard : Nat.card (G ⧸ N) = q := by
      have h := N.card_mul_index
      rw [hN, N.index_eq_card, hG, ← horder] at h
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) h
    exact ⟨G, ⟨hG, FiniteGrp.of (G ⧸ N), hQcard,
      ⟨changeKernel e.symm (extensionOfQuotient N (MulEquiv.refl _))⟩⟩, rfl⟩
  have hR : gWith R 1296 ≤ g q * B :=
    gWith_by_kernel_le (fun Q G => Nonempty (GroupExtension (ElementaryAbelianCoordinates p r) G Q))
      q 1296 B (fun _ _ _ e H => ⟨changeQuotient e.symm H.some⟩) hFixed
  exact (Set.ncard_le_ncard hsubset (classesWith_finite R 1296)).trans
    (hR.trans (Nat.mul_le_mul_right _ hQ))

/-- There are at most 2,478,391,546,927 isomorphism classes of groups of order 1296. -/
theorem g_order1296_le : g 1296 ≤ 2478391546927 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Fin 8 → FiniteGrp.{0} → Prop :=
    ![HasOrder1296ElementaryKernel 2 1, HasOrder1296ElementaryKernel 2 2,
      HasOrder1296ElementaryKernel 2 3, HasOrder1296ElementaryKernel 2 4,
      HasOrder1296ElementaryKernel 3 1, HasOrder1296ElementaryKernel 3 2,
      HasOrder1296ElementaryKernel 3 3, HasOrder1296ElementaryKernel 3 4]
  let B : Fin 8 → ℕ := ![82042463744, 34956728064, 104509440, 98415,
    7805222208, 91145202048, 1300264648704, 962072674304]
  have hcover : g 1296 ≤ ∑ i : Fin 8, gWith (P i) 1296 := by
    rw [show g 1296 = gWith (fun _ => True) 1296 by simp [g, gWith]]
    apply gWith_le_sum_of_cover
    intro G hG _
    obtain ⟨p, r, hp, hr, hle, hN⟩ := order1296_normal_elementary_kernel G hG
    have hr' : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hp with rfl | rfl
    · rcases hr' with rfl | rfl | rfl | rfl
      · exact ⟨0, hN⟩
      · exact ⟨1, hN⟩
      · exact ⟨2, hN⟩
      · exact ⟨3, hN⟩
    · rcases hr' with rfl | rfl | rfl | rfl
      · exact ⟨4, hN⟩
      · exact ⟨5, hN⟩
      · exact ⟨6, hN⟩
      · exact ⟨7, hN⟩
  have hlocal (i : Fin 8) : gWith (P i) 1296 ≤ B i := by
    fin_cases i
    · apply order1296_family_le 2 1 648 64 _ Nat.prime_two (by decide)
        g_six_hundred_forty_eight_le
      intro Q hQ
      have h := order1296_extension_le_of_sylow_normalization 2 2 1 Q
      rw [hQ] at h
      exact h.trans (by decide +kernel)
    · apply order1296_family_le 2 2 324 186624 _ Nat.prime_two (by decide)
        g_three_hundred_twenty_four_le_187311
      intro Q hQ
      have h := order1296_extension_le_of_sylow_normalization 2 3 2 Q
      rw [hQ] at h
      exact h.trans (by decide +kernel)
    · apply order1296_family_le 2 3 162 108864 _ Nat.prime_two (by decide)
        g_one_hundred_sixty_two_le_960
      intro Q hQ
      have h := order1296_extension_le_of_sylow_normalization 2 3 3 Q
      rw [hQ] at h
      exact h.trans (by decide +kernel)
    · apply order1296_family_le 2 4 81 6561 _ Nat.prime_two (by decide) g_eighty_one_le_15
      intro Q hQ
      have h := order1296_extension_le_of_sylow_normalization 2 3 4 Q
      rw [hQ] at h
      exact h.trans (by decide +kernel)
    · apply order1296_family_le 3 1 432 11664 _ Nat.prime_three (by decide)
        g_four_hundred_thirty_two_le_669172
      intro Q hQ
      have h := order1296_extension_le_of_sylow_normalization 3 3 1 Q
      rw [hQ] at h
      exact h.trans (by decide +kernel)
    · exact order1296_family_le 3 2 144 29288304 _ Nat.prime_three (by decide)
        g_one_hundred_forty_four_le_3112 order1296_extension_ternary_two_le
    · exact order1296_family_le 3 3 48 20639121408 _ Nat.prime_three (by decide)
        g_forty_eight_le_sixty_three order1296_extension_ternary_three_le
    · apply order1296_family_le 3 4 16 68719476736 _ Nat.prime_three (by decide) g_sixteen_le_fourteen
      intro Q hQ
      have h := order1296_extension_le_of_sylow_normalization 3 2 4 Q
      rw [hQ] at h
      exact h.trans (by decide +kernel)
  exact (hcover.trans (sum_le_sum fun i _ => hlocal i)).trans_eq (by decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.g_order1296_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order1296_le
