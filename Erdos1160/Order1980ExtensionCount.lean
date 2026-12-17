module

public import Erdos1160.NormalPrime

import all Erdos1160.DihedralBinaryKernelCount
import Erdos1160.NormalAbelianHallCount
import Erdos1160.Order660Count
import Erdos1160.OrderOneHundredEighty
import all Erdos1160.OrderThreeHundredSixtyNormalPrime

/-!
# Prime normal kernels at order 1980

Restriction to a Sylow subgroup counts the extensions over a kernel of
order three. Coprime complements count the family with a kernel of order eleven.
-/

@[expose] public section

namespace Erdos1160

/-- A normal subgroup of order three or eleven in every nonsolvable group
of order 1980 bounds the nonsolvable count by 99,540. -/
theorem gWith_order1980_nonsolvable_le_of_normal_prime_cover
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 1980 → ¬ Group.IsSolvable G →
      HasNormalPrime 3 G ∨ HasNormalPrime 11 G) :
    gWith (fun G => ¬ Group.IsSolvable G) 1980 ≤ 99540 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hThree : gWith (HasNormalPrime 3) 1980 ≤ 63360 := by
    have h := normal_prime_le_of_fixed_quotient_bound 3 660 96 fun Q hQ => by
      have hRank : Group.rank Q ≤ 5 := by
        obtain ⟨s, hs, hcard⟩ := extend_generators (∅ : Finset Q)
        have hc : (Nat.card Q).primeFactorsList.length = 5 := by rw [hQ]; decide +kernel
        exact (Group.rank_le hs).trans (by simpa [hc] using hcard)
      have hAction : Nat.card (Q →* MulAut (CyclicPrime 3)) ≤ 32 := by
        have ha := card_monoidHom_le_pow_rank (P := Q) (Q := MulAut (CyclicPrime 3))
        rw [cyclicPrime_aut_card] at ha
        exact ha.trans (Nat.pow_le_pow_right (by decide : 0 < 3 - 1) hRank)
      have hext := prime_kernel_extensions_le_of_sylow_restriction 3 220 1 32 Q hQ (by decide) hAction
      rw [hQ] at hext
      exact hext
    exact h.trans (Nat.mul_le_mul_left 96 order660_le)
  have hEleven : gWith (HasNormalPrime 11) 1980 ≤ 36180 :=
    (normal_prime_classes_le 11 180 (by decide)).trans
      (Nat.mul_le_mul_left 180 g_one_hundred_eighty_le)
  let A := classesWith (HasNormalPrime 3) 1980
  let B := classesWith (HasNormalPrime 11) 1980
  have hsub : classesWith (fun G => ¬ Group.IsSolvable G) 1980 ⊆ A ∪ B := by
    rintro _ ⟨G, ⟨hG, hn⟩, rfl⟩
    rcases hcover G hG hn with h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hsub
      ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ _ := Nat.add_le_add hThree hEleven

end Erdos1160

/--
info: 'Erdos1160.gWith_order1980_nonsolvable_le_of_normal_prime_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1980_nonsolvable_le_of_normal_prime_cover
