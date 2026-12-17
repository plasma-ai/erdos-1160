module

public import Erdos1160.OrderOneThousandFiftyThreeCover
import all Erdos1160.FullIndexPrimeSylowCount
import all Erdos1160.OddExtensionFibers
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.OrderEightyOneCount
import Erdos1160.OrderTwentySeven
import Erdos1160.PrimeTimesSmaller
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-!
# Counting the three families at order 1053

A normal subgroup of order thirteen gives a coprime complement of order
eighty-one. The other two families have split presentations, whose
actions are determined by images of minimum generating sets.
-/

@[expose] public section

namespace Erdos1160

private theorem order1053_split_le_of_ranks (N Q : FiniteGrp.{0}) (k r d : ℕ)
    (hN : Nat.card N = k) (hNr : Group.rank N ≤ r) (hQr : Group.rank Q ≤ d) :
    gWith (HasSplitPresentation N Q) 1053 ≤ k ^ (r * d) := by
  let : Finite (MulAut N) := Finite.of_injective
    (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let : Finite (Q →* MulAut N) := Finite.of_injective
    (fun f : Q →* MulAut N => (f : Q → MulAut N)) DFunLike.coe_injective
  apply gWith_split_le_of_representatives N Q 1053 (k ^ (r * d))
  refine ⟨Q →* MulAut N, inferInstance, id, ?_, fun φ => ⟨φ, ⟨MulEquiv.refl _⟩⟩⟩
  have hk : 0 < k := hN ▸ Nat.card_pos
  have hAut := card_mulAut_le_card_pow_rank N
  rw [hN] at hAut
  calc
    _ ≤ Nat.card (MulAut N) ^ Group.rank Q := card_monoidHom_le_card_pow_rank
    _ ≤ Nat.card (MulAut N) ^ d := Nat.pow_le_pow_right Nat.card_pos hQr
    _ ≤ (k ^ Group.rank N) ^ d := Nat.pow_le_pow_left hAut _
    _ ≤ (k ^ r) ^ d := Nat.pow_le_pow_left (Nat.pow_le_pow_right hk hNr) _
    _ = _ := (pow_mul k r d).symm

private theorem order1053_split_eighty_one_le :
    gWith Order1053SplitEightyOne 1053 ≤ g 81 * 81 ^ 4 := by
  let C := FiniteGrp.of (CyclicPrime 13)
  change gWith (fun G => ∃ N : FiniteGrp.{0}, Nat.card N = 81 ∧
    HasSplitPresentation N C G) 1053 ≤ _
  apply gWith_split_le_of_fixed_complement_bound C 81 1053 (81 ^ 4)
  intro N hN
  have hR := rank_le_prime_factor_length N
  rw [hN] at hR
  have hNr : Group.rank N ≤ 4 := hR.trans (by decide +kernel)
  have hCr : Group.rank C ≤ 1 := cyclic_prime_rank_le_one 13
  simpa only [Nat.mul_one] using order1053_split_le_of_ranks N C 81 4 1 hN hNr hCr

private theorem order1053_split_twenty_seven_le :
    gWith Order1053SplitTwentySeven 1053 ≤ g 27 * (g 39 * 27 ^ 6) := by
  have h := gWith_split_le_of_kernel_and_complement_bounds 27 39 1053 (27 ^ 6)
    (fun _ => True) (fun _ _ _ _ => trivial) (by
      intro N Q hN hQ _
      have hNr := rank_le_prime_factor_length N
      have hQr := rank_le_prime_factor_length Q
      rw [hN] at hNr
      rw [hQ] at hQr
      exact order1053_split_le_of_ranks N Q 27 3 2 hN
        (hNr.trans (by decide +kernel)) (hQr.trans (by decide +kernel)))
  change gWith (fun G => ∃ N : FiniteGrp.{0}, Nat.card N = 27 ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = 39 ∧ HasSplitPresentation N Q G) 1053 ≤ _
  simpa only [true_and] using h

/-- The three families give at most 6,457,009,365 isomorphism classes at order 1053. -/
theorem g_one_thousand_fifty_three_le : g 1053 ≤ 6457009365 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let P (i : Fin 3) : FiniteGrp.{0} → Prop :=
    ![HasNormalPrime 13, Order1053SplitEightyOne, Order1053SplitTwentySeven] i
  have hcover (G : FiniteGrp.{0}) (hG : Nat.card G = 1053) : ∃ i, P i G := by
    rcases order1053_three_family_cover G hG with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  have h := gWith_le_sum_of_cover (fun _ => True) P 1053 (fun G hG _ => hcover G hG)
  rw [Fin.sum_univ_three] at h
  change gWith (fun _ => True) 1053 ≤ gWith (HasNormalPrime 13) 1053 +
    gWith Order1053SplitEightyOne 1053 + gWith Order1053SplitTwentySeven 1053 at h
  have h₀ : gWith (HasNormalPrime 13) 1053 ≤ 81 * g 81 :=
    normal_prime_classes_le 13 81 (by decide)
  have hg39 : g 39 ≤ 3 := by
    simpa only [g_prime Nat.prime_three, Nat.mul_one] using
      g_prime_mul_le_of_lt (p := 13) (m := 3) (by decide) (by decide) (by decide)
  calc
    _ = gWith (fun _ => True) 1053 := by simp [g, gWith]
    _ ≤ _ := h
    _ ≤ 81 * g 81 + g 81 * 81 ^ 4 + g 27 * (g 39 * 27 ^ 6) :=
      Nat.add_le_add (Nat.add_le_add h₀ order1053_split_eighty_one_le)
        order1053_split_twenty_seven_le
    _ ≤ 81 * 15 + 15 * 81 ^ 4 + 5 * (3 * 27 ^ 6) :=
      Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul_left _ g_eighty_one_le_15)
          (Nat.mul_le_mul_right _ g_eighty_one_le_15))
        (Nat.mul_le_mul g_twenty_seven_le_five (Nat.mul_le_mul_right _ hg39))
    _ = _ := by decide +kernel

end Erdos1160

/--
info: 'Erdos1160.g_one_thousand_fifty_three_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_one_thousand_fifty_three_le
