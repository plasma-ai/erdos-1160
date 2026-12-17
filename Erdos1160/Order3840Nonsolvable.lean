module

public import Erdos1160.FifteenExtensionReduction
import Erdos1160.BinaryGLPrimePart
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.FivePointGenerators
import Erdos1160.FiveSylowFrattini
import Erdos1160.FrattiniInvolutiveLiftCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.Order1920Nonsolvable
import Erdos1160.OrderSixtyFourRankTwoDeduplicated
import Erdos1160.OrderThirtyTwoRootMerge
import Erdos1160.RestrictedKernelCount
import Erdos1160.SmallPrimeNormalTwo
import Mathlib.Tactic.IntervalCases

/-!
# Nonsolvable groups of order 3840

The Sylow core quotient is alternating or symmetric on five points.
The corresponding binary kernels have orders 64 and 32. At these ranks a
Sylow 5-subgroup of the kernel automorphism group has order at most five.
-/

@[expose] public section

open Equiv

namespace Erdos1160

local instance order3840NonsolvablePrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance order3840NonsolvablePrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private theorem order3840_sylow_five_actions_le {N : Type*} [Group N] [Finite N]
    (hN : IsPGroup 2 N) (hd : Group.rank N ≤ 6) (R : Sylow 5 (MulAut N)) :
    Nat.card R ≤ 5 := by
  have hdiv := card_sylow_mulAut_dvd_gl_prime_part (by decide : 5 ≠ 2) hN R
  have hval : (Higman.glCard (Group.rank N)).factorization 5 ≤ 1 := by
    rw [Higman.factorization_glCard_odd_period (p := 5) (e := 4) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)]
    have hcheck : ∀ i : Fin 2, i.val.factorial.factorization 5 = 0 := by decide +kernel
    rw [hcheck ⟨Group.rank N / 4, by omega⟩, add_zero]
    omega
  exact (Nat.le_of_dvd (by positivity) hdiv).trans
    (Nat.pow_le_pow_right (by decide : 0 < 5) hval)

/-- The alternating quotient contributes at most this many classes at order 3840. -/
theorem gWith_order3840_alternating_five_le :
    gWith (ExtensionOfKernelOrder 64 (alternatingGroup (Fin 5))) 3840 ≤ 2568734040391680 := by
  let Q := alternatingGroup (Fin 5)
  let P (N E : FiniteGrp.{0}) := Nonempty (GroupExtension N E Q)
  have hQ : Nat.card Q = 2 ^ 2 * 15 := by
    change Nat.card (alternatingGroup (Fin 5)) = _
    rw [nat_card_alternatingGroup, Nat.card_fin]
    decide
  have hfixed (N : FiniteGrp.{0}) (hN : Nat.card N = 64) :
      gWith (P N) 3840 ≤ (7340032 * 5) * 64 ^ 3 := by
    have hPN : IsPGroup 2 N := IsPGroup.of_card (n := 6) hN
    have hA := card_mulAut_frattini_involutive_le_of_card N hPN (n := 6) hN
    have hd := rank_le_of_card_two_pow N (a := 6) hN
    exact gWith_order1920_five_point_fixed_kernel_le N Q
      (n := 6) (b := 2) (A := 7340032) (B := 5) hN hQ
      exists_generators_alternating_five_with_order_two_and_fifth_power hA
      (order3840_sylow_five_actions_le hPN hd)
  have h := gWith_by_kernel_le P 64 3840 ((7340032 * 5) * 64 ^ 3)
    (fun _ _ _ e ⟨S⟩ => ⟨changeKernel e S⟩) hfixed
  exact h.trans ((Nat.mul_le_mul_right _ g_sixty_four_le_267).trans_eq (by decide))

/-- The symmetric quotient contributes at most this many classes at order 3840. -/
theorem gWith_order3840_symmetric_five_le :
    gWith (ExtensionOfKernelOrder 32 (Perm (Fin 5))) 3840 ≤ 4591560557592576 := by
  let Q := Perm (Fin 5)
  let P (N E : FiniteGrp.{0}) := Nonempty (GroupExtension N E Q)
  let R (b : Bool) (N : FiniteGrp.{0}) :=
    if b then 4 ≤ Group.rank N else Group.rank N ≤ 3
  let C (b : Bool) : ℕ := if b then (98304 * 5) * 32 ^ 6 else 16384 * 32 ^ 6
  have hQ : Nat.card Q = 2 ^ 3 * 15 := by
    change Nat.card (Perm (Fin 5)) = _
    rw [Nat.card_perm, Nat.card_fin]
    decide
  have hgen := exists_generators_symmetric_five_with_order_two_and_fifth_power
  have hcount (b : Bool) :
      gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 32 ∧ R b N ∧ P N E) 3840 ≤
        gWith (R b) 32 * C b := by
    apply gWith_by_restricted_kernel_le _ P 32 3840 _ (fun _ _ _ e ⟨S⟩ => ⟨changeKernel e S⟩)
    intro N hN hr
    have hPN : IsPGroup 2 N := IsPGroup.of_card (n := 5) hN
    have hd := rank_le_of_card_two_pow N (a := 5) hN
    cases b
    · change Group.rank N ≤ 3 at hr
      have hA : Nat.card {e : MulAut N // frattiniQuotientMulAut N e ^ 2 = 1} ≤ 16384 := by
        refine (card_mulAut_frattini_involutive_le N hPN (n := 5) hN).trans ?_
        generalize Group.rank N = d at hr ⊢
        interval_cases d <;> decide +kernel
      have he : Group.rank N / 4 = 0 := by omega
      have hB (S : Sylow 5 (MulAut N)) : Nat.card S ≤ 1 := by
        simpa only [he, Nat.mul_zero, pow_zero] using
          card_sylow_five_mulAut_of_isPGroup_two_le hPN S
      exact gWith_order1920_five_point_fixed_kernel_le N Q
        (n := 5) (b := 3) (A := 16384) (B := 1) hN hQ hgen hA hB
    · exact gWith_order1920_five_point_fixed_kernel_le N Q
        (n := 5) (b := 3) (A := 98304) (B := 5) hN hQ hgen
        (card_mulAut_frattini_involutive_le_of_card N hPN (n := 5) hN)
        (order3840_sylow_five_actions_le hPN (hd.trans (by decide)))
  have hlow : gWith (R false) 32 ≤ 51 := by
    refine (Set.ncard_le_ncard (Set.image_mono ?_) (classes_finite 32)).trans
      g_thirty_two_le_fifty_one
    intro N hN
    exact hN.1
  have hhigh : gWith (R true) 32 ≤ 7 := g_thirty_two_rank_ge_four_le_seven
  have h := Higman.gWith_le_sum_of_order_cover
    (fun b : Bool => fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 32 ∧ R b N ∧ P N E)
    (P := ExtensionOfKernelOrder 32 Q) (n := 3840) (by
      rintro E _ ⟨N, hN, hP⟩
      by_cases hr : 4 ≤ Group.rank N
      · exact ⟨true, N, hN, hr, hP⟩
      · exact ⟨false, N, hN, by change Group.rank N ≤ 3; omega, hP⟩)
  rw [Fintype.univ_bool, Finset.sum_insert (by decide), Finset.sum_singleton] at h
  exact h.trans ((Nat.add_le_add
    ((hcount true).trans (Nat.mul_le_mul_right _ hhigh))
    ((hcount false).trans (Nat.mul_le_mul_right _ hlow))).trans_eq (by decide))

/-- At most 7,160,294,597,984,256 classes of groups of order 3840 are nonsolvable. -/
theorem gWith_order3840_nonsolvable_le :
    gWith (fun E => ¬ Group.IsSolvable E) 3840 ≤ 7160294597984256 :=
  (gWith_nonsolvable_two_pow_mul_fifteen_le_extension_counts 8).trans
    (Nat.add_le_add gWith_order3840_alternating_five_le gWith_order3840_symmetric_five_le)

end Erdos1160

/-- info: 'Erdos1160.gWith_order3840_nonsolvable_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order3840_nonsolvable_le
