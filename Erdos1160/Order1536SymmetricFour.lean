module

public import Erdos1160.FrattiniInvolutiveLiftCount
public import Erdos1160.OrderSixtyFourCount
public import Erdos1160.TwoThreeFourCoprimeLiftCount

import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.FrattiniSylowThree
import Erdos1160.OrderSixtyFourRankFiveCount
import Erdos1160.RestrictedKernelCount
import all Erdos1160.FrattiniInvolutionLift
import all Erdos1160.OddFifteenActionCover
import all Erdos1160.OrderNinetySixSymmetricFour
import all Erdos1160.OrderOneHundredNinetyTwoSymmetricFour
import all Erdos1160.SymmetricFourCentralExtension

/-!
# Symmetric quotients at order 1536

The square of a lift of the transposition acts by an inner automorphism.
The lift of the three-cycle can be chosen to have cube one, so its action
can be conjugated into a fixed Sylow three-subgroup.
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

/-- A fixed kernel is counted using the actions of the two generators and
the central ambiguity in the square and fourth-power relations. -/
theorem gWith_symmetric_four_fixed_kernel_sixty_four_le {N : Type} [Group N] [Finite N]
    (hN : Nat.card N = 64) {A : ℕ}
    (hA : Nat.card {f : MulAut N // frattiniQuotientMulAut N f ^ 2 = 1} ≤ A) :
    gWith (fun G => Nonempty (GroupExtension N G (Equiv.Perm (Fin 4)))) 1536 ≤
      A * 3 ^ (Group.rank N / 2 + (Group.rank N / 2).factorial.factorization 3) * 64 ^ 2 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Finite (MulAut N) := Finite.of_injective (fun f : MulAut N => (f : N → N))
    DFunLike.coe_injective
  let S : Sylow 3 (MulAut N) := default
  let T := {f : MulAut N // frattiniQuotientMulAut N f ^ 2 = 1}
  let action (i : T × S.toSubgroup) (t : Bool) : MulAut N :=
    if t then i.2.val else i.1.val
  have hN₂ : Nat.card N = 2 ^ 6 := hN
  have hP : IsPGroup 2 N := IsPGroup.of_card hN₂
  have hcover (d : TwoThreeFourLiftData N) (hd : d.InnerAdmissible) :
      ∃ i, ∃ e : MulAut N, ∀ t n, e (d.action t n) = action i t (e n) := by
    obtain ⟨e, he⟩ := exists_conj_mem_sylow_of_pow_eq_one S hd.action_cube
    have hsq : frattiniQuotientMulAut N (MulAut.conj e (d.action false)) ^ 2 = 1 := by
      rw [← map_pow, ← map_pow, hd.square_inner]
      simp only [MulAut.conj_apply, map_mul, map_inv,
        frattiniQuotientMulAut_conj_eq_one hP, mul_one, mul_inv_cancel]
    refine ⟨(⟨_, hsq⟩, ⟨_, he⟩), e, fun t n => ?_⟩
    cases t <;> exact action_intertwines_of_conj rfl n
  have h := gWith_two_three_four_of_coprime_lift_power_le
    (m := 64) (hN ▸ dvd_rfl) (by decide) twoPermutation_sq threePermutation_cube
    two_mul_threePermutation_fourth symmetric_four_two_three_generates action hcover
  have hS := Nat.le_of_dvd (by positivity)
    (card_sylow_three_mulAut_dvd_three_pow_frattini hP S)
  have hZ : Nat.card (Subgroup.center N) ≤ 64 :=
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq hN
  rw [hN, Nat.card_prod] at h
  exact h.trans (Nat.mul_le_mul (Nat.mul_le_mul hA hS) (Nat.pow_le_pow_left hZ 2))

/-- Sum a rank-dependent first-action bound across all order-64 kernel classes. -/
theorem gWith_symmetric_four_kernel_sixty_four_le_sum_rank (B : ℕ → ℕ)
    (hB : ∀ N : FiniteGrp.{0}, Nat.card N = 64 →
      Nat.card {f : MulAut N // frattiniQuotientMulAut N f ^ 2 = 1} ≤ B (Group.rank N)) :
    gWith (ExtensionOfKernelOrder 64 (Equiv.Perm (Fin 4))) 1536 ≤
      ∑ d : Fin 7, orderSixtyFourRankCount d.val *
        (B d.val * 3 ^ (d.val / 2 + (d.val / 2).factorial.factorization 3) * 64 ^ 2) := by
  classical
  let P (N E : FiniteGrp.{0}) := Nonempty (GroupExtension N E (Equiv.Perm (Fin 4)))
  let X := classesWith (ExtensionOfKernelOrder 64 (Equiv.Perm (Fin 4))) 1536
  let Y (d : Fin 7) :=
    classesWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 64 ∧ Group.rank N = d.val ∧ P N E) 1536
  have hcover (x : X) : ∃ d : Fin 7, x.val ∈ Y d := by
    obtain ⟨G, ⟨hG, N, hN, hS⟩, hcls⟩ := x.property
    let d : Fin 7 := ⟨Group.rank N, Nat.lt_succ_of_le (rank_le_of_card_two_pow N (a := 6) hN)⟩
    exact ⟨d, G, ⟨hG, N, hN, rfl, hS⟩, hcls⟩
  let encode (x : X) : Σ d : Fin 7, Y d := ⟨(hcover x).choose, x.val, (hcover x).choose_spec⟩
  have hencode : Function.Injective encode := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun z : Σ d : Fin 7, Y d => z.2.val) h
  let : Finite X := classesWith_finite _ _
  let (d : Fin 7) : Finite (Y d) := classesWith_finite _ _
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card (Σ d : Fin 7, Y d) := Nat.card_le_card_of_injective encode hencode
    _ = ∑ d : Fin 7, Nat.card (Y d) := Nat.card_sigma
    _ ≤ _ := by
      apply sum_le_sum
      intro d _
      apply gWith_by_restricted_kernel_le (fun N => Group.rank N = d.val) P 64 1536
        (B d.val * 3 ^ (d.val / 2 + (d.val / 2).factorial.factorization 3) * 64 ^ 2)
      · rintro N N' E e ⟨S⟩
        exact ⟨changeKernel e S⟩
      · intro N hN hd
        rw [← hd]
        exact gWith_symmetric_four_fixed_kernel_sixty_four_le hN (hB N hN)

/-- Rank-weighted bounds give the stated count of order-1536 extensions. -/
theorem gWith_symmetric_four_kernel_sixty_four_le_of_rank_budget (B : ℕ → ℕ) (C : ℕ)
    (hB : ∀ N : FiniteGrp.{0}, Nat.card N = 64 →
      Nat.card {f : MulAut N // frattiniQuotientMulAut N f ^ 2 = 1} ≤ B (Group.rank N))
    (hC : (∑ d : Fin 7, (![0, 1, 205, 717, 137, 7, 1] : Fin 7 → ℕ) d *
        (B d.val * 3 ^ (d.val / 2 + (d.val / 2).factorial.factorization 3) * 64 ^ 2)) ≤ C) :
    gWith (fun G => ∃ f : G →* Equiv.Perm (Fin 4),
      Function.Surjective f ∧ Nat.card f.ker = 64) 1536 ≤ C := by
  obtain ⟨h2, h3, h4⟩ := order_sixty_four_middle_rank_caps
  let caps : Fin 7 → ℕ := ![0, 1, 205, 717, 137, 7, 1]
  have hD (d : Fin 7) : orderSixtyFourRankCount d.val ≤ caps d := by
    fin_cases d
    · exact order_sixty_four_rank_zero_eq_zero.le
    · exact order_sixty_four_rank_one_le_one
    · exact h2
    · exact h3
    · exact h4
    · exact g_sixty_four_rank_five_le_seven
    · exact order_sixty_four_rank_six_le_one
  have hsub : classesWith (fun G => ∃ f : G →* Equiv.Perm (Fin 4),
      Function.Surjective f ∧ Nat.card f.ker = 64) 1536 ⊆
      classesWith (ExtensionOfKernelOrder 64 (Equiv.Perm (Fin 4))) 1536 := by
    apply Set.image_mono
    rintro G ⟨hG, f, hf, hK⟩
    exact ⟨hG, hK ▸ extensionOfKernelOrder_of_quotient f.ker
      (QuotientGroup.quotientKerEquivOfSurjective f hf)⟩
  calc
    _ ≤ gWith (ExtensionOfKernelOrder 64 (Equiv.Perm (Fin 4))) 1536 :=
      Set.ncard_le_ncard hsub (classesWith_finite _ _)
    _ ≤ ∑ d : Fin 7, orderSixtyFourRankCount d.val *
        (B d.val * 3 ^ (d.val / 2 + (d.val / 2).factorial.factorization 3) * 64 ^ 2) :=
      gWith_symmetric_four_kernel_sixty_four_le_sum_rank B hB
    _ ≤ ∑ d : Fin 7, caps d *
        (B d.val * 3 ^ (d.val / 2 + (d.val / 2).factorial.factorization 3) * 64 ^ 2) :=
      sum_le_sum fun d _ => Nat.mul_le_mul_right _ (hD d)
    _ ≤ C := hC

/-- The groups of order 1536 with an order-64 kernel and symmetric quotient
have at most 11,052,377,964,544 isomorphism classes. -/
theorem gWith_order1536_symmetric_four_le :
    gWith (fun G => ∃ f : G →* Equiv.Perm (Fin 4),
      Function.Surjective f ∧ Nat.card f.ker = 64) 1536 ≤ 11052377964544 := by
  apply gWith_symmetric_four_kernel_sixty_four_le_of_rank_budget
    (fun d => 4 * (d + 1) * 2 ^ (d * (6 - d) + d ^ 2 / 2))
  · intro N hN
    exact card_mulAut_frattini_involutive_le N (IsPGroup.of_card (n := 6) hN) hN
  · decide +kernel

/-- info: 'Erdos1160.gWith_order1536_symmetric_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gWith_order1536_symmetric_four_le

end Erdos1160
