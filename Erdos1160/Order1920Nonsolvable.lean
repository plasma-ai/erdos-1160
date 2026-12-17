module

public import Erdos1160.FifteenExtensionReduction
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.FivePointGenerators
import Erdos1160.FiveSylowFrattini
import Erdos1160.FrattiniInvolutiveLiftCount
import Erdos1160.OrderFortyEightNormalThree
import Erdos1160.OrderNinetySixNormalThree
import Erdos1160.RestrictedKernelCount
import Erdos1160.TwoGeneratorSylowDefectCount

/-!
# Nonsolvable groups of order 1920

The Sylow core quotient is alternating or symmetric on five points. The
kernel orders are 32 and 16. The smaller kernel has trivial Sylow five
automorphism group outside the elementary abelian class.
-/

@[expose] public section

open Equiv

namespace Erdos1160

local instance order1920Nonsolvable_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance order1920Nonsolvable_prime_five : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private abbrev ElementarySixteen := Multiplicative (Fin 4 → ZMod 2)

private theorem card_elementarySixteen : Nat.card ElementarySixteen = 16 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  decide

private theorem rank_order_sixteen_le_three_of_not_elementary {N : Type*} [Group N] [Finite N]
    (hN : Nat.card N = 16) (hn : ¬ Nonempty (N ≃* ElementarySixteen)) :
    Group.rank N ≤ 3 := by
  have hP : IsPGroup 2 N := IsPGroup.of_card (n := 4) hN
  have hd := rank_le_of_card_two_pow (a := 4) N hN
  have hne : Group.rank N ≠ 4 := by
    intro hr
    let q := QuotientGroup.mk' (frattini N)
    have hQ : Nat.card (N ⧸ frattini N) = 16 := by
      rw [card_frattini_quotient_two_pow_rank hP, hr]
      decide
    have hq : Function.Bijective q := (Nat.bijective_iff_surjective_and_card q).mpr
      ⟨QuotientGroup.mk'_surjective _, hN.trans hQ.symm⟩
    obtain ⟨e⟩ := frattini_binary_coordinates hP
    rw [hr] at e
    exact hn ⟨(MulEquiv.ofBijective q hq).trans e⟩
  omega

private theorem involutive_actions_order_sixteen_le_of_not_elementary
    (N : FiniteGrp.{0}) (hN : Nat.card N = 16) (hn : ¬ Nonempty (N ≃* ElementarySixteen)) :
    Nat.card {e : MulAut N // (frattiniQuotientMulAut N e) ^ 2 = 1} ≤ 2048 := by
  let d := Group.rank N
  have hd : d ≤ 3 := rank_order_sixteen_le_three_of_not_elementary hN hn
  have h := card_mulAut_frattini_involutive_le N (IsPGroup.of_card (p := 2) (n := 4) hN)
    (n := 4) hN
  refine h.trans ?_
  change 4 * (d + 1) * 2 ^ (d * (4 - d) + d ^ 2 / 2) ≤ 2048
  interval_cases d <;> decide

private theorem sylow_five_actions_le_of_rank {N : Type*} [Group N] [Finite N]
    (hN : IsPGroup 2 N) (R : Sylow 5 (MulAut N)) (hd : Group.rank N ≤ 5) :
    Nat.card R ≤ 8 := by
  exact (card_sylow_five_mulAut_of_isPGroup_two_le hN R).trans (by
    change 2 ^ (3 * (Group.rank N / 4)) ≤ 2 ^ 3
    exact Nat.pow_le_pow_right (by decide) (by omega))

private theorem sylow_five_actions_order_sixteen_le_of_not_elementary
    (N : FiniteGrp.{0}) (hN : Nat.card N = 16) (hn : ¬ Nonempty (N ≃* ElementarySixteen))
    (R : Sylow 5 (MulAut N)) : Nat.card R ≤ 1 := by
  have hd := rank_order_sixteen_le_three_of_not_elementary hN hn
  have he : Group.rank N / 4 = 0 := by omega
  simpa only [he, Nat.mul_zero, pow_zero] using
    card_sylow_five_mulAut_of_isPGroup_two_le (IsPGroup.of_card (n := 4) hN) R

private theorem gWith_order1920_five_point_fixed_kernel_le
    (N : FiniteGrp.{0}) (Q : Type) [Group Q] [Finite Q] {n b A B : ℕ}
    (hN : Nat.card N = 2 ^ n) (hQ : Nat.card Q = 2 ^ b * 15)
    (hgen : ∃ q : Fin 2 → Q, Subgroup.closure (Set.range q) = ⊤ ∧
      orderOf (q 0) = 2 ∧ q 1 ^ 5 = 1)
    (hA : Nat.card {e : MulAut N // (frattiniQuotientMulAut N e) ^ 2 = 1} ≤ A)
    (hB : ∀ R : Sylow 5 (MulAut N), Nat.card R ≤ B) :
    gWith (fun E => Nonempty (GroupExtension N E Q)) (2 ^ n * (2 ^ b * 15)) ≤
      (A * B) * (2 ^ n) ^ (b + 1).choose 2 := by
  obtain ⟨q, hq, h0, hp⟩ := hgen
  have hPN : IsPGroup 2 N := IsPGroup.of_card hN
  have hc : (Nat.card N).Coprime 5 := hN.symm ▸ (by decide : Nat.Coprime 2 5).pow_left n
  let R : Sylow 5 (MulAut N) := default
  let P : Sylow 2 Q := default
  obtain ⟨hP, hindex⟩ := sylow_card_index_of_card_eq_prime_pow_mul P hQ
    (by decide : ¬ 2 ∣ 15)
  have hcop : (Nat.card N).Coprime P.index := by
    rw [hN, hindex]
    exact (by decide : Nat.Coprime 2 15).pow_left _
  have h := gWith_extension_two_generator_le_of_sylow_defects N Q q hq hPN h0 hp hc
    R P.toSubgroup hP hcop
  rw [hN, hQ] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hA (hB R)))

private theorem gWith_order1920_alternating_five_le :
    gWith (ExtensionOfKernelOrder 32 (alternatingGroup (Fin 5))) 1920 ≤ 2448131358720 := by
  let Q := alternatingGroup (Fin 5)
  have hQ : Nat.card Q = 2 ^ 2 * 15 := by
    change Nat.card (alternatingGroup (Fin 5)) = _
    rw [nat_card_alternatingGroup, Nat.card_fin]
    decide
  let P (N E : FiniteGrp.{0}) := Nonempty (GroupExtension N E Q)
  have hfixed (N : FiniteGrp.{0}) (hN : Nat.card N = 32) :
      gWith (P N) 1920 ≤ (98304 * 8) * 32 ^ 3 := by
    have hPN : IsPGroup 2 N := IsPGroup.of_card (n := 5) hN
    have hA := card_mulAut_frattini_involutive_le_of_card N hPN (n := 5) hN
    have hr := rank_le_of_card_two_pow (a := 5) N hN
    exact gWith_order1920_five_point_fixed_kernel_le N Q (n := 5) (b := 2) (A := 98304) (B := 8)
      hN hQ exists_generators_alternating_five_with_order_two_and_fifth_power
      hA (fun R => sylow_five_actions_le_of_rank hPN R hr)
  have h := gWith_by_kernel_le P 32 1920 ((98304 * 8) * 32 ^ 3)
    (fun _ _ _ e ⟨S⟩ => ⟨changeKernel e S⟩) hfixed
  exact h.trans (Nat.mul_le_mul_right _ g_thirty_two_le_ninety_five)

private theorem gWith_order1920_symmetric_five_le :
    gWith (ExtensionOfKernelOrder 16 (Perm (Fin 5))) 1920 ≤ 1168231104512 := by
  let Q := Perm (Fin 5)
  let P (N E : FiniteGrp.{0}) := Nonempty (GroupExtension N E Q)
  let N₀ := FiniteGrp.of ElementarySixteen
  let R (N : FiniteGrp.{0}) := ¬ Nonempty (N ≃* N₀)
  let L (E : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 16 ∧ R N ∧ P N E
  have hQ : Nat.card Q = 2 ^ 3 * 15 := by
    change Nat.card (Perm (Fin 5)) = _
    rw [Nat.card_perm, Nat.card_fin]
    decide
  have hgen := exists_generators_symmetric_five_with_order_two_and_fifth_power
  have hN₀ : Nat.card N₀ = 16 := card_elementarySixteen
  have hPN₀ : IsPGroup 2 N₀ := IsPGroup.of_card (n := 4) hN₀
  have hA₀ := card_mulAut_frattini_involutive_le_of_card N₀ hPN₀ (n := 4) hN₀
  have hr₀ := rank_le_of_card_two_pow (a := 4) N₀ hN₀
  have h₀ : gWith (P N₀) 1920 ≤ (5120 * 8) * 16 ^ 6 :=
    gWith_order1920_five_point_fixed_kernel_le N₀ Q (n := 4) (b := 3) (A := 5120) (B := 8)
      hN₀ hQ hgen hA₀ (fun R' => sylow_five_actions_le_of_rank hPN₀ R' (hr₀.trans (by decide)))
  have hfixed (N : FiniteGrp.{0}) (hN : Nat.card N = 16) (hn : R N) :
      gWith (P N) 1920 ≤ 2048 * 16 ^ 6 :=
    gWith_order1920_five_point_fixed_kernel_le N Q (n := 4) (b := 3) (A := 2048) (B := 1)
      hN hQ hgen (involutive_actions_order_sixteen_le_of_not_elementary N hN hn)
      (sylow_five_actions_order_sixteen_le_of_not_elementary N hN hn)
  have hL : gWith L 1920 ≤ 14 * (2048 * 16 ^ 6) := by
    have h := gWith_by_restricted_kernel_le R P 16 1920 (2048 * 16 ^ 6)
      (fun _ _ _ e ⟨S⟩ => ⟨changeKernel e S⟩) hfixed
    have hg : gWith R 16 ≤ g 16 :=
      Set.ncard_le_ncard (Set.image_mono (fun _ h => h.1)) (classes_finite 16)
    exact h.trans (Nat.mul_le_mul_right _ (hg.trans g_sixteen_le_fourteen))
  have hcover : classesWith (ExtensionOfKernelOrder 16 Q) 1920 ⊆
      classesWith L 1920 ∪ classesWith (P N₀) 1920 := by
    rintro _ ⟨G, ⟨hG, N, hN, ⟨S⟩⟩, rfl⟩
    by_cases h : Nonempty (N ≃* N₀)
    · exact Or.inr ⟨G, ⟨hG, ⟨changeKernel h.some.symm S⟩⟩, rfl⟩
    · exact Or.inl ⟨G, ⟨hG, N, hN, h, ⟨S⟩⟩, rfl⟩
  have h := Set.ncard_le_ncard hcover
    ((classesWith_finite L 1920).union (classesWith_finite (P N₀) 1920))
  exact h.trans ((Set.ncard_union_le _ _).trans (Nat.add_le_add hL h₀))

/-- At most 3,616,362,463,232 classes of groups of order 1920 are nonsolvable. -/
theorem gWith_order1920_nonsolvable_le :
    gWith (fun E => ¬ Group.IsSolvable E) 1920 ≤ 3616362463232 :=
  (gWith_nonsolvable_two_pow_mul_fifteen_le_extension_counts 7).trans
    (Nat.add_le_add gWith_order1920_alternating_five_le gWith_order1920_symmetric_five_le)

end Erdos1160

/-- info: 'Erdos1160.gWith_order1920_nonsolvable_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1920_nonsolvable_le
