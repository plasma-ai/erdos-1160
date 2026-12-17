module

public import Erdos1160.Order3072RankFiveDihedral
public import Erdos1160.BinaryTernaryFrattiniLangGenerators
import Erdos1160.BinaryInvolutionSum
import Erdos1160.BinaryTernaryMovingSix
import Erdos1160.FrattiniImageSylowThree
import Erdos1160.FrattiniMixedLangOrbitCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.OrderFiveHundredTwelveRankTwo
import Erdos1160.Order512RankThreeVerifiedCount
import Erdos1160.Order512RankFourCount
import Erdos1160.Order1536NormalThreeWeighted
import Erdos1160.Order512CentralFrattiniWeighted
import Erdos1160.Order512RankSixNoncentralBudget
import Erdos1160.RestrictedKernelCount
import all Erdos1160.BinaryTernaryInverterSplit
import all Erdos1160.BinaryTernaryMovingDimensions
import all Erdos1160.OrderSixtyFourFrattiniInverters
import all Erdos1160.Order1536NoncentralFrattiniReduction
import all Erdos1160.Order3072RankFiveDihedral

import all Erdos1160.Order3072DihedralLangCount
public import Erdos1160.Order6144DihedralLangCount
import all Erdos1160.Order6144DihedralLangCount

@[expose] public section

namespace Erdos1160

private def movingInverterCap4096 (k : ℕ) : ℕ :=
  if k ≤ 5 then movingInverterCap1024 k else Higman.gaussProduct 12 6

private theorem card_moving_inverters_le4096
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (a : V ≃ₗ[ZMod 2] V) (ha : a ^ 3 = 1) (hfree : ∀ x, a x = x → x = 0)
    (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 6) (hm : Module.finrank (ZMod 2) V = 2 * k) :
    Nat.card (BinaryInverters a) ≤ movingInverterCap4096 k := by
  by_cases h : k ≤ 5
  · rw [movingInverterCap4096, ite_eq_left h]
    exact card_moving_inverters_le1024 a ha hfree k hk h hm
  have he : k = 6 := by omega
  subst k
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  have hc := (card_binary_inverters_le_moved_subspaces ha hfree (by decide : 0 < 6) hm).trans
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
  rw [Higman.card_dimSubspace_eq_gaussCard, ← Higman.gaussProduct_eq_gaussCard, hm] at hc
  exact hc

private theorem moving_finrank_eq_two_mul_of_rank_le_twelve
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (a : V ≃ₗ[ZMod 2] V) (ha : a ^ 3 = 1) (hne : a ≠ 1)
    (hV : Module.finrank (ZMod 2) V ≤ 12) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 6 ∧ Module.finrank (ZMod 2) (ternaryMoving a) = 2 * k := by
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  let M := ternaryMoving a
  let m := Module.finrank (ZMod 2) M
  let : Module.Finite (ZMod 2) M := Module.Finite.of_finite
  have hmod := binary_card_mod_three_of_fixed_free (ternaryMovingRotation a ha)
    (ternaryMovingRotation_cube a ha) (ternaryMovingRotation_free a ha)
  change Nat.card M % 3 = 1 at hmod
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod] at hmod
  have hm0 : m ≠ 0 := by
    intro hm
    have hM : M = ⊥ := Submodule.finrank_eq_zero.mp hm
    have hF : ternaryFixed a = ⊤ := by
      simpa only [show ternaryMoving a = ⊥ from hM, sup_bot_eq] using
        (ternaryFixed_isCompl_moving a ha).sup_eq_top
    apply hne
    apply LinearEquiv.ext
    intro x
    exact (mem_ternaryFixed_iff a x).mp (hF.symm ▸ Submodule.mem_top)
  have hm11 := (Submodule.finrank_le M).trans hV
  change m ≤ 12 at hm11
  change 2 ^ m % 3 = 1 at hmod
  have harith : ∀ i : Fin 13, 2 ^ i.val % 3 = 1 → i.val ≠ 0 →
      ∃ k : Fin 7, 1 ≤ k.val ∧ i.val = 2 * k.val := by decide +kernel
  obtain ⟨k, hk, hmk⟩ := harith ⟨m, by omega⟩ hmod hm0
  exact ⟨k.val, hk, by omega, hmk⟩

private theorem card_binary_joint_inverters_le_twelve {n : ℕ} {N : Type*} [Group N] [Finite N]
    (hN : Nat.card N = 2 ^ n) (hn : n ≤ 12) (F : ℕ) (B : ℕ → ℕ)
    (hnum : ∀ r d j k : ℕ, r ≤ n → 1 ≤ k → k ≤ 6 → d + 2 * k = r →
      j ≤ n - r → 2 ^ j * 2 ^ d ≤ F →
      (binaryInvolutionSum d * movingInverterCap4096 k) *
        ((2 ^ j) ^ d * (2 ^ (n - r) / 2 ^ j) ^ k) * (2 ^ j * 2 ^ d) ≤ B r)
    (a : MulAut N) (ha : orderOf a = 3) (hF : Nat.card {x : N // a x = x} ≤ F) :
    Nat.card {b : MulAut N // (frattiniQuotientMulAut N b) ^ 2 = 1 ∧
      b * a = a⁻¹ * b} * Nat.card {x : N // a x = x} ≤ B (Group.rank N) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Q := N ⧸ frattini N
  let V := Fin (Group.rank N) → ZMod 2
  let f := frattiniQuotientMulAut N
  let u := f a
  let : Finite (MulAut N) :=
    Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let : Finite (MulAut Q) :=
    Finite.of_injective (fun e : MulAut Q => (e : Q → Q)) DFunLike.coe_injective
  have hp := IsPGroup.of_card (p := 2) (n := n) hN
  have hune : u ≠ 1 := frattini_order_three_ne_one hp a ha
  obtain ⟨e⟩ := frattini_binary_coordinates hp
  let A := MulAut.congr e u
  let α := binaryMulAutLinearEquiv V A
  have hα : α ^ 3 = 1 := by
    have hpow : a ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq ha)
    change (binaryMulAutLinearEquiv V (MulAut.congr e (f a))) ^ 3 = 1
    rw [← map_pow, ← map_pow, ← map_pow, hpow, map_one, map_one, map_one]
  have hαne : α ≠ 1 := by
    intro h
    apply hune
    have hA : A = 1 := (binaryMulAutLinearEquiv V).injective
      (h.trans (map_one (binaryMulAutLinearEquiv V)).symm)
    exact (MulAut.congr e).injective (hA.trans (map_one (MulAut.congr e)).symm)
  have hdim : Module.finrank (ZMod 2) V = Group.rank N := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  obtain ⟨hr, hΦ⟩ := card_frattini_of_two_pow_card (n := n) hN
  let d := Module.finrank (ZMod 2) (ternaryFixed α)
  let M := ternaryMoving α
  let m := Module.finrank (ZMod 2) M
  let s := Nat.card {x : frattini N // a (x : N) = (x : N)}
  have hfc := card_binary_frattini_fixed_eq a e
  change Nat.card {x : Q // u x = x} = Nat.card (ternaryFixed α) at hfc
  have hfcpow : Nat.card {x : Q // u x = x} = 2 ^ d := by
    rw [hfc, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hprod := card_frattini_fixed_eq_mul hp a ha
  rw [hfcpow] at hprod
  change Nat.card {x : N // a x = x} = s * 2 ^ d at hprod
  have hsplit := (ternaryFixed_finrank_add_moving α hα).trans hdim
  change d + m = Group.rank N at hsplit
  obtain ⟨k, hk, hk', hm⟩ := moving_finrank_eq_two_mul_of_rank_le_twelve α hα hαne (hdim.trans_le (hr.trans hn))
  change m = 2 * k at hm
  let J := (frattiniSubgroupAut N a).toMonoidHom.eqLocus (MonoidHom.id (frattini N))
  have hs' : Nat.card {x : frattini N // frattiniSubgroupAut N a x = x} = s := by
    apply Nat.card_congr (Equiv.subtypeEquivRight ?_)
    intro x
    exact ⟨congrArg Subtype.val, fun he => Subtype.ext he⟩
  have hsdvd : s ∣ 2 ^ (n - Group.rank N) := by
    have h := Subgroup.card_subgroup_dvd_card J
    change Nat.card {x : frattini N // frattiniSubgroupAut N a x = x} ∣ Nat.card (frattini N) at h
    rwa [hs', hΦ] at h
  obtain ⟨j, hj, hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hsdvd
  let q := Nat.card (Set.range (automorphismDisplacement (frattiniSubgroupAut N a)))
  have hq : q * s = 2 ^ (n - Group.rank N) := by
    have h := card_automorphismDisplacement_range_mul_fixed (frattiniSubgroupAut N a)
    rw [hs', hΦ] at h
    exact h
  have hq' : q = 2 ^ (n - Group.rank N) / 2 ^ j := by
    rw [← hq, hs, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have hK : Nat.card ((Subgroup.centralizer ({a} : Set (MulAut N))).subgroupOf f.ker) ≤ s ^ d * q ^ k := by
    obtain ⟨g, w, hg, hgen⟩ := exists_binary_ternary_frattini_lang_generators_of_moving_finrank hp a ha e hm
    have hc := card_frattini_kernel_centralizer_le_of_fixed_and_lang_orbit_generators a 3 g w hg hgen
    rw [Nat.card_fin, Nat.card_fin] at hc
    exact hc
  have hInv :
      Nat.card {b : MulAut Q // b ^ 2 = 1 ∧ b * u = u⁻¹ * b} = Nat.card (BinaryInverters α) := by
    rw [← card_binary_mulAut_inverters_eq A]
    apply Nat.card_congr ((MulAut.congr e).toEquiv.subtypeEquiv ?_)
    intro b
    change (b ^ 2 = 1 ∧ b * u = u⁻¹ * b) ↔
      (MulAut.congr e b ^ 2 = 1 ∧ MulAut.congr e b * MulAut.congr e u =
        (MulAut.congr e u)⁻¹ * MulAut.congr e b)
    simp only [← map_pow, ← map_one (MulAut.congr e), ← map_inv, ← map_mul,
      (MulAut.congr e).injective.eq_iff]
  have hb := card_inverters_le_of_hom f a
  rw [hInv] at hb
  let ρ := ternaryMovingRotation α hα
  have hM := card_moving_inverters_le4096 ρ (ternaryMovingRotation_cube α hα)
    (ternaryMovingRotation_free α hα) k hk hk' hm
  have hB := (card_binary_inverters_le_involutionSum_mul_moving α hα).trans
    (Nat.mul_le_mul_left _ hM)
  change Nat.card (BinaryInverters α) ≤ binaryInvolutionSum d * movingInverterCap4096 k at hB
  have hF' : 2 ^ j * 2 ^ d ≤ F := by rwa [hprod, hs] at hF
  have hdim' : d + 2 * k = Group.rank N := by omega
  have hbound := hnum (Group.rank N) d j k hr hk hk' hdim' hj hF'
  refine (Nat.mul_le_mul_right _ (hb.trans (Nat.mul_le_mul hB hK))).trans ?_
  rw [hprod, hs, hq']
  exact hbound

end Erdos1160
