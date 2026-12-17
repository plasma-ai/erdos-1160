module

public import Erdos1160.MarkedReflection
public import Erdos1160.BinaryTernaryMovingUniform
public import Erdos1160.BinaryTernaryFrattiniLangGenerators
import Erdos1160.FrattiniCoordinates
import Erdos1160.FrattiniFixedPointLifts
import Erdos1160.FrattiniMixedLangOrbitCount
import Erdos1160.InverterKernelCount
import all Erdos1160.BinaryTernaryInverterSplit

/-! # Joint reflection and square counts by fixed and moving dimensions -/

@[expose] public section

namespace Erdos1160

theorem marked_reflection_profile {n : ℕ} {N : Type*} [Group N] [Finite N]
    (hN : Nat.card N = 2 ^ n) (a : MulAut N) (ha : orderOf a = 3) :
    ∃ d j k : ℕ, d + 2 * k = Group.rank N ∧ j ≤ n - Group.rank N ∧ 0 < k ∧
      Nat.card {x : N // a x = x} = 2 ^ j * 2 ^ d ∧
      Nat.card (MarkedReflection a) ≤ binaryFixedSum d * Higman.gaussProduct (2 * k) k *
        ((2 ^ j) ^ d * (2 ^ (n - Group.rank N) / 2 ^ j) ^ k) * 2 ^ j := by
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
  have hune : u ≠ 1 := by
    intro hu
    let x : f.ker := ⟨a, hu⟩
    have hx : orderOf x = 3 := (Subgroup.orderOf_coe x).symm.trans ha
    have hxne : x ≠ 1 := by
      intro he
      simp [he] at hx
    have hd := (isPGroup_ker_frattiniQuotientMulAut N hp).dvd_orderOf hxne
    rw [hx] at hd
    exact (by decide : ¬ 2 ∣ 3) hd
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
  have hQ := card_frattini_quotient_two_pow_rank hp
  have hdiv := (frattini N).card_quotient_dvd_card
  rw [hQ, hN] at hdiv
  have hr := (Nat.pow_dvd_pow_iff_le_right Nat.prime_two.one_lt).mp hdiv
  have hΦ : Nat.card (frattini N) = 2 ^ (n - Group.rank N) := by
    have h := (frattini N).card_eq_card_quotient_mul_card_subgroup
    rw [hN, hQ] at h
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (Group.rank N))
    rw [← h, ← pow_add, Nat.add_sub_of_le hr]
  let d := Module.finrank (ZMod 2) (ternaryFixed α)
  let M := ternaryMoving α
  let m := Module.finrank (ZMod 2) M
  let s := Nat.card {x : frattini N // a (x : N) = (x : N)}
  have hfc : Nat.card {x : Q // u x = x} = Nat.card (ternaryFixed α) := by
    apply Nat.card_congr ((e.toEquiv.trans Multiplicative.toAdd).subtypeEquiv ?_)
    intro x
    rw [mem_ternaryFixed_iff]
    change u x = x ↔ (e (u (e.symm (e x)))).toAdd = (e x).toAdd
    rw [e.symm_apply_apply, Multiplicative.toAdd.injective.eq_iff, e.injective.eq_iff]
  have hfcpow : Nat.card {x : Q // u x = x} = 2 ^ d := by
    rw [hfc, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hprod := card_frattini_fixed_eq_mul hp a ha
  rw [hfcpow] at hprod
  change Nat.card {x : N // a x = x} = s * 2 ^ d at hprod
  have hsplit := (ternaryFixed_finrank_add_moving α hα).trans hdim
  change d + m = Group.rank N at hsplit
  obtain ⟨k, hk, hm⟩ := moving_finrank_eq_two_mul α hα hαne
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
  have hK :
    Nat.card ((Subgroup.centralizer ({a} : Set (MulAut N))).subgroupOf f.ker) ≤ s ^ d * q ^ k := by
    obtain ⟨g, w, hg, hgen⟩ :=
      exists_binary_ternary_frattini_lang_generators_of_moving_finrank hp a ha e hm
    have hc :=
      card_frattini_kernel_centralizer_le_of_fixed_and_lang_orbit_generators a 3 g w hg hgen
    rw [Nat.card_fin, Nat.card_fin] at hc
    exact hc
  have hM := card_binary_inverters_le_gaussProduct (ternaryMovingRotation_cube α hα)
    (ternaryMovingRotation_free α hα) hm
  have hB := (binary_marked_inverters_le α hα).trans (Nat.mul_le_mul_left _ hM)
  have hdim' : d + 2 * k = Group.rank N := by omega
  refine ⟨d, j, k, hdim', hj, hk, hprod.trans (by rw [hs]), ?_⟩
  have h := (card_marked_reflection_le a e).trans
    (Nat.mul_le_mul_right s (Nat.mul_le_mul hB hK))
  simpa only [hs, hq'] using h

end Erdos1160

/-- info: 'Erdos1160.marked_reflection_profile' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.marked_reflection_profile
