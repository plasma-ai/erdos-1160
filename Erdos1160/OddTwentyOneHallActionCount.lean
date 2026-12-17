module

public import Erdos1160.CyclicNormalizerActionCount
public import Erdos1160.OddTwentyOneHall

import Mathlib.Data.Int.GCD
import Mathlib.GroupTheory.Complement

/-!
# Actions of a group of order twenty-one on a binary group
-/

@[expose] public section

namespace Erdos1160

/-- The Sylow seven and Sylow three generators of a group of order twenty-one
satisfy the cyclic normalizer relation used to count actions. -/
theorem card_actions_binary_of_card_twenty_one_le
    {H N : Type*} [Group H] [Finite H] [Group N] [Finite N] {r : ℕ}
    (hH : Nat.card H = 21) (hN : Nat.card N = 2 ^ r) :
    Nat.card (H →* MulAut N) ≤ 2 ^ (r * Group.rank N + 2 * r) := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 7 H := default
  let Q : Sylow 3 H := default
  have hP : Nat.card P = 7 := by
    simpa only [pow_one] using
      (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 3) hH (by decide)).1
  have hQ : Nat.card Q = 3 := by
    simpa only [pow_one] using
      (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 7) hH (by decide)).1
  obtain ⟨j, hj, hcount⟩ := card_sylow_seven_eq_eight_pow_of_card_two_pow_mul_twenty_one
    (G := H) (u := 0) (by simpa only [pow_zero, one_mul] using hH)
  have hj₀ : j = 0 := by omega
  have hone : Nat.card (Sylow 7 H) = 1 := by simpa only [hj₀, pow_zero] using hcount
  let : Subsingleton (Sylow 7 H) := Finite.card_le_one_iff_subsingleton.mp hone.le
  let : P.toSubgroup.Normal := P.normal_of_subsingleton
  have hPQ : P.toSubgroup ⊔ Q.toSubgroup = ⊤ :=
    (Subgroup.isComplement'_of_coprime (H := P.toSubgroup) (K := Q.toSubgroup)
      (by rw [hP, hQ, hH]) (by rw [hP, hQ]; decide)).sup_eq_top
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := P) 7 (by rw [hP])
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := Q) 3 (by rw [hQ])
  have hx' : orderOf (x : H) = 7 := (Subgroup.orderOf_coe x).trans hx
  have hy' : orderOf (y : H) = 3 := (Subgroup.orderOf_coe y).trans hy
  have hxP : Subgroup.zpowers (x : H) = P.toSubgroup :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr x.property)
      (by rw [Nat.card_zpowers, hx', hP])
  have hyQ : Subgroup.zpowers (y : H) = Q.toSubgroup :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr y.property)
      (by rw [Nat.card_zpowers, hy', hQ])
  have hgen : Subgroup.closure ({(x : H), (y : H)} : Set H) = ⊤ := by
    apply top_unique
    rw [← hPQ]
    exact sup_le (hxP.ge.trans (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))))
      (hyQ.ge.trans (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))))
  have hconj : (y : H) * (x : H) * (y : H)⁻¹ ∈ Subgroup.zpowers (x : H) := by
    rw [hxP]
    have hyn : (y : H) ∈ Subgroup.normalizer (P.toSubgroup : Set H) := by
      rw [P.toSubgroup.normalizer_eq_top]
      exact Subgroup.mem_top _
    exact (Subgroup.mem_normalizer_iff.mp hyn (x : H)).mp x.property
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp
    ((isOfFinOrder_of_finite (x : H)).mem_powers_iff_mem_zpowers.mpr hconj)
  have hnot : ¬ 7 ∣ k := by
    intro hd
    have hpow : (x : H) ^ k = 1 := by
      apply orderOf_dvd_iff_pow_eq_one.mp
      rwa [hx']
    have he := mul_inv_eq_iff_eq_mul.mp (hk.symm.trans hpow)
    have hx₁ : (x : H) = 1 :=
      mul_left_cancel (he.trans ((one_mul (y : H)).trans (mul_one (y : H)).symm))
    rw [hx₁, orderOf_one] at hx'
    omega
  have hcop : k.Coprime 7 := (Nat.prime_seven.coprime_iff_not_dvd.mpr hnot).symm
  obtain ⟨l, _, hl⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop (by decide : 1 < 7)
  have hkl : k * l = 1 + 7 * (k * l / 7) := by
    simpa only [hl] using (Nat.mod_add_div (k * l) 7).symm
  have hxpow : (x : H) ^ 7 = 1 :=
    Eq.mp (congrArg (fun n : ℕ => (x : H) ^ n = 1) hx') (pow_orderOf_eq_one (x : H))
  exact card_actions_binary_of_cyclic_normalizer_le (p := 7) (by decide) (x : H) (y : H)
    hxpow hk.symm hkl hgen hN

end Erdos1160

/-- info: 'Erdos1160.card_actions_binary_of_card_twenty_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_actions_binary_of_card_twenty_one_le
