module

public import Erdos1160.SylowPrimeSuccessorKernel
import Erdos1160.Order1232Normalizer
import Erdos1160.SylowCore

/-!
# Normal prime subgroups in groups of order 3080

The Sylow seven action has degree one, eight, or twenty-two. In degree
eight its kernel has order 55. In degree twenty-two the three-seven-cycle
normalizer restricts the kernel order to 5, 10, or 20.
-/

public section

open Equiv Subgroup

namespace Erdos1160

private theorem normal_prime_of_small_kernel_index {G : FiniteGrp.{0}} (K : Subgroup G) [K.Normal]
    {q t : ℕ} [Fact q.Prime] (hK : Nat.card K = q * t) (ht : 0 < t) (hlt : t < q) :
    HasNormalPrime q G := by
  let T : Sylow q K := default
  have hnot : ¬ q ∣ t := fun hd => (not_le_of_gt hlt) (Nat.le_of_dvd ht hd)
  have hT : Nat.card T = q ∧ T.index = t := by
    simpa only [pow_one] using sylow_card_index_of_card_eq_prime_pow_mul T (a := 1)
      (by simpa only [pow_one] using hK) hnot
  have hsize : Nat.card (Sylow q K) < q :=
    lt_of_le_of_lt (Nat.le_of_dvd ht (hT.2 ▸ T.card_dvd_index)) hlt
  have hmod := card_sylow_modEq_one q K
  change Nat.card (Sylow q K) % q = 1 % q at hmod
  rw [Nat.mod_eq_of_lt hsize, Nat.mod_eq_of_lt (Fact.out : q.Prime).one_lt] at hmod
  let : Subsingleton (Sylow q K) := Finite.card_le_one_iff_subsingleton.mp hmod.le
  let : T.toSubgroup.Characteristic := T.characteristic_of_normal T.normal_of_subsingleton
  exact ⟨T.toSubgroup.map K.subtype, inferInstance, (card_map_of_injective K.subtype_injective).trans hT.1⟩

/-- Every group of order 3080 has a normal subgroup of order seven, eleven, or five. -/
theorem order3080_normal_seven_or_eleven_or_five (G : FiniteGrp.{0}) (hG : Nat.card G = 3080) :
    HasNormalPrime 7 G ∨ HasNormalPrime 11 G ∨ HasNormalPrime 5 G := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 7 G := default
  let X := Sylow 7 G
  let : Fintype X := Fintype.ofFinite X
  let f := MulAction.toPermHom G X
  have hP (Q : Sylow 7 G) : Nat.card Q = 7 ∧ Q.index = 440 := by
    simpa only [pow_one] using sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) hG (by decide : ¬ 7 ∣ 440)
  have hcounts : ∀ d ∈ (440 : ℕ).divisors, d ≡ 1 [MOD 7] → d = 1 ∨ d = 8 ∨ d = 22 := by decide +kernel
  rcases hcounts _ (Nat.mem_divisors.mpr ⟨(hP P).2 ▸ P.card_dvd_index, by decide⟩)
      (card_sylow_modEq_one 7 G) with h | h8 | h22
  · let : Subsingleton (Sylow 7 G) := Finite.card_le_one_iff_subsingleton.mp h.le
    exact Or.inl ⟨P, P.normal_of_subsingleton, (hP P).1⟩
  · have hX : Fintype.card X = 8 := Nat.card_eq_fintype_card.symm.trans h8
    obtain ⟨hkd, hnot, him⟩ := sylow_prime_action_kernel_divisors P (fun Q => (hP Q).1)
      h8 (by decide) (a := 385) (b := 42) (by rw [hG]) (fun s hs _ =>
        card_normalizer_prime_perm_succ_dvd Nat.prime_seven hX (zpowers s) ((Nat.card_zpowers s).trans hs))
    have hnum : ∀ k ∈ (385 : ℕ).divisors, ¬ 7 ∣ k → 385 / k ∣ 42 → k = 55 := by decide +kernel
    exact Or.inr (Or.inl (normal_prime_of_small_kernel_index f.ker (q := 11) (t := 5)
      (hnum _ hkd hnot him) (by decide) (by decide)))
  · have hX : Fintype.card X = 22 := Nat.card_eq_fintype_card.symm.trans h22
    obtain ⟨hkd, hnot, him⟩ := sylow_prime_action_kernel_divisors P (fun Q => (hP Q).1)
      h22 (by decide) (a := 140) (b := 12348) (by rw [hG]) (fun s hs hfix =>
        card_normalizer_three_seven_cycles_dvd hX (zpowers s) s rfl hs
          (support_card_twenty_one_of_card_fixedPoints_one hX s hfix))
    have hnum : ∀ k ∈ (140 : ℕ).divisors, ¬ 7 ∣ k → 140 / k ∣ 12348 → k = 5 ∨ k = 10 ∨ k = 20 := by
      decide +kernel
    right
    right
    rcases hnum _ hkd hnot him with h | h | h
    · exact normal_prime_of_small_kernel_index f.ker (t := 1) h (by decide) (by decide)
    · exact normal_prime_of_small_kernel_index f.ker (t := 2) h (by decide) (by decide)
    · exact normal_prime_of_small_kernel_index f.ker (t := 4) h (by decide) (by decide)

end Erdos1160

/--
info: 'Erdos1160.order3080_normal_seven_or_eleven_or_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order3080_normal_seven_or_eleven_or_five
