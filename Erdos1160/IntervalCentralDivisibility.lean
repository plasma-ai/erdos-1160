module

public import Erdos1160.ForcedInverter
public import Erdos1160.PairedInvolutions
public import Erdos1160.SmallDegreeExclusions

import Erdos1160.ClassSquareCentralizerBound

/-!
# Divisibility from an involution in the center of a Sylow two-subgroup

When a Sylow subgroup of prime order has normalizer of twice its order,
the class product formula supplies consecutive character degrees. The
trace term is an integer square. Divisibility alone can exclude every
pair of degrees without searching the traces.
-/

@[expose] public section

open Subgroup

namespace Erdos1160.CharacterRows

open SeedThirteen SeedFifteen

/-- A centralizer order and consecutive degrees compatible with the class product. -/
def centralDivisibility (n p m : ℕ) : Prop :=
  ∃ c ∈ socleFactoredDivisors n, m ∣ c ∧ c ^ 2 ≤ n ∧
    ∃ d ∈ socleFactoredDivisors n, 2 ≤ d ∧ d + 1 ∣ n ∧ n ∣ p * c ^ 2 * d * (d + 1)

instance (n p m : ℕ) : Decidable (centralDivisibility n p m) := by
  unfold centralDivisibility
  infer_instance

theorem zero_of_central_divisibility {n p a i k d e : ℕ}
    (hp : p.Prime) (hp' : 2 < p) (hn : 2 < n) (h₂ : 2 ∣ n) (he : n = p * a)
    (hna : ¬ p ∣ a) (htest : ForcedInverter n p a 2 d e)
    (hk : n = 2 ^ i * k) (ho : ¬ 2 ∣ k) (hi : 1 < 2 ^ i)
    (hcheck : ¬ centralDivisibility n p (2 ^ i)) :
    gWith (fun G => IsSimpleGroup G) n = 0 := by
  classical
  apply simple_count_zero_of_false hn h₂
  intro G _ _ _ hG hns
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let T : Sylow 2 G := default
  have hT := (sylow_card_index_of_card_eq_prime_pow_mul T (hG.trans hk) ho).1
  obtain ⟨z, hz, hle⟩ := exists_central_involution T (by rwa [hT])
  let P : Sylow p G := default
  obtain ⟨hP, _, hN⟩ := htest.normalizer hn h₂ he hna hG hns P
  obtain ⟨x, hx, hxC, hc⟩ := paired_involutions hp' hns P hP (hN.trans (Nat.mul_comm _ _))
  obtain ⟨hprod, b, v, hb, hd, hd', _, _, _, heq⟩ := hc z hz
  have hs := centralizer_sq_le_of_class_mul_coeff x z (by
    rw [hprod, hxC, Nat.card_zpowers, hx])
  let C := centralizer ({z} : Set G)
  have hdiv : Nat.card C ∣ Nat.card G := C.card_subgroup_dvd_card
  have hpow : 2 ^ i ∣ Nat.card C := hT ▸ card_dvd_of_le hle
  rw [hG] at hs hdiv hd hd' heq
  apply hcheck
  unfold centralDivisibility
  rw [socleFactoredDivisors_eq]
  have hpos : n ≠ 0 := by omega
  refine ⟨_, Nat.mem_divisors.mpr ⟨hdiv, hpos⟩, hpow, hs, b,
    Nat.mem_divisors.mpr ⟨hd, hpos⟩, hb, hd', ?_⟩
  have hv : (n : ℤ) ∣ (p : ℤ) * (Nat.card C : ℤ) ^ 2 * b * (b + 1) :=
    ⟨((b : ℤ) - v) ^ 2, heq.symm⟩
  exact_mod_cast hv

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

private theorem five_34560 : ForcedInverter 34560 5 6912 2 0 0 := by decide +kernel
private theorem three_96000 : ForcedInverter 96000 3 32000 2 0 0 := by decide +kernel

theorem simple_34560_eq_zero : gWith (fun G => IsSimpleGroup G) 34560 = 0 := by
  exact zero_of_central_divisibility (i := 8) (k := 135) (by decide) (by decide)
    (by decide) (by decide) rfl (by decide) five_34560 rfl (by decide) (by decide)
    (by decide +kernel)

theorem simple_96000_eq_zero : gWith (fun G => IsSimpleGroup G) 96000 = 0 := by
  exact zero_of_central_divisibility (i := 8) (k := 375) (by decide) (by decide)
    (by decide) (by decide) rfl (by decide) three_96000 rfl (by decide) (by decide)
    (by decide +kernel)

end Erdos1160.CharacterRows

/-- info: 'Erdos1160.CharacterRows.simple_34560_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.CharacterRows.simple_34560_eq_zero

/-- info: 'Erdos1160.CharacterRows.simple_96000_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.CharacterRows.simple_96000_eq_zero
