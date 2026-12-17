module

public import Erdos1160.HigmanBound
public import Erdos1160.NormalSolvableHall
public import Erdos1160.OddElementaryRelatorFiberCount
public import Erdos1160.TwoGroupExtremeRanks
import Erdos1160.SylowCore
import OddOrder.FeitThompson
import OddOrder.Isaacs.Ch05_Transfer.Main

/-!
# A pointwise comparison from a normal odd Hall subgroup

If no odd prime divisor of the order divides any of the numbers `2^i - 1` for
`1 ≤ i ≤ a`, Frobenius' theorem supplies a normal odd complement to a Sylow
`2`-subgroup of order `2^a`. When `a ≥ 2`, the odd part is also prime to three.
This improves the cubic term for the odd part from one fifteenth to one thirty-second.
-/

@[expose] public section

namespace Erdos1160

private theorem g_le_of_no_binary_witness {a q : ℕ} (hq : Odd q)
    (hf : ∀ i, 1 ≤ i → i ≤ a → q.Coprime (2 ^ i - 1)) :
    g (2 ^ a * q) ≤ gWith (fun G => Group.IsSolvable G) q * (g (2 ^ a) * q ^ (2 * a)) := by
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 2 ^ a * q} ⊆
      classesWith (HasNormalSolvable q) (2 ^ a * q) := by
    rintro _ ⟨G, hG, rfl⟩
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let P : Sylow 2 G := default
    obtain ⟨N, hN, hcomp⟩ :=
      OddOrder.Isaacs.Ch05.hasNormalPComplement_of_no_prime_dvd_pow_sub_one hG
        hq.not_two_dvd_nat fun {p i} hp hpq hi hia hd =>
          Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpq, hd⟩ (hf i hi hia)
    have hindex := (sylow_card_index_of_card_eq_prime_pow_mul P hG hq.not_two_dvd_nat).2
    have hcardN := (hcomp P).index_eq_card.symm.trans hindex
    exact ⟨G, ⟨hG, N, hN, OddOrder.feitThompson (hcardN ▸ hq), hcardN⟩, rfl⟩
  refine (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans ?_
  rw [Nat.mul_comm (2 ^ a) q]
  exact normal_solvable_hall_classes_le a hq

private theorem odd_solvable_count_le_of_not_three_dvd {k q : ℕ} (hq : Odd q)
    (h₃ : ¬ 3 ∣ q) (hk : q ≤ 2 ^ k) :
    (gWith (fun G => Group.IsSolvable G) q : ℝ) ≤
      (2 : ℝ) ^ ((k : ℝ) ^ 3 / 32 + 3 / 2 * k) := by
  have hrec : OddSolvableExtensionRecurrence := by
    apply oddSolvableExtensionRecurrence_of_fibers
    intro p r Q hp hp2 hr ho hsolv
    exact (oddElementaryRelatorFiberBound p r Q hp hp2 hr ho hsolv).trans
      (oddElementaryRelatorWeight_le_exp ho hp hp2)
  refine (odd_solvable_count_le_envelope hrec q hq).trans ?_
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hv : 0 ≤ Real.logb 2 q := Real.logb_nonneg (by norm_num) (by exact_mod_cast hq.pos)
  have hvk : Real.logb 2 q ≤ k := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast hq.pos), Real.rpow_natCast]
    exact_mod_cast hk
  have hc : 1 / (6 * oddOrderLogFiveLower ^ 2) ≤ (1 / 32 : ℝ) := by
    norm_num [oddOrderLogFiveLower]
  simp only [oddOrderMassEnvelope, oddOrderEnvelope, oddOrderThreeMass, oddOrderOtherMass,
    Nat.factorization_eq_zero_of_not_dvd h₃,
    pow_zero, Nat.div_one,
    Nat.cast_zero, zero_mul, mul_zero, zero_pow (by decide : 3 ≠ 0), zero_div, zero_add, add_zero]
  rw [div_eq_mul_one_div, div_eq_mul_one_div ((k : ℝ) ^ 3)]
  gcongr

private theorem normal_hall_exponent_le {a k : ℕ} (ha : 3 ≤ a) (hk : 12 ≤ k)
    (hm : 16 ≤ a + k) (h : a + 22 ≤ 5 * k) :
    (k : ℝ) ^ 3 / 32 + 3 / 2 * k + ((a : ℝ) ^ 3 / 8 + 3 * a + 2 * a * k) ≤
      higmanExponent (a + k) := by
  let t : ℝ := (a : ℝ) - 3
  let z : ℝ := (k : ℝ) - 12
  have ht : 0 ≤ t := sub_nonneg.mpr (by exact_mod_cast ha)
  have hz : 0 ≤ z := sub_nonneg.mpr (by exact_mod_cast hk)
  have hsum : 0 ≤ t + z - 1 := by
    have hm' : (16 : ℝ) ≤ (a : ℝ) + k := by exact_mod_cast hm
    dsimp [t, z]
    linarith only [hm']
  have htop : 0 ≤ 5 * z + 35 - t := by
    have h' : (a : ℝ) + 22 ≤ 5 * k := by exact_mod_cast h
    dsimp [t, z]
    linarith only [h']
  rw [← sub_nonneg]
  calc
    0 ≤ ((5 * z + 35 - t) * (44 * t ^ 2 + (16 + 28 * z) * t) +
        52 * t * z ^ 2 + 2204 * t * z + 712 * t + 37 * z ^ 3 + 1524 * z ^ 2 +
        9372 * z + 4356 * (t + z - 1)) / 864 := by positivity
    _ = _ := by
      unfold higmanExponent
      dsimp [t, z]
      push_cast
      ring

/-- The comparison for an odd part coprime to every `2^i - 1` with `1 ≤ i ≤ a`,
where `a` is the exponent of two and `k` is the remaining exponent at the cutoff. -/
theorem g_two_pow_mul_odd_le_of_coprime {a k q : ℕ} (hq : Odd q) (hqk : q ≤ 2 ^ k)
    (hf : ∀ i, 1 ≤ i → i ≤ a → q.Coprime (2 ^ i - 1))
    (ha : 3 ≤ a) (hk : 12 ≤ k) (hm : 16 ≤ a + k) (h : a + 22 ≤ 5 * k) :
    g (2 ^ a * q) ≤ g (2 ^ (a + k)) := by
  have h₃ : ¬ 3 ∣ q :=
    Nat.prime_three.coprime_iff_not_dvd.mp (hf 2 (by decide) (by omega)).symm
  have hodd := odd_solvable_count_le_of_not_three_dvd hq h₃ hqk
  have hact : q ^ (2 * a) ≤ 2 ^ (k * (2 * a)) := by
    rw [pow_mul 2 k]
    exact Nat.pow_le_pow_left hqk _
  have htwo := Nat.mul_le_mul (g_two_pow_le_rank_cubic a) hact
  rw [← pow_add] at htwo
  refine (g_le_of_no_binary_witness hq hf).trans ?_
  have hreal : ((gWith (fun G => Group.IsSolvable G) q * (g (2 ^ a) * q ^ (2 * a)) : ℕ) : ℝ) ≤
      g (2 ^ (a + k)) := by
    rw [Nat.cast_mul]
    refine (mul_le_mul hodd (Nat.cast_le.mpr htwo) (Nat.cast_nonneg _) (by positivity)).trans ?_
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_).trans (higman_lower_bound (by omega))
    have hd : ((a ^ 3 / 8 : ℕ) : ℝ) * 8 ≤ (a : ℝ) ^ 3 := by
      exact_mod_cast Nat.div_mul_le_self (a ^ 3) 8
    push_cast
    linarith only [hd, normal_hall_exponent_le ha hk hm h]
  exact_mod_cast hreal

end Erdos1160

/-- info: 'Erdos1160.g_two_pow_mul_odd_le_of_coprime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_two_pow_mul_odd_le_of_coprime
