module

public import Erdos1160.DihedralBinaryKernelCount
public import Erdos1160.NormalPrime
public import Erdos1160.SmallValues
import Mathlib.GroupTheory.Nilpotent

/-!
# A coarse upper bound for the number of 2-groups

Every nontrivial 2-group has a normal subgroup of index two. The quotient
extension is described by a conjugation automorphism of that subgroup and
one element of the subgroup. Counting these data bounds the growth of
the group count at each successive exponent.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- Going up one exponent costs at most one automorphism and one element per kernel. -/
theorem g_two_pow_succ_le (a : ℕ) :
    g (2 ^ (a + 1)) ≤ g (2 ^ a) * 2 ^ (a * (a + 1)) := by
  have hcyc : Nat.card (CyclicPrime 2) = 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have horders : {G : FiniteGrp.{0} | Nat.card G = 2 ^ a * 2} =
      {G : FiniteGrp.{0} | Nat.card G = 2 ^ a * 2 ∧
        ExtensionOfKernelOrder (2 ^ a) (CyclicPrime 2) G} := by
    ext G
    change Nat.card G = 2 ^ a * 2 ↔
      Nat.card G = 2 ^ a * 2 ∧ ExtensionOfKernelOrder (2 ^ a) (CyclicPrime 2) G
    refine ⟨fun hG => ⟨hG, ?_⟩, And.left⟩
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hG' : Nat.card G = 2 ^ (a + 1) := by simpa only [pow_succ] using hG
    let : Group.IsNilpotent G := (IsPGroup.of_card hG').isNilpotent
    have hdvd : 2 ∣ Nat.card G := ⟨2 ^ a, hG.trans (mul_comm _ _)⟩
    obtain ⟨K, hi, hn⟩ := Group.IsNilpotent.exists_normal_index_eq_of_dvd_card hdvd
    let : K.Normal := hn
    have hK : Nat.card K = 2 ^ a := by
      have h := K.card_mul_index
      rw [hi, hG] at h
      exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) h
    have hquot : Nat.card (G ⧸ K) = 2 := K.index_eq_card.symm.trans hi
    simpa only [hK] using
      extensionOfKernelOrder_of_quotient K (mulEquivOfPrimeCardEq hquot hcyc)
  have hbound := gWith_extensionOfKernelOrder_le (CyclicPrime 2) (2 ^ a) ((2 ^ a) ^ a)
    (fun N hN => card_mulAut_le_of_card_two_pow N hN)
  rw [hcyc] at hbound
  calc
    g (2 ^ (a + 1)) = gWith (ExtensionOfKernelOrder (2 ^ a) (CyclicPrime 2)) (2 ^ a * 2) := by
      rw [pow_succ, g, gWith, horders]
    _ ≤ _ := hbound.trans_eq (by
      simp only [Nat.reduceSub, one_pow, pow_one, ← pow_mul]
      rw [← pow_add, Nat.mul_succ])

/-- A coarse unconditional upper bound for the number of groups of order `2 ^ a`. -/
theorem g_two_pow_cube_le (a : ℕ) : g (2 ^ a) ^ 3 ≤ 2 ^ (a ^ 3) := by
  induction a with
  | zero => simp [g_one]
  | succ a ih =>
    calc
      _ ≤ (g (2 ^ a) * 2 ^ (a * (a + 1))) ^ 3 := Nat.pow_le_pow_left (g_two_pow_succ_le a) 3
      _ = g (2 ^ a) ^ 3 * 2 ^ (a * (a + 1) * 3) := by rw [mul_pow, ← pow_mul]
      _ ≤ 2 ^ (a ^ 3) * 2 ^ (a * (a + 1) * 3) := Nat.mul_le_mul_right _ ih
      _ ≤ _ := by
        rw [← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        have h : a ^ 3 + a * (a + 1) * 3 + 1 = (a + 1) ^ 3 := by ring
        omega

/-- info: 'Erdos1160.g_two_pow_cube_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_two_pow_cube_le

end Erdos1160
