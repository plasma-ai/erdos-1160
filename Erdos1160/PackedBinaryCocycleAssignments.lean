module

public import Erdos1160.BinaryEchelonCertificate

/-!
# Packing assignments to binary cocycle coefficients

Each solution's free coordinates give a natural number with the same
binary digits. Packed row parity computes the value of each projection.
-/

@[expose] public section

namespace Erdos1160

/-- Encode binary coefficients in little-endian order. -/
def packBinaryCoefficients {n : ℕ} (x : Fin n → ZMod 2) : ℕ :=
  (BitVec.ofBoolListLE (List.ofFn fun i => decide (x i = 1))).toNat

theorem packBinaryCoefficients_lt {n : ℕ} (x : Fin n → ZMod 2) :
    packBinaryCoefficients x < 2 ^ n := by
  simpa only [packBinaryCoefficients, List.length_ofFn] using
    (BitVec.ofBoolListLE (List.ofFn fun i => decide (x i = 1))).isLt

theorem bit_packBinaryCoefficients {n : ℕ} (x : Fin n → ZMod 2) :
    BinaryPivot.bit (packBinaryCoefficients x) = x := by
  funext i
  let digits := List.ofFn fun j => decide (x j = 1)
  have hi : i.val < digits.length := by simpa only [digits, List.length_ofFn] using i.isLt
  have h : (packBinaryCoefficients x).testBit i.val = decide (x i = 1) := by
    change (BitVec.ofBoolListLE digits).getLsbD i.val = _
    rw [BitVec.getLsbD_ofBoolListLE, ← List.getElem_eq_getD (h := hi) false]
    exact List.getElem_ofFn ..
  rw [BinaryPivot.bit, h]
  simp only [decide_eq_true_eq]
  generalize x i = a
  have ha : a = 0 ∨ a = 1 := by
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases ha with rfl | rfl <;> decide

theorem packBinaryCoefficients_injective {n : ℕ} :
    Function.Injective (packBinaryCoefficients (n := n)) := by
  intro x y h
  exact (bit_packBinaryCoefficients x).symm.trans
    ((congrArg (BinaryPivot.bit (n := n)) h).trans (bit_packBinaryCoefficients y))

theorem packBinaryCoefficients_eq_zero_iff {n : ℕ} (x : Fin n → ZMod 2) :
    packBinaryCoefficients x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [← bit_packBinaryCoefficients x, h]
    funext i
    simp [BinaryPivot.bit]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < n
    · have hb := (congrFun (bit_packBinaryCoefficients x) ⟨i, hi⟩).trans
        (congrFun h ⟨i, hi⟩)
      change (if (packBinaryCoefficients x).testBit i then (1 : ZMod 2) else 0) = 0 at hb
      cases ht : (packBinaryCoefficients x).testBit i
      · simp
      · simp only [ht, ite_true] at hb
        exact ((by decide : (1 : ZMod 2) ≠ 0) hb).elim
    · simpa using Nat.testBit_lt_two_pow ((packBinaryCoefficients_lt x).trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)))

/-- A packed row parity is the scalar value of its linear form. -/
theorem rowValue_packBinaryCoefficients {n : ℕ} (x : Fin n → ZMod 2) (mask : ℕ) :
    BinaryPivot.rowValue x mask =
      if BinaryEchelon.bitParity n (packBinaryCoefficients x &&& mask) then 1 else 0 := by
  conv_lhs => rw [← bit_packBinaryCoefficients x]
  exact BinaryEchelon.rowValue_bit _ _

end Erdos1160

/-- info: 'Erdos1160.rowValue_packBinaryCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rowValue_packBinaryCoefficients
