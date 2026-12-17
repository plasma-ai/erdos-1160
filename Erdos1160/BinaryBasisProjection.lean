module

public import Erdos1160.BinaryAssignment
public import Erdos1160.BinaryPivotCertificate

/-!
# Projection to free binary coefficients

A checked basis has an identity matrix on the free columns. This recovers
an original coefficient from the packed vector on the corresponding column.
-/

@[expose] public section

namespace Erdos1160.BinaryPivot.Data

variable {n : ℕ}

@[simp] theorem code_zero (data : Data n) : data.code 0 = 0 := by
  simpa only [Nat.xor_self] using data.code_xor 0 0

private theorem code_cons (p : Fin n × ℕ) (basis : List (Fin n × ℕ)) (k : ℕ) :
    (Data.mk (p :: basis) #[]).code k = (if k.testBit 0 then p.2 else 0) ^^^
      (Data.mk basis #[]).code (k >>> 1) := by
  simp [code, xorWords, List.mapIdx_cons, Nat.testBit_shiftRight, Nat.add_comm]

/-- The code of a one-bit assignment is the corresponding basis vector. -/
theorem code_two_pow (data : Data n) (j : Fin data.basis.length) :
    data.code (2 ^ j.val) = (data.basis.get j).2 := by
  obtain ⟨basis, pivots⟩ := data
  change (Data.mk basis #[]).code (2 ^ j.val) = (basis.get j).2
  induction basis with
  | nil => exact j.elim0
  | cons p basis ih =>
      refine Fin.cases ?_ (fun j => ?_) j
      · rw [code_cons]
        simp
      · rw [code_cons]
        have hshift : (2 ^ j.succ.val) >>> 1 = 2 ^ j.val := by
          rw [Nat.shiftRight_eq_div_pow, Fin.val_succ, pow_succ]
          simp
        rw [hshift, ih j]
        simp

/-- Reading a free column recovers the corresponding bit of the coefficient assignment. -/
theorem code_bit_at_basis (data : Data n) (hnd : data.freeColumns.Nodup)
    (hdiag : ∀ p ∈ data.basis, ∀ j ∈ data.freeColumns,
      bit p.2 j = if p.1 = j then 1 else 0)
    (i : Fin data.basis.length) (k : ℕ) (hk : k < 2 ^ data.basis.length) :
    bit (data.code k) (data.basis.get i).1 = bit k i := by
  refine binaryAssignment_induction (P := fun x =>
    bit (data.code x) (data.basis.get i).1 = bit x i) data.basis.length ?_ ?_ ?_ k hk
  · simp [bit]
  · intro a b ha hb
    rw [data.code_xor, bit_xor, ha, hb, bit_xor]
  · intro j hj
    let t : Fin data.basis.length := ⟨j, hj⟩
    change bit (data.code (2 ^ t.val)) (data.basis.get i).1 = bit (2 ^ t.val) i
    rw [data.code_two_pow]
    have hmem : (data.basis.get i).1 ∈ data.freeColumns :=
      List.mem_map.mpr ⟨data.basis.get i, List.get_mem _ _, rfl⟩
    have hfst : (data.basis.get t).1 = (data.basis.get i).1 ↔ t = i := by
      let tt : Fin data.freeColumns.length := ⟨t.val, by simp [freeColumns]⟩
      let ii : Fin data.freeColumns.length := ⟨i.val, by simp [freeColumns]⟩
      constructor
      · intro h
        apply Fin.ext
        have hget : data.freeColumns.get tt = data.freeColumns.get ii := by
          simpa [freeColumns, tt, ii] using h
        exact congrArg (fun x : Fin data.freeColumns.length => x.val) (hnd.injective_get hget)
      · rintro rfl
        rfl
    rw [hdiag (data.basis.get t) (List.get_mem _ _) _ hmem]
    by_cases hh : t = i
    · subst i
      simp [bit]
    · simp only [mt hfst.mp hh, ite_false]
      have hne : t.val ≠ i.val := fun h => hh (Fin.ext h)
      simp [bit, hne]

end Erdos1160.BinaryPivot.Data
