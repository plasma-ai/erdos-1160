module

public import Erdos1160.CyclicSylowOuterOrder
public import Erdos1160.HigherProjectiveOuterTerminals
import all Erdos1160.ProjectiveSpecialLinearBinarySquare
import all Erdos1160.OddGLBinaryCube

/-! # Binary balance for projective socles with cyclic Sylow outer quotient -/

@[expose] public section

open Finset
open scoped MatrixGroups

namespace Erdos1160

local instance projectiveOuterPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem projective_gl_odd_cube {q : ℕ} (hq : 1 < q) (ho : Odd q) (r : ℕ) :
    (ordProj[2] (∏ i : Fin r, (q ^ r - q ^ i.val))) ^ 3 ≤ (q ^ 5) ^ r := by
  by_cases h3 : q = 3
  · subst q
    let P : Sylow 2 (Matrix.GeneralLinearGroup (Fin r) (ZMod 3)) := default
    have h := card_sylow_two_gl_prime_cube_le (by decide : Nat.Prime 3) (by decide) r P
    rw [P.card_eq_multiplicity, Matrix.card_GL_field, ZMod.card] at h
    simpa only [← pow_mul, mul_comm r 5] using h
  have h5 : 5 ≤ q := by obtain ⟨j, hj⟩ := ho; omega
  have hv := factorization_odd_gl_order_two_le hq ho r
  calc
    _ ≤ (2 ^ (r * (q ^ 2 - 1).factorization 2)) ^ 3 :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hv) 3
    _ = ((ordProj[2] (q ^ 2 - 1)) ^ 3) ^ r := by
      simp only [← pow_mul]
      congr 1
      ring
    _ ≤ _ := Nat.pow_le_pow_left
      ((Nat.pow_le_pow_left (ordProj_two_sq_sub_one_le hq) 3).trans (large_odd_field_cost h5)) r

/-- For odd fields the cube of the binary part is at most the full projective group
order from dimension six. -/
theorem projectiveSpecialLinear_binary_cube_le_card (r : ℕ) (hr : 6 ≤ r)
    (F : Type) [Field F] [Finite F] (ho : Odd (Nat.card F)) :
    (ordProj[2] (Nat.card PSL(r, F))) ^ 3 ≤ Nat.card PSL(r, F) := by
  classical
  let := Fintype.ofFinite F
  let : NeZero r := ⟨by omega⟩
  let q := Fintype.card F
  let A := Nat.card (Matrix.GeneralLinearGroup (Fin r) F)
  have hq : 1 < q := Fintype.one_lt_card
  have ho' : Odd q := by simpa only [Nat.card_eq_fintype_card] using ho
  have hd : Nat.card PSL(r, F) ∣ A := (Subgroup.center SL(r, F)).card_quotient_dvd_card.trans
    (show Nat.card SL(r, F) ∣ A from ⟨Nat.card Fˣ, Matrix.card_SL_mul_card_units.symm⟩)
  have hb := Nat.le_of_dvd (Nat.two_pow_pos _) (Nat.ordProj_dvd_ordProj_of_dvd (show A ≠ 0 from Nat.card_pos.ne') hd 2)
  have hA : A = ∏ i : Fin r, (q ^ r - q ^ i.val) := Matrix.card_GL_field r
  calc
    _ ≤ (ordProj[2] A) ^ 3 := Nat.pow_le_pow_left hb 3
    _ ≤ (q ^ 5) ^ r := by rw [hA]; exact projective_gl_odd_cube hq ho' r
    _ ≤ q ^ ((r - 1) * r) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right r (by omega))
    _ ≤ _ := projectiveSpecialLinear_order_lower r (by omega) F

/-- Every cyclic binary Sylow outer quotient is covered over a high-dimensional odd field. -/
theorem binaryPartAtMostOddSquare_of_higher_projective_socle_cyclic_sylow
    (D : FiniteGrp.{0}) (hrad : ∀ N : Subgroup D, N.Normal → Group.IsSolvable N → N = ⊥)
    {r q : ℕ} (hr : 6 ≤ r) (hq : 0 < q) (ho : Odd q)
    (hm : IsProjectiveSpecialLinearModel r q (FiniteGrp.of (socle D)))
    (P : Sylow 2 (D ⧸ socle D)) (hP : IsCyclic P) : BinaryPartAtMostOddSquare (Nat.card D) := by
  obtain ⟨F, f, hF, ⟨e⟩⟩ := hm
  let : Field F := f
  let : Finite F := (Nat.card_pos_iff.mp (show 0 < Nat.card F by omega)).2
  have hcube := projectiveSpecialLinear_binary_cube_le_card r hr F (hF.symm ▸ ho)
  rw [Nat.card_congr e.toEquiv] at hcube
  exact binaryPartAtMostOddSquare_of_cyclic_outer_sylow hrad hcube P hP

end Erdos1160
