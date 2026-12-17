module

public import Erdos1160.Order7920MatchingCover
public import Erdos1160.Order1040SylowFixedPoints
import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section

open Equiv Subgroup

namespace Erdos1160.Order7920

def rotation (r : ZMod 5) : Perm Points where
  toFun := move r
  invFun := move (-r)
  left_inv := by rintro (x | ⟨i,b⟩) <;> simp [move]
  right_inv := by rintro (x | ⟨i,b⟩) <;> simp [move]

theorem rotation_pow (n : ℕ) : rotation 1 ^ n = rotation (n : ZMod 5) := by
  induction n with
  | zero => apply Equiv.ext; rintro (x | ⟨i,b⟩) <;> simp [rotation,move]
  | succ n ih =>
    rw [pow_succ,ih]
    apply Equiv.ext
    rintro (x | ⟨i,b⟩)
    · rfl
    · change Sum.inr (i,(b+1)+(n : ZMod 5)) = (Sum.inr (i,b+(n+1 : ℕ)) : Points)
      rw [Nat.cast_add_one,add_comm (n : ZMod 5) 1,add_assoc]

theorem rotation_order : orderOf (rotation 1) = 5 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply orderOf_eq_prime
  · rw [rotation_pow]
    apply Equiv.ext
    rintro (x | ⟨i,b⟩) <;> simp [rotation,move]
    decide
  · intro h
    have hh := congrArg (fun v : Perm Points => v (.inr (0,0))) h
    exact (by decide : (1 : ZMod 5) ≠ 0) (congrArg Prod.snd (Sum.inr.inj hh))

theorem rotation_mem (r : ZMod 5) : rotation r ∈ zpowers (rotation 1) := by
  rw [← ZMod.natCast_zmod_val r, ← rotation_pow]
  exact pow_mem (mem_zpowers _) _

theorem card_normalizer_matching :
    Nat.card {t : FreeMatching Points // t.val ∈ normalizer (zpowers (rotation 1) : Set (Perm Points))} ≤
      7817067139045715332031250 := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let D := {t : FreeMatching Points // t.val ∈ normalizer (zpowers (rotation 1) : Set (Perm Points))}
  let C := zpowers (rotation 1)
  have hC : Nat.card C = 5 := (Nat.card_zpowers _).trans rotation_order
  have hcode (t : D) : ∃ c : Code, ∀ x, value c x = t.val.val x := by
    rcases involution_centralizes_or_inverts_prime_subgroup C hC t.val.property.1 t.property with h | h
    · apply exists_matching_code t.val true
      intro r x
      have he := mem_centralizer_iff.mp h (rotation r) (rotation_mem r)
      simp only [ite_true,one_mul]
      exact congrArg (fun v : Perm Points => v x) he.symm
    · apply exists_matching_code t.val false
      intro r x
      have he := h (rotation r) (rotation_mem r)
      have ht : t.val.val * rotation r = (rotation r)⁻¹ * t.val.val := by
        exact (mul_inv_eq_iff_eq_mul.mp he)
      have hi : (rotation r)⁻¹ = rotation (-r) := by apply Equiv.ext; intro z; rfl
      rw [hi] at ht
      simp only [Bool.false_eq_true,ite_false,neg_one_mul]
      exact congrArg (fun v : Perm Points => v x) ht
  choose c hc using hcode
  have hi : Function.Injective c := by
    intro u v he
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro x
    exact ((hc u x).symm.trans (he ▸ hc v x))
  exact (Nat.card_le_card_of_injective c hi).trans card_code

end Erdos1160.Order7920
