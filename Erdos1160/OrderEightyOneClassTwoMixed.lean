module

public import Erdos1160.OrderEightyOneClassTwo
import Mathlib.GroupTheory.OrderOfElement

/-!
# Normalizing the mixed class-two chart

Changing the central generator normalizes a nonzero commutator coordinate.
The word bijection is preserved by swapping the two nonzero central coordinates.
-/

@[expose] public section

namespace Erdos1160

private theorem normalize_mixed_chart {G : Type*} [Group G]
    {a b d : Fin 3} (hd : d ≠ 0) (h : Order81CentralChart G 9 3 1 a b 0 d 0 0) :
    ∃ a' b', Order81CentralChart G 9 3 1 a' b' 0 1 0 0 := by
  have hcases : d = 1 ∨ d = 2 := by
    fin_cases d <;> simp_all
  rcases hcases with rfl | rfl
  · exact ⟨a, b, h⟩
  obtain ⟨x, y, w, z, hz, hord, hx, hy, hw, hyx, hwx, hwy, hword⟩ := h
  let e := Equiv.swap (1 : Fin 3) 2
  have hz3 : z ^ 3 = 1 := hord ▸ pow_orderOf_eq_one z
  have hz4 : z ^ 4 = z := by
    rw [show 4 = 3 + 1 by rfl, pow_add, hz3, one_mul, pow_one]
  have hpow (i : Fin 3) : (z ^ 2) ^ (e i : ℕ) = z ^ (i : ℕ) := by
    fin_cases i
    · change (z ^ 2) ^ 0 = z ^ 0
      simp only [pow_zero]
    · change (z ^ 2) ^ 2 = z ^ 1
      rw [← pow_mul, pow_one]
      exact hz4
    · change (z ^ 2) ^ 1 = z ^ 2
      exact pow_one _
  have hord' : orderOf (z ^ 2) = 3 := by
    rw [orderOf_pow' _ (by decide), hord]
    decide
  refine ⟨e a, e b, x, y, w, z ^ 2, fun t => (hz t).pow_left 2, hord', ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [hpow]
    exact hx
  · rw [hpow]
    exact hy
  · simpa only [Fin.val_zero, pow_zero] using hw
  · change y * x = (z ^ 2) ^ 1 * x * y
    rw [pow_one]
    exact hyx
  · simpa only [Fin.val_zero, pow_zero] using hwx
  · simpa only [Fin.val_zero, pow_zero] using hwy
  · let E := (Equiv.refl (Fin 9)).prodCongr <| (Equiv.refl (Fin 3)).prodCongr <|
      (Equiv.refl (Fin 1)).prodCongr e
    have htwice (i : Fin 3) : e (e i) = i := e.symm_apply_apply i
    have hpow' (i : Fin 3) : (z ^ 2) ^ (i : ℕ) = z ^ (e i : ℕ) := by
      simpa only [htwice] using hpow (e i)
    let word (t : Fin 9 × Fin 3 × Fin 1 × Fin 3) :=
      x ^ (t.1 : ℕ) * y ^ (t.2.1 : ℕ) * w ^ (t.2.2.1 : ℕ) * z ^ (t.2.2.2 : ℕ)
    have heq : (fun t : Fin 9 × Fin 3 × Fin 1 × Fin 3 =>
        x ^ (t.1 : ℕ) * y ^ (t.2.1 : ℕ) * w ^ (t.2.2.1 : ℕ) * (z ^ 2) ^ (t.2.2.2 : ℕ)) =
        word ∘ E := by
      funext ⟨i, j, k, l⟩
      change x ^ (i : ℕ) * y ^ (j : ℕ) * w ^ (k : ℕ) * (z ^ 2) ^ (l : ℕ) =
        x ^ (i : ℕ) * y ^ (j : ℕ) * w ^ (k : ℕ) * z ^ (e l : ℕ)
      rw [hpow']
    rw [heq]
    exact hword.comp E.bijective

/-- Nonabelian class-two groups of order eighty-one admit charts with a
commutator coordinate equal to one in both quotient types. -/
theorem order_eighty_one_class_two_normalized_chart_exists {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 81) (hnc : ¬ IsMulCommutative G)
    (hclass : commutator G ≤ Subgroup.center G) :
    (∃ a b : Fin 3, Order81CentralChart G 9 3 1 a b 0 1 0 0) ∨
      (∃ a b c e f : Fin 3, Order81CentralChart G 3 3 3 a b c 1 e f) := by
  rcases order_eighty_one_class_two_chart_exists hG hnc hclass with
    ⟨_, _, _, hd, h⟩ | h
  · exact Or.inl (normalize_mixed_chart hd h)
  · exact Or.inr h

/--
info: 'Erdos1160.order_eighty_one_class_two_normalized_chart_exists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms order_eighty_one_class_two_normalized_chart_exists

end Erdos1160
