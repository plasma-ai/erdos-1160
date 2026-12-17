module

public import Erdos1160.BinaryActionNormalize

/-!
# Characters on a binary quotient with a fixed action

When the character vanishes on the passive generators, its active
values determine it. Otherwise a passive pivot absorbs the character
without changing the normalized action.
-/

@[expose] public section

namespace Erdos1160

/-- A mark consists of the active character values, or one passive value
equal to one at the first passive coordinate. -/
def markedBinaryCharacterValues {d : ℕ} (k : Fin d)
    (mark : (Fin k.val → ZMod 2) ⊕ Unit) : Fin d → ZMod 2 :=
  match mark with
  | .inl a => fun i => if h : i.val < k.val then a ⟨i.val, h⟩ else 0
  | .inr _ => Pi.single k 1

private theorem markedBinary_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 :=
  (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) z

private theorem markedBinary_add_self (z : ZMod 2) : z + z = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

/-- A binary quotient basis can normalize a character while preserving the
action on every generator. The first passive coordinate is `k`. -/
theorem exists_marked_binary_action_coordinates {d : ℕ} {M : Type*} [Group M] (k : Fin d)
    (φ : Multiplicative (Fin d → ZMod 2) →* M)
    (χ : (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (hpassive : ∀ i, k ≤ i → φ (Multiplicative.ofAdd (Pi.single i 1)) = 1) :
    ∃ (e : (Fin d → ZMod 2) ≃ₗ[ZMod 2] (Fin d → ZMod 2))
      (mark : (Fin k.val → ZMod 2) ⊕ Unit),
      (∀ i, φ (Multiplicative.ofAdd (e (Pi.single i 1))) =
        φ (Multiplicative.ofAdd (Pi.single i 1))) ∧
      ∀ i, χ (e (Pi.single i 1)) = markedBinaryCharacterValues k mark i := by
  classical
  by_cases h : ∀ i, k ≤ i → χ (Pi.single i 1) = 0
  · let a (i : Fin k.val) : ZMod 2 := χ (Pi.single ⟨i.val, i.isLt.trans k.isLt⟩ 1)
    refine ⟨LinearEquiv.refl _ _, Sum.inl a, fun _ => rfl, fun i => ?_⟩
    by_cases hi : i.val < k.val
    · simp only [markedBinaryCharacterValues, dite_eq_left hi, LinearEquiv.refl_apply]
      rfl
    · simpa only [markedBinaryCharacterValues, dite_eq_right hi, LinearEquiv.refl_apply] using
        h i (Nat.le_of_not_gt hi)
  · push Not at h
    obtain ⟨j, hj, hχ⟩ := h
    have hχj : χ (Pi.single j 1) = 1 := (markedBinary_eq_zero_or_one _).resolve_left hχ
    let V := Fin d → ZMod 2
    let p := Equiv.swap k j
    let w : V ≃ₗ[ZMod 2] V := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) p
    have hw (i : Fin d) : w (Pi.single i 1) = Pi.single (p i) 1 := by
      funext l
      change (Pi.single i (1 : ZMod 2) : V) (p l) = (Pi.single (p i) 1 : V) l
      by_cases hl : l = p i
      · subst l
        have he : p (p i) = i := Equiv.swap_apply_self k j i
        rw [he, Pi.single_eq_same, Pi.single_eq_same]
      · have he : p l ≠ i := by
          intro he
          apply hl
          simpa only [p, Equiv.swap_apply_self] using congrArg p he
        rw [Pi.single_eq_of_ne he, Pi.single_eq_of_ne hl]
    have hp (i : Fin d) (hi : k ≤ i) : k ≤ p i := by
      by_cases hi₀ : i = k
      · subst i
        simpa [p] using hj
      · by_cases hi₁ : i = j
        · subst i
          simp [p]
        · simpa only [p, Equiv.swap_apply_of_ne_of_ne hi₀ hi₁] using hi
    have hφ (i : Fin d) : φ (Multiplicative.ofAdd (Pi.single (p i) 1)) =
        φ (Multiplicative.ofAdd (Pi.single i 1)) := by
      by_cases hi : k ≤ i
      · rw [hpassive _ (hp i hi), hpassive _ hi]
      · have hi₀ : i ≠ k := ne_of_lt (lt_of_not_ge hi)
        have hi₁ : i ≠ j := ne_of_lt ((lt_of_not_ge hi).trans_le hj)
        rw [show p i = i from Equiv.swap_apply_of_ne_of_ne hi₀ hi₁]
    let ψ : V →ₗ[ZMod 2] ZMod 2 := χ.comp w.toLinearMap
    let u : V := Pi.single k 1
    have hψ : ψ u = 1 := by
      change χ (w (Pi.single k 1)) = 1
      rw [hw, show p k = j from Equiv.swap_apply_left k j, hχj]
    let t : V →ₗ[ZMod 2] ZMod 2 := ψ + LinearMap.proj k
    have ht : t u = 0 := by
      change ψ u + (Pi.single k (1 : ZMod 2) : V) k = 0
      rw [hψ, Pi.single_eq_same]
      decide
    let s : V →ₗ[ZMod 2] V := LinearMap.id + t.smulRight u
    have hs (v : V) : s v = v + t v • u := rfl
    have hts (v : V) : t (s v) = t v := by
      rw [hs, map_add, map_smul, ht, smul_zero, add_zero]
    have hinv : Function.Involutive s := by
      intro v
      rw [hs (s v), hts, hs v, add_assoc, ← add_smul, markedBinary_add_self, zero_smul, add_zero]
    let e := (LinearEquiv.ofBijective s hinv.bijective).trans w
    refine ⟨e, Sum.inr (), ?_, ?_⟩
    · intro i
      change φ (Multiplicative.ofAdd (w (s (Pi.single i 1)))) = _
      rw [hs, map_add, map_smul, hw, show w u = Pi.single j 1 from
        (hw k).trans (congrArg (fun l => Pi.single l 1) (Equiv.swap_apply_left k j))]
      change φ (Multiplicative.ofAdd (Pi.single (p i) 1) *
        Multiplicative.ofAdd (t (Pi.single i 1) • Pi.single j 1)) = _
      rw [map_mul, hφ]
      rcases markedBinary_eq_zero_or_one (t (Pi.single i 1)) with hz | ho
      · rw [hz, zero_smul]
        change φ (Multiplicative.ofAdd (Pi.single i 1)) * φ 1 = _
        rw [map_one, mul_one]
      · rw [ho, one_smul, hpassive _ hj, mul_one]
    · intro i
      change ψ (s (Pi.single i 1)) = (Pi.single k 1 : V) i
      rw [hs, map_add, map_smul, hψ, smul_eq_mul, mul_one]
      change ψ (Pi.single i 1) +
        (ψ (Pi.single i 1) + (Pi.single i (1 : ZMod 2) : V) k) = (Pi.single k 1 : V) i
      rw [← add_assoc, markedBinary_add_self, zero_add]
      by_cases hi : i = k
      · subst i; rfl
      · rw [Pi.single_eq_of_ne (Ne.symm hi), Pi.single_eq_of_ne hi]

end Erdos1160

/-- info: 'Erdos1160.exists_marked_binary_action_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_marked_binary_action_coordinates
