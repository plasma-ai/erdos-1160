module

public import Erdos1160.SixteenTwoTwoMarkedReferences

/-!
# Primitive square and involution coordinates for the cyclic-sixteen mixed kernel

A primitive element is made the high generator by a triangular automorphism.
A finite certificate then identifies the involutions fixing that generator.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

local notation "N" => SixteenTwoTwoKernel

local instance : Fintype N := inferInstanceAs (Fintype (ZMod 16 × ZMod 2 × ZMod 2))
local instance : DecidableEq N := inferInstanceAs (DecidableEq (ZMod 16 × ZMod 2 × ZMod 2))

private def lowZero : N := Multiplicative.ofAdd (0, 1, 0)
private def lowOne : N := Multiplicative.ofAdd (0, 0, 1)

private def word (a b c z : N) : N :=
  a ^ z.toAdd.1.val * (b ^ z.toAdd.2.1.val * c ^ z.toAdd.2.2.val)

private theorem word_high (a b c : N) : word a b c sixteenTwoTwoSquare = a := by
  change a ^ 1 * (b ^ 0 * c ^ 0) = a
  simp

private theorem word_generators : ∀ z : N, word sixteenTwoTwoSquare lowZero lowOne z = z := by
  decide +kernel

private theorem word_mul (a b c : N) (hb : b ^ 2 = 1) (hc : c ^ 2 = 1) (z w : N) :
    word a b c (z * w) = word a b c z * word a b c w := by
  have ha : a ^ 16 = 1 := (by decide +kernel : ∀ x : N, x ^ 16 = 1) a
  change
    a ^ (z.toAdd.1 + w.toAdd.1).val *
        (b ^ (z.toAdd.2.1 + w.toAdd.2.1).val * c ^ (z.toAdd.2.2 + w.toAdd.2.2).val) =
      (a ^ z.toAdd.1.val * (b ^ z.toAdd.2.1.val * c ^ z.toAdd.2.2.val)) *
        (a ^ w.toAdd.1.val * (b ^ w.toAdd.2.1.val * c ^ w.toAdd.2.2.val))
  simp only [ZMod.val_add, ← pow_eq_pow_mod _ ha, ← pow_eq_pow_mod _ hb,
    ← pow_eq_pow_mod _ hc, pow_add]
  ac_rfl

private def primitiveInverse (a : N) : N :=
  Multiplicative.ofAdd (a.toAdd.1 ^ 3, a.toAdd.2)

set_option maxRecDepth 12000 in
private theorem primitive_inverse_check :
    ∀ (a z : N), a ^ 8 ≠ 1 →
      word (primitiveInverse a) lowZero lowOne (word a lowZero lowOne z) = z ∧
      word a lowZero lowOne (word (primitiveInverse a) lowZero lowOne z) = z := by
  decide +kernel

private def primitiveCoordinates (a : N) (ha : a ^ 8 ≠ 1) : MulAut N where
  toFun := word a lowZero lowOne
  invFun := word (primitiveInverse a) lowZero lowOne
  left_inv z := (primitive_inverse_check a z ha).1
  right_inv z := (primitive_inverse_check a z ha).2
  map_mul' := word_mul a lowZero lowOne (by decide +kernel) (by decide +kernel)

private def small (j : Fin 8) : N :=
  Multiplicative.ofAdd (8 * (j.val / 4 : ℕ), (j.val / 2 : ℕ), (j.val : ℕ))

private def smallIndex (z : N) : Fin 8 :=
  Fin.ofNat 8 (4 * (z.toAdd.1.val / 8) + 2 * z.toAdd.2.1.val + z.toAdd.2.2.val)

private theorem small_square : ∀ j : Fin 8, small j ^ 2 = 1 := by
  decide +kernel

private theorem small_index_check : ∀ z : N, z ^ 2 = 1 → small (smallIndex z) = z := by
  decide +kernel

private def fixedMap (p q : Fin 8) : N → N :=
  word sixteenTwoTwoSquare (small p) (small q)

private def referenceColumns (i : Fin 3) : Fin 8 × Fin 8 :=
  if i = 0 then (2, 1) else if i = 1 then (2, 5) else (2, 3)

private theorem reference_formula_check : ∀ (i : Fin 3) (z : N),
    sixteenTwoTwoReferenceConjugation i z = fixedMap (referenceColumns i).1 (referenceColumns i).2 z := by
  decide +kernel

private def normalization (p q : Fin 8) : Fin 3 × Fin 8 × Fin 8 :=
  match p.val, q.val with
  | 1, 2 => (2, 3, 1)
  | 2, 3 => (2, 2, 1)
  | 2, 5 => (1, 2, 1)
  | 2, 7 => (2, 6, 1)
  | 3, 1 => (2, 1, 2)
  | 5, 6 => (2, 7, 1)
  | 6, 1 => (1, 1, 2)
  | 6, 5 => (1, 3, 1)
  | 7, 1 => (2, 5, 6)
  | _, _ => (0, 2, 1)

set_option maxRecDepth 12000 in
private theorem normalization_check :
    ∀ (p q : Fin 8), fixedMap p q (small p) = lowZero →
      fixedMap p q (small q) = lowOne → ∀ z : N,
        let w := normalization p q
        fixedMap w.2.1 w.2.2 (fixedMap w.2.1 w.2.2 z) = z ∧
          fixedMap p q (fixedMap w.2.1 w.2.2 z) =
            fixedMap w.2.1 w.2.2 (fixedMap (referenceColumns w.1).1 (referenceColumns w.1).2 z) := by
  decide +kernel

private def fixedCoordinates (p q : Fin 8)
    (hinv : Function.Involutive (fixedMap p q)) : MulAut N where
  toFun := fixedMap p q
  invFun := fixedMap p q
  left_inv := hinv
  right_inv := hinv
  map_mul' := word_mul sixteenTwoTwoSquare (small p) (small q) (small_square p) (small_square q)

private theorem normalized_action_cover (α : MulAut N) (hα : Function.Involutive α)
    (hfix : α sixteenTwoTwoSquare = sixteenTwoTwoSquare) :
    ∃ (i : Fin 3) (v : MulAut N), v sixteenTwoTwoSquare = sixteenTwoTwoSquare ∧
      ∀ z : N, α (v z) = v (sixteenTwoTwoReferenceConjugation i z) := by
  let p := smallIndex (α lowZero)
  let q := smallIndex (α lowOne)
  have hp : small p = α lowZero := small_index_check _ (by
    rw [← map_pow, show lowZero ^ 2 = 1 by decide +kernel, map_one])
  have hq : small q = α lowOne := small_index_check _ (by
    rw [← map_pow, show lowOne ^ 2 = 1 by decide +kernel, map_one])
  have hmap (z : N) : fixedMap p q z = α z := by
    calc
      fixedMap p q z = α (word sixteenTwoTwoSquare lowZero lowOne z) := by
        simp only [fixedMap, word, map_mul, map_pow, hfix, hp, hq]
      _ = α z := congrArg α (word_generators z)
  have hp' : fixedMap p q (small p) = lowZero := by rw [hmap, hp, hα]
  have hq' : fixedMap p q (small q) = lowOne := by rw [hmap, hq, hα]
  let w := normalization p q
  let v := fixedCoordinates w.2.1 w.2.2 (fun z => (normalization_check p q hp' hq' z).1)
  refine ⟨w.1, v, word_high _ _ _, fun z => ?_⟩
  have hw := (normalization_check p q hp' hq' z).2
  change fixedMap p q (v z) = v (fixedMap (referenceColumns w.1).1 (referenceColumns w.1).2 z) at hw
  rw [hmap, ← reference_formula_check] at hw
  exact hw

/-- The three marked reference actions cover all primitive squares and their involutions. -/
theorem sixteenTwoTwo_primitive_action_cover :
    SixteenTwoTwoPrimitiveActionCover
      (fun i => (sixteenTwoTwoMarkedReference i).extension.conjAct
        (sixteenTwoTwoMarkedReference i).lift) := by
  intro a α ha hα hfix
  let e := primitiveCoordinates a ha
  have he : e sixteenTwoTwoSquare = a := word_high _ _ _
  let A := (e.trans α).trans e.symm
  have hα₂ : Function.Involutive α := by
    intro z
    simpa only [pow_two, MulAut.mul_apply, MulAut.one_apply] using
      congrArg (fun f : MulAut N => f z) hα
  have hA₂ : Function.Involutive A := by
    intro z
    change e.symm (α (e (e.symm (α (e z))))) = z
    rw [e.apply_symm_apply, hα₂, e.symm_apply_apply]
  have hAfix : A sixteenTwoTwoSquare = sixteenTwoTwoSquare := by
    change e.symm (α (e sixteenTwoTwoSquare)) = sixteenTwoTwoSquare
    rw [he, hfix, ← he, e.symm_apply_apply]
  obtain ⟨i, v, hv, haction⟩ := normalized_action_cover A hA₂ hAfix
  refine ⟨i, v.trans e, ?_, fun z => ?_⟩
  · change e (v sixteenTwoTwoSquare) = a
    rw [hv, he]
  · have hz := congrArg e (haction z)
    change e (e.symm (α (e (v z)))) = e (v (sixteenTwoTwoReferenceConjugation i z)) at hz
    rw [e.apply_symm_apply] at hz
    change α (e (v z)) = e (v ((sixteenTwoTwoMarkedReference i).extension.conjAct
      (sixteenTwoTwoMarkedReference i).lift z))
    rw [sixteenTwoTwoMarkedReference_conjAct]
    exact hz

end Erdos1160

/--
info: 'Erdos1160.sixteenTwoTwo_primitive_action_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sixteenTwoTwo_primitive_action_cover
