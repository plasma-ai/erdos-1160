module

public import Erdos1160.OrderEightEncoding
public import Erdos1160.QuinaryMonomialSylow
import all Erdos1160.OrderEightBinaryCharacters

/-!
# Action counts for the five order-eight complement models
-/

@[expose] public section

namespace Erdos1160

private abbrev Key := QuinaryMonomial × QuinaryMonomial × QuinaryMonomial

private local instance (i : Fin 5) : DecidableEq (OrderEightParent i) :=
  inferInstanceAs (DecidableEq (Fin 8))

private def label (i : Fin 5) (a : Fin 8) : OrderEightParent i := a

private def key (i : Fin 5) (f : OrderEightParent i →* QuinaryMonomial) : Key :=
  (f (label i 1), if i = 2 then f (label i 2) else 1, if i = 0 then 1 else f (label i 4))

private theorem parent_words_support : ∀ (i : Fin 5) (a b : Fin 8),
    b ∈ parentWords i a → b = 1 ∨ (i = 2 ∧ b = 2) ∨ (i ≠ 0 ∧ b = 4) := by
  decide +kernel

private theorem key_injective (i : Fin 5) : Function.Injective (key i) := by
  intro f g h
  have h₁ : f (label i 1) = g (label i 1) := congrArg Prod.fst h
  have h₂ (hi : i = 2) : f (label i 2) = g (label i 2) := by
    simpa only [key, ite_eq_left hi] using congrArg (fun t : Key => t.2.1) h
  have h₄ (hi : i ≠ 0) : f (label i 4) = g (label i 4) := by
    simpa only [key, ite_eq_right hi] using congrArg (fun t : Key => t.2.2) h
  have hword (u : OrderEightParent i →* QuinaryMonomial) (w : List (Fin 8)) :
      u (label i (w.foldr (parentMul i) 0)) =
        (w.map fun a => u (label i a)).prod := by
    induction w with
    | nil => exact u.map_one
    | cons a w ih =>
      change u (label i a * label i (w.foldr (parentMul i) 0)) =
        u (label i a) * (w.map fun b => u (label i b)).prod
      rw [map_mul, ih]
  apply MonoidHom.ext
  intro a
  change f (label i a) = g (label i a)
  rw [← product_parentWords i a, hword, hword]
  congr 1
  apply List.map_congr_left
  intro b hb
  rcases parent_words_support i a b hb with rfl | ⟨hi, rfl⟩ | ⟨hi, rfl⟩
  · exact h₁
  · exact h₂ hi
  · exact h₄ hi

private def validKey (i : Fin 5) (t : Key) : Prop :=
  let x := t.1
  let y := t.2.1
  let z := t.2.2
  match i.val with
  | 0 => y = 1 ∧ z = 1
  | 1 => y = 1 ∧ x ^ 4 = 1 ∧ z ^ 2 = 1 ∧ x * z = z * x
  | 2 => x ^ 2 = 1 ∧ y ^ 2 = 1 ∧ z ^ 2 = 1 ∧ x * y = y * x ∧ x * z = z * x ∧ y * z = z * y
  | 3 => y = 1 ∧ x ^ 4 = 1 ∧ z ^ 2 = 1 ∧ z * x = x⁻¹ * z
  | _ => y = 1 ∧ x ^ 4 = 1 ∧ z ^ 2 = x ^ 2 ∧ z * x = x⁻¹ * z

private instance (i : Fin 5) (t : Key) : Decidable (validKey i t) := by
  unfold validKey
  dsimp only
  split <;> infer_instance

private theorem key_valid (i : Fin 5) (f : OrderEightParent i →* QuinaryMonomial) : validKey i (key i f) := by
  fin_cases i
  · exact ⟨rfl, rfl⟩
  · change (1 : QuinaryMonomial) = 1 ∧ f (label 1 1) ^ 4 = 1 ∧
      f (label 1 4) ^ 2 = 1 ∧ f (label 1 1) * f (label 1 4) = f (label 1 4) * f (label 1 1)
    refine ⟨rfl, ?_, ?_, ?_⟩
    · rw [← map_pow, show label 1 1 ^ 4 = 1 by decide +kernel, map_one]
    · rw [← map_pow, show label 1 4 ^ 2 = 1 by decide +kernel, map_one]
    · rw [← map_mul, ← map_mul, show label 1 1 * label 1 4 = label 1 4 * label 1 1 by decide +kernel]
  · change f (label 2 1) ^ 2 = 1 ∧ f (label 2 2) ^ 2 = 1 ∧ f (label 2 4) ^ 2 = 1 ∧
      f (label 2 1) * f (label 2 2) = f (label 2 2) * f (label 2 1) ∧
      f (label 2 1) * f (label 2 4) = f (label 2 4) * f (label 2 1) ∧
      f (label 2 2) * f (label 2 4) = f (label 2 4) * f (label 2 2)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← map_pow, show label 2 1 ^ 2 = 1 by decide +kernel, map_one]
    · rw [← map_pow, show label 2 2 ^ 2 = 1 by decide +kernel, map_one]
    · rw [← map_pow, show label 2 4 ^ 2 = 1 by decide +kernel, map_one]
    · rw [← map_mul, ← map_mul, show label 2 1 * label 2 2 = label 2 2 * label 2 1 by decide +kernel]
    · rw [← map_mul, ← map_mul, show label 2 1 * label 2 4 = label 2 4 * label 2 1 by decide +kernel]
    · rw [← map_mul, ← map_mul, show label 2 2 * label 2 4 = label 2 4 * label 2 2 by decide +kernel]
  · change (1 : QuinaryMonomial) = 1 ∧ f (label 3 1) ^ 4 = 1 ∧ f (label 3 4) ^ 2 = 1 ∧
      f (label 3 4) * f (label 3 1) = (f (label 3 1))⁻¹ * f (label 3 4)
    refine ⟨rfl, ?_, ?_, ?_⟩
    · rw [← map_pow, show label 3 1 ^ 4 = 1 by decide +kernel, map_one]
    · rw [← map_pow, show label 3 4 ^ 2 = 1 by decide +kernel, map_one]
    · rw [← map_inv, ← map_mul, ← map_mul,
        show label 3 4 * label 3 1 = (label 3 1)⁻¹ * label 3 4 by decide +kernel]
  · change (1 : QuinaryMonomial) = 1 ∧ f (label 4 1) ^ 4 = 1 ∧
      f (label 4 4) ^ 2 = f (label 4 1) ^ 2 ∧
      f (label 4 4) * f (label 4 1) = (f (label 4 1))⁻¹ * f (label 4 4)
    refine ⟨rfl, ?_, ?_, ?_⟩
    · rw [← map_pow, show label 4 1 ^ 4 = 1 by decide +kernel, map_one]
    · rw [← map_pow, ← map_pow, show label 4 4 ^ 2 = label 4 1 ^ 2 by decide +kernel]
    · rw [← map_inv, ← map_mul, ← map_mul,
        show label 4 4 * label 4 1 = (label 4 1)⁻¹ * label 4 4 by decide +kernel]

private def monomials : List QuinaryMonomial := List.finRange 32

private def involutions : List QuinaryMonomial :=
  monomials.filter fun x => decide (x ^ 2 = 1)

private def xChoices (i : Fin 5) : List QuinaryMonomial :=
  if i = 2 then involutions else monomials

private def yChoices (i : Fin 5) : List QuinaryMonomial :=
  if i = 2 then involutions else [1]

private def zChoices (i : Fin 5) : List QuinaryMonomial :=
  if i = 0 then [1] else if i = 2 then involutions else monomials

private def keys (i : Fin 5) : List Key :=
  ((xChoices i).flatMap fun x => (yChoices i).flatMap fun y =>
    (zChoices i).map fun z => (x, y, z)).filter fun t => decide (validKey i t)

private theorem mem_monomials (t : QuinaryMonomial) : t ∈ monomials :=
  List.mem_finRange t

private theorem key_mem_keys (i : Fin 5) (t : Key) (ht : validKey i t) : t ∈ keys i := by
  rcases t with ⟨x, y, z⟩
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨x, ?_, List.mem_flatMap.mpr ⟨y, ?_,
    List.mem_map.mpr ⟨z, ?_, rfl⟩⟩⟩, decide_eq_true ht⟩
  all_goals
    fin_cases i <;> simp [xChoices, yChoices, zChoices, involutions, mem_monomials] <;>
      simp [validKey] at ht <;> tauto

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem key_count (i : Fin 5) :
    Nat.card {t : Key // validKey i t} ≤ (![32, 112, 176, 64, 64] : Fin 5 → ℕ) i := by
  let S := (keys i).toFinset
  let encode (t : {t : Key // validKey i t}) : S :=
    ⟨t.val, List.mem_toFinset.mpr (key_mem_keys i t.val t.property)⟩
  calc
    _ ≤ Nat.card S := Nat.card_le_card_of_injective encode fun _ _ h => Subtype.ext
      (congrArg (fun t : S => t.val) h)
    _ = S.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ (keys i).length := List.toFinset_card_le _
    _ ≤ _ := by fin_cases i <;> decide +kernel

/-- The generator images in the monomial group give explicit action
bounds at each of the five complement types. -/
theorem order_eight_quinary_monomial_action_count (i : Fin 5) :
    Nat.card (OrderEightParent i →* QuinaryMonomial) ≤ (![32, 112, 176, 64, 64] : Fin 5 → ℕ) i :=
  (Nat.card_le_card_of_injective (fun f => ⟨key i f, key_valid i f⟩)
    (fun _ _ h => key_injective i (congrArg Subtype.val h))).trans (key_count i)

end Erdos1160

/-- info: 'Erdos1160.order_eight_quinary_monomial_action_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_eight_quinary_monomial_action_count
