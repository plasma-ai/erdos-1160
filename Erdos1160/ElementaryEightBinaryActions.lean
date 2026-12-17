module

public import Erdos1160.OrderEightEncoding
import Erdos1160.OrderEightBinaryCharacters
import Mathlib.Data.Fintype.EquivFin

/-!
# Pairs of binary characters on the elementary abelian group of order eight

The five representatives distinguish two zero characters, one nonzero
character in either position, equal nonzero characters, and independent
characters. Explicit basis completions give the changes of coordinates.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

private abbrev BinaryPair := Multiplicative (ZMod 2 × ZMod 2)

private def elementaryCode : Fin 8 → ℕ := ![0, 170, 204, 102, 240, 90, 60, 150]

private def binaryForm (r x : Fin 8) : ZMod 2 := characterBit (elementaryCode r) x

private def representativeRows : Fin 5 → Fin 8 × Fin 8 :=
  ![(0, 0), (1, 0), (0, 1), (1, 1), (1, 2)]

private def representativeIndex (r s : Fin 8) : Fin 5 :=
  if r = 0 then if s = 0 then 0 else 2
  else if s = 0 then 1 else if r = s then 3 else 4

private def completeSingle (r : Fin 8) : Fin 8 × Fin 8 × Fin 8 :=
  if r.val % 2 = 1 then (r, 2, 4)
  else if r.val / 2 % 2 = 1 then (r, 1, 4)
  else (r, 1, 2)

private def completePair (r s : Fin 8) : Fin 8 × Fin 8 × Fin 8 :=
  if r = 0 then if s = 0 then (1, 2, 4) else completeSingle s
  else if s = 0 ∨ r = s then completeSingle r
  else
    let outside (t : Fin 8) := t ≠ r ∧ t ≠ s ∧ t ≠ parentMul 2 r s
    (r, s, if outside 1 then 1 else if outside 2 then 2 else 4)

private def binaryCoordinate (r s x : Fin 8) : Fin 8 :=
  let (a, b, c) := completePair r s
  Fin.ofNat 8 ((binaryForm a x).val + 2 * (binaryForm b x).val + 4 * (binaryForm c x).val)

private theorem binary_coordinate_injective : ∀ r s : Fin 8,
    Function.Injective (binaryCoordinate r s) := by
  decide +kernel

private theorem binary_coordinate_mul : ∀ r s x y : Fin 8,
    binaryCoordinate r s (parentMul 2 x y) =
      parentMul 2 (binaryCoordinate r s x) (binaryCoordinate r s y) := by
  decide +kernel

private theorem binary_coordinate_rep : ∀ r s x : Fin 8,
    let p := representativeRows (representativeIndex r s)
    (binaryForm r x, binaryForm s x) =
      (binaryForm p.1 (binaryCoordinate r s x), binaryForm p.2 (binaryCoordinate r s x)) := by
  decide +kernel

private theorem binary_form_zero : ∀ r : Fin 8, binaryForm r 0 = 0 := by
  decide +kernel

private theorem binary_form_mul : ∀ r x y : Fin 8,
    binaryForm r (parentMul 2 x y) = binaryForm r x + binaryForm r y := by
  decide +kernel

private noncomputable def binaryRep (i : Fin 5) : OrderEightParent 2 →* BinaryPair where
  toFun x := Multiplicative.ofAdd
    (binaryForm (representativeRows i).1 x, binaryForm (representativeRows i).2 x)
  map_one' := by
    apply Multiplicative.toAdd.injective
    change (binaryForm (representativeRows i).1 0, binaryForm (representativeRows i).2 0) = (0, 0)
    rw [binary_form_zero, binary_form_zero]
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    change (binaryForm (representativeRows i).1 (parentMul 2 x y),
      binaryForm (representativeRows i).2 (parentMul 2 x y)) =
      (binaryForm (representativeRows i).1 x + binaryForm (representativeRows i).1 y,
        binaryForm (representativeRows i).2 x + binaryForm (representativeRows i).2 y)
    exact Prod.ext (binary_form_mul (representativeRows i).1 x y)
      (binary_form_mul (representativeRows i).2 x y)

private noncomputable def binaryAut (r s : Fin 8) : OrderEightParent 2 ≃* OrderEightParent 2 :=
  { Equiv.ofBijective (binaryCoordinate r s)
      (Finite.injective_iff_bijective.mp (binary_coordinate_injective r s)) with
    map_mul' := binary_coordinate_mul r s }

private theorem binary_form_complete (f : Fin 8 → ZMod 2)
    (hf : ∀ x y, f (parentMul 2 x y) = f x + f y) :
    ∃ r : Fin 8, ∀ x, f x = binaryForm r x := by
  obtain ⟨n, hn, h⟩ := character_code_complete 2 f hf
  have hl : ∀ n ∈ characterCodes 2, n ∈ List.ofFn elementaryCode := by decide +kernel
  obtain ⟨r, hr⟩ := List.mem_ofFn.mp (hl n hn)
  exact ⟨r, fun x => by simpa only [binaryForm, hr] using h x⟩

private theorem binary_pair_representatives (φ : OrderEightParent 2 →* BinaryPair) :
    ∃ (i : Fin 5) (e : OrderEightParent 2 ≃* OrderEightParent 2),
      φ = (binaryRep i).comp e.toMonoidHom := by
  let f (x : Fin 8) := (φ x).toAdd.1
  let h (x : Fin 8) := (φ x).toAdd.2
  obtain ⟨r, hr⟩ := binary_form_complete f fun x y =>
    congrArg (fun a : BinaryPair => a.toAdd.1) (φ.map_mul x y)
  obtain ⟨s, hs⟩ := binary_form_complete h fun x y =>
    congrArg (fun a : BinaryPair => a.toAdd.2) (φ.map_mul x y)
  refine ⟨representativeIndex r s, binaryAut r s, ?_⟩
  apply MonoidHom.ext
  intro x
  apply Multiplicative.toAdd.injective
  change (f x, h x) =
    (binaryForm (representativeRows (representativeIndex r s)).1 (binaryCoordinate r s x),
      binaryForm (representativeRows (representativeIndex r s)).2 (binaryCoordinate r s x))
  exact (Prod.ext (hr x) (hs x)).trans (binary_coordinate_rep r s x)

/-- Five maps cover the actions from the elementary group of order eight
when the target elements squaring to one form a prescribed Klein four group. -/
theorem exists_order_eight_elementary_action_reps {A : Type*} [Group A]
    (ι : Multiplicative (ZMod 2 × ZMod 2) →* A) (hi : Function.Injective ι)
    (hcover : ∀ a : A, a ^ 2 = 1 → ∃ b, ι b = a) :
    ∃ rep : Fin 5 → (OrderEightParent 2 →* A),
      ∀ φ : OrderEightParent 2 →* A,
        ∃ (i : Fin 5) (e : OrderEightParent 2 ≃* OrderEightParent 2),
          φ = (rep i).comp e.toMonoidHom := by
  classical
  refine ⟨fun i => ι.comp (binaryRep i), fun φ => ?_⟩
  have hsq : ∀ x : Fin 8, parentMul 2 x x = 0 := by decide +kernel
  have hx (x : OrderEightParent 2) : φ x ^ 2 = 1 := by
    have hx2 : x ^ 2 = 1 := by
      rw [pow_two]
      exact hsq x
    rw [← map_pow, hx2, map_one]
  choose f hf using fun x : OrderEightParent 2 => hcover (φ x) (hx x)
  let ψ : OrderEightParent 2 →* BinaryPair :=
    { toFun := f
      map_one' := hi (by rw [hf, φ.map_one, ι.map_one])
      map_mul' := fun x y => hi (by rw [hf, φ.map_mul, ι.map_mul, hf, hf]) }
  obtain ⟨i, e, he⟩ := binary_pair_representatives ψ
  refine ⟨i, e, ?_⟩
  apply MonoidHom.ext
  intro x
  exact (hf x).symm.trans (congrArg (fun δ : OrderEightParent 2 →* BinaryPair => ι (δ x)) he)

/-- info: 'Erdos1160.exists_order_eight_elementary_action_reps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_order_eight_elementary_action_reps

end Erdos1160
