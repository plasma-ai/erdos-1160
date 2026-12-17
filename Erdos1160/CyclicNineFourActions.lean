module

public import Erdos1160.CyclicPrimePowerAction
import Mathlib.Data.Set.Card

/-!
# Actions of groups of order four on the cyclic group of order nine

A cyclic complement has one generator and a Klein complement has two.
The relevant roots of unity in the automorphism group are determined
by their values in the unit group modulo nine.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

private abbrev Nine := Multiplicative (ZMod 9)
private abbrev Four := Multiplicative (ZMod 4)
private abbrev Klein := Multiplicative (ZMod 2 × ZMod 2)

private abbrev Roots (n : ℕ) := {a : MulAut Nine // a ^ n = 1}

private noncomputable def automorphismUnits : MulAut Nine ≃* (ZMod 9)ˣ := by
  have hcard : Nat.card Nine = 9 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  exact cast (congrArg (fun n => MulAut Nine ≃* (ZMod n)ˣ) hcard)
    (IsCyclic.mulAutMulEquiv Nine)

private theorem roots_finite (n : ℕ) : Finite (Roots n) :=
  Finite.of_injective (fun a : Roots n => automorphismUnits a.val)
    (fun _ _ h => Subtype.ext (automorphismUnits.injective h))

private theorem card_roots_le_two (n : ℕ)
    (hroots : ∀ x : ZMod 9, x ^ n = 1 → x = 1 ∨ x = -1) :
    Nat.card (Roots n) ≤ 2 := by
  let target : Set (ZMod 9) := {1, -1}
  let encode (a : Roots n) : target := ⟨automorphismUnits a.val, by
    have hu := congrArg automorphismUnits a.property
    rw [map_pow, map_one] at hu
    have hval : (automorphismUnits a.val : ZMod 9) ^ n = 1 := congrArg Units.val hu
    simpa only [target, Set.mem_insert_iff, Set.mem_singleton_iff] using
      hroots (automorphismUnits a.val : ZMod 9) hval⟩
  have hinj : Function.Injective encode := by
    intro a b h
    exact Subtype.ext (automorphismUnits.injective (Units.ext (congrArg Subtype.val h)))
  calc
    _ ≤ Nat.card target := Nat.card_le_card_of_injective encode hinj
    _ = 2 := Set.ncard_pair (by decide : (1 : ZMod 9) ≠ -1)

private theorem card_square_roots_le_two : Nat.card (Roots 2) ≤ 2 :=
  card_roots_le_two 2 fun x hx =>
    zmod_odd_prime_pow_square_roots_one Nat.prime_three (by decide) (by decide : 0 < 2)
      x (by simpa only [pow_two] using hx)

private def cyclicGenerator : Four := Multiplicative.ofAdd (1 : ZMod 4)

private theorem cyclic_generator_powers : ∀ x : Four, ∃ i : Fin 4, x = cyclicGenerator ^ (i : ℕ) := by
  have h : ∀ x : ZMod 4, ∃ i : Fin 4,
      x = Multiplicative.toAdd (cyclicGenerator ^ (i : ℕ)) := by decide +kernel
  exact fun x => h (Multiplicative.toAdd x)

/-- At most two actions of the cyclic group of order four on the cyclic group of order nine exist. -/
theorem card_four_actions_on_cyclic_nine_le :
    Nat.card (Multiplicative (ZMod 4) →* MulAut (Multiplicative (ZMod 9))) ≤ 2 := by
  let : Finite (Roots 4) := roots_finite 4
  let encode (f : Four →* MulAut Nine) : Roots 4 :=
    ⟨f cyclicGenerator, by rw [← map_pow, show cyclicGenerator ^ 4 = 1 by decide, map_one]⟩
  have hinj : Function.Injective encode := by
    intro f h he
    have hgen : f cyclicGenerator = h cyclicGenerator := congrArg Subtype.val he
    apply MonoidHom.ext
    intro x
    obtain ⟨i, rfl⟩ := cyclic_generator_powers x
    rw [map_pow, map_pow, hgen]
  exact (Nat.card_le_card_of_injective encode hinj).trans (card_roots_le_two 4 (by decide +kernel))

private def first : Klein := Multiplicative.ofAdd ((1 : ZMod 2), 0)
private def second : Klein := Multiplicative.ofAdd ((0 : ZMod 2), 1)

private theorem klein_generator_cases : ∀ x : Klein, x = 1 ∨ x = first ∨ x = second ∨
    x = first * second := by
  have h : ∀ x : ZMod 2 × ZMod 2, x = Multiplicative.toAdd (1 : Klein) ∨
      x = Multiplicative.toAdd first ∨ x = Multiplicative.toAdd second ∨
      x = Multiplicative.toAdd (first * second) := by decide +kernel
  exact fun x => h (Multiplicative.toAdd x)

/-- At most four actions of the Klein four-group on the cyclic group of order nine exist. -/
theorem card_klein_actions_on_cyclic_nine_le :
    Nat.card (Multiplicative (ZMod 2 × ZMod 2) →* MulAut (Multiplicative (ZMod 9))) ≤ 4 := by
  let : Finite (Roots 2) := roots_finite 2
  let encode (f : Klein →* MulAut Nine) : Roots 2 × Roots 2 :=
    (⟨f first, by rw [← map_pow, show first ^ 2 = 1 by decide, map_one]⟩,
     ⟨f second, by rw [← map_pow, show second ^ 2 = 1 by decide, map_one]⟩)
  have hinj : Function.Injective encode := by
    intro f h he
    have hfirst : f first = h first := congrArg (fun c : Roots 2 × Roots 2 => c.1.val) he
    have hsecond : f second = h second := congrArg (fun c : Roots 2 × Roots 2 => c.2.val) he
    apply MonoidHom.ext
    intro x
    rcases klein_generator_cases x with rfl | rfl | rfl | rfl
    · rw [map_one, map_one]
    · exact hfirst
    · exact hsecond
    · rw [map_mul, map_mul, hfirst, hsecond]
  calc
    _ ≤ Nat.card (Roots 2 × Roots 2) := Nat.card_le_card_of_injective encode hinj
    _ = Nat.card (Roots 2) * Nat.card (Roots 2) := Nat.card_prod _ _
    _ ≤ 4 := Nat.mul_le_mul card_square_roots_le_two card_square_roots_le_two

/-- info: 'Erdos1160.card_four_actions_on_cyclic_nine_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_four_actions_on_cyclic_nine_le

/-- info: 'Erdos1160.card_klein_actions_on_cyclic_nine_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_klein_actions_on_cyclic_nine_le

end Erdos1160
