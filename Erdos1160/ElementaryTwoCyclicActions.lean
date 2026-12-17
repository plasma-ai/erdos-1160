module

public import Erdos1160.CyclicPrimePowerAction
public import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi

/-!
# Elementary abelian actions on cyclic groups of odd prime-power order

An action is determined by its restrictions to the individual order-two
coordinates, each of which contributes at most two choices.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160

private def coordinate {d : ℕ} (i : Fin d) :
    Multiplicative (ZMod 2) →* Multiplicative (Fin d → ZMod 2) where
  toFun a := Multiplicative.ofAdd (fun j => if j = i then a.toAdd else 0)
  map_one' := by
    apply Multiplicative.toAdd.injective
    funext j
    change (if j = i then (0 : ZMod 2) else 0) = 0
    simp
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    funext j
    change (if j = i then a.toAdd + b.toAdd else 0) =
      (if j = i then a.toAdd else 0) + (if j = i then b.toAdd else 0)
    by_cases h : j = i <;> simp [h]

/-- Restriction to the coordinate subgroups determines an action of an elementary
abelian two-group. -/
private theorem elementary_two_hom_injective {d : ℕ} {G : Type*} [Monoid G] :
    Function.Injective
      (fun f : Multiplicative (Fin d → ZMod 2) →* G => fun i : Fin d => f.comp (coordinate i)) := by
  intro f g h
  apply MonoidHom.ext
  intro x
  have hx : (List.ofFn fun i : Fin d => coordinate i (Multiplicative.ofAdd (x.toAdd i))).prod = x := by
    rw [List.prod_ofFn]
    apply Multiplicative.toAdd.injective
    rw [toAdd_prod]
    change (∑ i : Fin d, fun j => if j = i then x.toAdd i else 0) = x.toAdd
    funext j
    simp [Finset.sum_apply]
  rw [← hx, map_list_prod, map_list_prod]
  simp only [List.map_ofFn]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  exact DFunLike.congr_fun (congrFun h i) (Multiplicative.ofAdd (x.toAdd i))

/-- The rank-`d` elementary abelian two-group has at most `2^d` actions on a cyclic
group of odd prime-power order. -/
theorem card_elementary_two_actions_on_cyclic_prime_pow_le (d : ℕ) {p r : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hr : 0 < r) :
    Nat.card (Multiplicative (Fin d → ZMod 2) →*
      MulAut (Multiplicative (ZMod (p ^ r)))) ≤ 2 ^ d := by
  let K := Multiplicative (ZMod (p ^ r))
  let : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : Finite K := inferInstanceAs (Finite (ZMod (p ^ r)))
  let : Finite (MulAut K) :=
    Finite.of_injective (fun e : MulAut K => (e : K → K)) DFunLike.coe_injective
  let : Finite (Multiplicative (ZMod 2)) := inferInstanceAs (Finite (ZMod 2))
  let A := Multiplicative (ZMod 2) →* MulAut K
  let : Finite A :=
    Finite.of_injective (fun f : A => (f : Multiplicative (ZMod 2) → MulAut K))
      DFunLike.coe_injective
  calc
    _ ≤ Nat.card (Fin d → A) := Nat.card_le_card_of_injective _ elementary_two_hom_injective
    _ = Nat.card A ^ d := by rw [Nat.card_fun, Nat.card_fin]
    _ ≤ 2 ^ d := Nat.pow_le_pow_left (card_cyclic_prime_pow_actions_le hp hp2 hr) d

/-- There are at most eight actions of the elementary abelian group of order eight
on the cyclic group of order twenty-five. -/
theorem card_elementary_eight_actions_on_cyclic_twenty_five_le :
    Nat.card (Multiplicative (Fin 3 → ZMod 2) →* MulAut (Multiplicative (ZMod 25))) ≤ 8 :=
  card_elementary_two_actions_on_cyclic_prime_pow_le 3 Nat.prime_five (by decide) (r := 2) (by decide)

local notation "ElementaryEight" => Multiplicative (Fin 3 → ZMod 2)
local notation "CyclicTwentyFive" => Multiplicative (ZMod 25)

/-- The cyclic-kernel branch has a family of at most eight action representatives. -/
theorem exists_order_two_hundred_elementary_cyclic_action_representatives :
    ∃ A : Type, ∃ _ : Finite A, ∃ rep : A → (ElementaryEight →* MulAut CyclicTwentyFive),
      Nat.card A ≤ 8 ∧ ∀ φ : ElementaryEight →* MulAut CyclicTwentyFive, ∃ i,
        Nonempty (CyclicTwentyFive ⋊[φ] ElementaryEight ≃*
          CyclicTwentyFive ⋊[rep i] ElementaryEight) := by
  let : Finite CyclicTwentyFive := inferInstanceAs (Finite (ZMod 25))
  let : Finite ElementaryEight := inferInstanceAs (Finite (Fin 3 → ZMod 2))
  let : Finite (MulAut CyclicTwentyFive) := Finite.of_injective
    (fun e : MulAut CyclicTwentyFive => (e : CyclicTwentyFive → CyclicTwentyFive))
    DFunLike.coe_injective
  let : Finite (ElementaryEight →* MulAut CyclicTwentyFive) := Finite.of_injective
    (fun f : ElementaryEight →* MulAut CyclicTwentyFive => (f : ElementaryEight → MulAut CyclicTwentyFive))
    DFunLike.coe_injective
  exact ⟨_, inferInstance, id, card_elementary_eight_actions_on_cyclic_twenty_five_le,
    fun φ => ⟨φ, ⟨MulEquiv.refl _⟩⟩⟩

/-- info: 'Erdos1160.card_elementary_eight_actions_on_cyclic_twenty_five_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_elementary_eight_actions_on_cyclic_twenty_five_le

end Erdos1160
