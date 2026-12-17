module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The wreath product by the cyclic group of order two

The nonidentity element exchanges the two factors. The elements whose
square is the identity are pairs of such elements in the base subgroup
and pairs of mutually inverse elements in its other coset.
-/

@[expose] public section

namespace Erdos1160

abbrev WreathTwoC2 := Multiplicative (ZMod 2)

/-- The nonidentity element of the cyclic group of order two. -/
def wreathTwoSwap : WreathTwoC2 := Multiplicative.ofAdd (1 : ZMod 2)

theorem wreathTwoSwap_ne_one : wreathTwoSwap ≠ 1 := by decide +kernel

@[simp]
theorem wreathTwoSwap_mul_self : wreathTwoSwap * wreathTwoSwap = 1 := by decide +kernel

theorem wreathTwo_c2_cases : ∀ g : WreathTwoC2, g = 1 ∨ g = wreathTwoSwap := by
  decide +kernel

/-- The nonidentity element acts on a pair by exchanging its coordinates. -/
def wreathSwapAction (H : Type*) [Group H] : WreathTwoC2 →* MulAut (H × H) where
  toFun g := if g = 1 then 1 else MulEquiv.prodComm
  map_one' := ite_eq_left rfl
  map_mul' g h := by
    rcases wreathTwo_c2_cases g with rfl | rfl
    · simp
    · rcases wreathTwo_c2_cases h with rfl | rfl
      · simp
      · rw [wreathTwoSwap_mul_self, ite_eq_left rfl, ite_eq_right wreathTwoSwap_ne_one]
        exact MulEquiv.ext (fun _ => rfl)

@[simp]
theorem wreathSwapAction_swap {H : Type*} [Group H] (x : H × H) :
    wreathSwapAction H wreathTwoSwap x = (x.2, x.1) := by
  change (if wreathTwoSwap = 1 then (1 : MulAut (H × H)) else MulEquiv.prodComm) x = _
  rw [ite_eq_right wreathTwoSwap_ne_one]
  rfl

/-- The wreath product of a group by the cyclic group of order two. -/
abbrev WreathTwo (H : Type*) [Group H] := (H × H) ⋊[wreathSwapAction H] WreathTwoC2

theorem card_wreathTwo (H : Type*) [Group H] :
    Nat.card (WreathTwo H) = 2 * Nat.card H ^ 2 := by
  have hC2 : Nat.card WreathTwoC2 = 2 := (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 2)
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, Nat.card_prod, hC2, pow_two, mul_comm]

variable {H : Type*} [Group H]

theorem wreathTwo_one_sq (a b : H) :
    (⟨(a, b), 1⟩ : WreathTwo H) ^ 2 = ⟨(a ^ 2, b ^ 2), 1⟩ := by
  rw [pow_two, SemidirectProduct.mul_def]
  change (⟨(a, b) * wreathSwapAction H 1 (a, b), (1 : WreathTwoC2) * 1⟩ : WreathTwo H) = _
  rw [map_one, MulAut.one_apply, one_mul]
  simp only [pow_two]
  rfl

theorem wreathTwo_swap_sq (a b : H) :
    (⟨(a, b), wreathTwoSwap⟩ : WreathTwo H) ^ 2 = ⟨(a * b, b * a), 1⟩ := by
  rw [pow_two, SemidirectProduct.mul_def]
  change (⟨(a, b) * wreathSwapAction H wreathTwoSwap (a, b), wreathTwoSwap * wreathTwoSwap⟩ :
    WreathTwo H) = _
  rw [wreathSwapAction_swap, wreathTwoSwap_mul_self]
  rfl

private theorem wreathTwo_one_sq_eq_one (a b : H) :
    (⟨(a, b), 1⟩ : WreathTwo H) ^ 2 = 1 ↔ a ^ 2 = 1 ∧ b ^ 2 = 1 := by
  rw [wreathTwo_one_sq]
  constructor
  · intro h
    exact ⟨congrArg (fun z : WreathTwo H => z.left.1) h, congrArg (fun z : WreathTwo H => z.left.2) h⟩
  · rintro ⟨ha, hb⟩
    rw [ha, hb]
    rfl

private theorem wreathTwo_swap_sq_eq_one (a b : H) :
    (⟨(a, b), wreathTwoSwap⟩ : WreathTwo H) ^ 2 = 1 ↔ b = a⁻¹ := by
  rw [wreathTwo_swap_sq]
  constructor
  · intro h
    exact eq_inv_of_mul_eq_one_right (congrArg (fun z : WreathTwo H => z.left.1) h)
  · rintro rfl
    rw [mul_inv_cancel, inv_mul_cancel]
    rfl

private abbrev SquareOne (G : Type*) [Group G] := {x : G // x ^ 2 = 1}

private def wreathTwoSquareEquiv (H : Type*) [Group H] :
    (SquareOne H × SquareOne H) ⊕ H ≃ SquareOne (WreathTwo H) where
  toFun
    | .inl (a, b) => ⟨⟨(a, b), 1⟩, (wreathTwo_one_sq_eq_one a.val b.val).2 ⟨a.2, b.2⟩⟩
    | .inr a => ⟨⟨(a, a⁻¹), wreathTwoSwap⟩, (wreathTwo_swap_sq_eq_one a a⁻¹).2 rfl⟩
  invFun := fun ⟨⟨(a, b), c⟩, ha⟩ => if h : c = 1 then
    let hp := (wreathTwo_one_sq_eq_one a b).1 (h ▸ ha)
    .inl (⟨a, hp.1⟩, ⟨b, hp.2⟩)
    else .inr a
  left_inv := by
    rintro (⟨a, b⟩ | a)
    · simp only [dite_true]
    · simp only [wreathTwoSwap_ne_one, dite_false]
  right_inv := by
    rintro ⟨⟨⟨a, b⟩, c⟩, h⟩
    rcases wreathTwo_c2_cases c with rfl | rfl
    · simp only [dite_true]
    · obtain rfl := (wreathTwo_swap_sq_eq_one a b).1 h
      simp only [wreathTwoSwap_ne_one, dite_false]

/-- The two cosets contribute the square of the count in the base group
and the order of the base group, respectively. -/
theorem card_square_eq_one_wreathTwo (H : Type*) [Group H] [Finite H] :
    Nat.card {x : WreathTwo H // x ^ 2 = 1} = Nat.card {x : H // x ^ 2 = 1} ^ 2 + Nat.card H := by
  rw [← Nat.card_congr (wreathTwoSquareEquiv H), Nat.card_sum, Nat.card_prod, pow_two]

end Erdos1160

/-- info: 'Erdos1160.card_wreathTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_wreathTwo

/-- info: 'Erdos1160.card_square_eq_one_wreathTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_square_eq_one_wreathTwo
