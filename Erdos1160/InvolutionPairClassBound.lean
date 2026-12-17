module

public import Mathlib.GroupTheory.GroupAction.CardCommute
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group

@[expose] public section

namespace Erdos1160

/-- The square of the number of involutions is bounded by the number of commuting pairs. -/
theorem card_involutions_sq_le_card_classes_mul_card (G : Type*) [Group G] [Finite G] :
    Nat.card {x : G // orderOf x = 2} ^ 2 ≤ Nat.card (ConjClasses G) * Nat.card G := by
  classical
  let T := {x : G // orderOf x = 2}
  let s (g : G) := if h : ∃ a : G, a * g = g⁻¹ * a then h.choose else 1
  have hinv (a : T) : (a.val)⁻¹ = a.val := by
    have hh := pow_orderOf_eq_one a.val
    rw [a.property, pow_two] at hh
    exact inv_eq_of_mul_eq_one_left hh
  have hg (a b : T) : a.val * (a.val * b.val) = (a.val * b.val)⁻¹ * a.val := by
    have haa := pow_orderOf_eq_one a.val
    rw [a.property, pow_two] at haa
    rw [mul_inv_rev, hinv a, hinv b, ← mul_assoc, haa, one_mul, mul_assoc, haa, mul_one]
  let f (t : T × T) : {p : G × G // Commute p.1 p.2} := by
    let x := t.1.val * t.2.val
    have hh : ∃ a : G, a * x = x⁻¹ * a := ⟨t.1.val, hg t.1 t.2⟩
    have hs : s x * x = x⁻¹ * s x := by simpa only [s, dite_eq_left hh] using hh.choose_spec
    refine ⟨(x, (s x)⁻¹ * t.1.val), ?_⟩
    change x * ((s x)⁻¹ * t.1.val) = (s x)⁻¹ * t.1.val * x
    calc
      _ = (s x)⁻¹ * (s x * x) * (s x)⁻¹ * t.1.val := by group
      _ = (s x)⁻¹ * x⁻¹ * t.1.val := by rw [hs]; group
      _ = _ := by rw [mul_assoc, ← hg t.1 t.2, mul_assoc]
  have hfi : Function.Injective f := by
    rintro ⟨a, b⟩ ⟨c, d⟩ he
    have hprod : a.val * b.val = c.val * d.val := congrArg (fun t => t.val.1) he
    have hsecond : (s (a.val * b.val))⁻¹ * a.val = (s (c.val * d.val))⁻¹ * c.val :=
      congrArg (fun t => t.val.2) he
    rw [hprod] at hsecond
    have hac : a = c := Subtype.ext (mul_left_cancel hsecond)
    subst c
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel hprod))
  simpa only [Nat.card_prod, ← pow_two, card_comm_eq_card_conjClasses_mul_card] using Nat.card_le_card_of_injective f hfi

end Erdos1160
