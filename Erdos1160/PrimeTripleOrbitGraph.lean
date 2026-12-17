module

public import Erdos1160.PrimeTripleOrbitTrace
public import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.Group.Action.Prod

/-! # The rank-three action of degree 112 and subdegrees 37 and 74 -/

@[expose] public section

open MulAction

namespace Erdos1160

/-- An action with subdegrees 37 and 74 on 112 points induces the forbidden
strongly regular graph when the ordered pair stabilizers have sizes four and two. -/
theorem false_of_112_suborbits {G X : Type*} [Group G] [Finite G] [Finite X]
    [MulAction G X] [IsPretransitive G X] (x y z : X)
    (hX : Nat.card X = 112) (hy : x ≠ y)
    (hY : Nat.card (orbit (stabilizer G x) y) = 37)
    (hfour : Nat.card (stabilizer G (x, y)) = 4)
    (htwo : Nat.card (stabilizer G (x, z)) = 2)
    (hcases : ∀ v : X, v = x ∨ v ∈ orbit (stabilizer G x) y ∨ v ∈ orbit (stabilizer G x) z) :
    False := by
  classical
  let : Fintype X := Fintype.ofFinite _
  let R (a b : X) := a ≠ b ∧ Nat.card (stabilizer G (a, b)) = 4
  have hsymm (a b : X) : R a b → R b a := by
    rintro ⟨hne, hc⟩
    have he : stabilizer G (a, b) = stabilizer G (b, a) := by
      ext g
      change (g • a, g • b) = (a, b) ↔ (g • b, g • a) = (b, a)
      simp only [Prod.mk.injEq, and_comm]
    exact ⟨hne.symm, he ▸ hc⟩
  let D : SimpleGraph X := { Adj := R, symm := ⟨hsymm⟩, loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hmove (g : G) (a b : X) : D.Adj a b ↔ D.Adj (g • a) (g • b) := by
    have hc := Nat.card_congr (stabilizerEquivStabilizer (G := G) (g := g)
      (a := (a, b)) (b := (g • a, g • b)) rfl).toEquiv
    change a ≠ b ∧ _ ↔ g • a ≠ g • b ∧ _
    simp only [hc, ne_eq, smul_left_cancel_iff]
  have hyes : D.Adj x y := ⟨hy, hfour⟩
  have hno : ¬ D.Adj x z := fun h => (by omega : ¬ (2 : ℕ) = 4) (htwo.symm.trans h.2)
  have horb (v : X) : D.Adj x v ↔ v ∈ orbit (stabilizer G x) y := by
    constructor
    · intro hv
      rcases hcases v with rfl | h | ⟨g, rfl⟩
      · exact (D.loopless.irrefl _ hv).elim
      · exact h
      · exact (hno ((hmove g.val x z).mpr (g.property.symm ▸ hv))).elim
    · rintro ⟨g, rfl⟩
      change D.Adj x (g.val • y)
      simpa only [show g.val • x = x from g.property] using (hmove g.val x y).mp hyes
  have hpairs (a b : X) (hne : a ≠ b) :
      (∃ g : G, g • x = a ∧ g • y = b) ∨ (∃ g : G, g • x = a ∧ g • z = b) := by
    obtain ⟨g, rfl⟩ := exists_smul_eq G x a
    rcases hcases (g⁻¹ • b) with h | ⟨k, hk⟩ | ⟨k, hk⟩
    · exact (hne (by rw [← h, smul_inv_smul])).elim
    · left
      exact ⟨g * k.val, by rw [mul_smul, show k.val • x = x from k.property],
        by rw [mul_smul, show k.val • y = g⁻¹ • b from hk, smul_inv_smul]⟩
    · right
      exact ⟨g * k.val, by rw [mul_smul, show k.val • x = x from k.property],
        by rw [mul_smul, show k.val • z = g⁻¹ • b from hk, smul_inv_smul]⟩
  have hcommon (g : G) (a b : X) :
      Fintype.card (D.commonNeighbors a b) = Fintype.card (D.commonNeighbors (g • a) (g • b)) :=
    Fintype.card_congr (Equiv.subtypeEquiv (MulAction.toPermHom G X g) fun u =>
      (hmove g a u).and (hmove g b u))
  apply not_isSRGWith_112_37 D (Fintype.card (D.commonNeighbors x y))
    (Fintype.card (D.commonNeighbors x z))
  refine ⟨Nat.card_eq_fintype_card.symm.trans hX, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨g, rfl⟩ := exists_smul_eq G x a
    rw [← D.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
    have e : D.neighborSet x ≃ D.neighborSet (g • x) :=
      Equiv.subtypeEquiv (MulAction.toPermHom G X g) (hmove g x)
    rw [← Nat.card_congr e]
    exact (Nat.card_congr (Equiv.subtypeEquivRight horb)).trans hY
  · intro a b hab
    rcases hpairs a b hab.ne with ⟨g, rfl, rfl⟩ | ⟨g, rfl, rfl⟩
    · exact (hcommon g x y).symm
    · exact (hno ((hmove g x z).mpr hab)).elim
  · intro a b hne hab
    rcases hpairs a b hne with ⟨g, rfl, rfl⟩ | ⟨g, rfl, rfl⟩
    · exact (hab ((hmove g x y).mp hyes)).elim
    · exact (hcommon g x z).symm

end Erdos1160
