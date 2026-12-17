module

public import Erdos1160.PrimeOrderGeneratorCensus
public import Erdos1160.PrimeSylowElements
public import Erdos1160.RepeatedSylowBinaryBudget
import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

open Subgroup MulAction

namespace Erdos1160

/-- If every marked pair generates, automorphisms act freely on the whole pair set. -/
theorem card_mulAut_dvd_generating_prime_pairs {S : Type} [Group S] [Finite S]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : ∀ P : Sylow p S, Nat.card P = p) (hq : ∀ Q : Sylow q S, Nat.card Q = q)
    (hg : ∀ x y : S, orderOf x = p → orderOf y = q → zpowers x ⊔ zpowers y = ⊤) :
    Nat.card (MulAut S) ∣ (Nat.card (Sylow p S)*(p-1))*(Nat.card (Sylow q S)*(q-1)) := by
  classical
  let A := MulAut S
  let X : SubMulAction A (S × S) := {
    carrier := {w | orderOf w.1 = p ∧ orderOf w.2 = q}
    smul_mem' := fun g w hw => ⟨(orderOf_injective g.toMonoidHom g.injective w.1).trans hw.1,
      (orderOf_injective g.toMonoidHom g.injective w.2).trans hw.2⟩ }
  have hs (w : X) : stabilizer A w = ⊥ := by
    apply le_bot_iff.mp
    intro g hg'
    have he := mem_stabilizer_iff.mp hg'
    let K := g.toMonoidHom.eqLocus (MonoidHom.id S)
    have hx : w.val.1 ∈ K := congrArg (fun z : X => z.val.1) he
    have hy : w.val.2 ∈ K := congrArg (fun z : X => z.val.2) he
    have ht : ⊤ ≤ K := (hg _ _ w.property.1 w.property.2) ▸ sup_le (zpowers_le.mpr hx) (zpowers_le.mpr hy)
    apply mem_bot.mpr
    exact MulEquiv.ext fun a => ht (mem_top a)
  let Ω := orbitRel.Quotient A X
  let := Fintype.ofFinite Ω
  let := Fintype.ofFinite X
  let e := selfEquivSigmaOrbitsQuotientStabilizer A X
  have hc := Nat.card_congr e
  rw [Nat.card_sigma] at hc
  have hbot : Nat.card (A ⧸ (⊥ : Subgroup A)) = Nat.card A := Nat.card_congr (QuotientGroup.quotientBot (G := A)).toEquiv
  simp only [hs,hbot,Finset.sum_const,Finset.card_univ,smul_eq_mul] at hc
  let e' : X ≃ {x : S // orderOf x = p} × {y : S // orderOf y = q} :=
    { toFun := fun w => (⟨w.val.1,w.property.1⟩,⟨w.val.2,w.property.2⟩)
      invFun := fun v => ⟨(v.1.val,v.2.val),v.1.property,v.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := (Nat.card_congr e').symm.trans hc
  rw [Nat.card_prod,Nat.le_antisymm (card_prime_order_elements_le_sylow_mul hp) (sylow_card_mul_pred_le_card_orderOf hp),
    Nat.le_antisymm (card_prime_order_elements_le_sylow_mul hq) (sylow_card_mul_pred_le_card_orderOf hq)] at h
  exact ⟨_,h.trans (Nat.mul_comm _ _)⟩

end Erdos1160
