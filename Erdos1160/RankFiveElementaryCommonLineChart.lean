module

public import Erdos1160.TwoActiveElementaryRankFiveJointExtension

/-!
# Normalizing rank-five charts with a common image line

Translating a passive lift in the two transverse coordinates clears the
common-line coordinate of its two active swaps independently.
-/

@[expose] public section

open CategoryTheory GroupExtension

namespace Erdos1160

local notation "N₈" => Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)

local instance rankFiveElementaryCommonLineFintype : Fintype N₈ := inferInstanceAs (Fintype (ZMod 2 × ZMod 2 × ZMod 2))
local instance rankFiveElementaryCommonLineDecidableEq : DecidableEq N₈ := inferInstanceAs (DecidableEq (ZMod 2 × ZMod 2 × ZMod 2))

/-- Fixed common-image-line markings permit both passive swap normalizations
at once. The resulting count uses nineteen bits. -/
theorem gWith_rank_five_elementary_common_line_chart_le {Q : Type} [CommGroup Q]
    (P : FiniteGrp.{0} → Prop) (n : ℕ) (α β : MulAut N₈)
    (hα : ∀ x : N₈, (α x).toAdd = (x.toAdd.1 + x.toAdd.2.2, x.toAdd.2))
    (hβ : ∀ x : N₈, (β x).toAdd = (x.toAdd.1 + x.toAdd.2.1, x.toAdd.2))
    (hQ : ∀ q : Q, q ^ 2 = 1)
    (hP : ∀ E : FiniteGrp.{0}, Nat.card E = n → P E →
      ∃ (S : GroupExtension N₈ E Q) (x : Fin 5 → E),
        Function.Bijective (elementaryExtensionWord S x) ∧
        S.conjAct (x 0) = α ∧ S.conjAct (x 1) = β ∧
        ∀ i : Fin 5, i ≠ 0 → i ≠ 1 → S.conjAct (x i) = 1) :
    gWith P n ≤ 2 ^ 19 := by
  have hαfix (x : N₈) : α x = x ↔ x.toAdd.2.2 = 0 := by
    constructor
    · intro he
      have h := congrArg (fun y : N₈ => y.toAdd.1) he
      change (α x).toAdd.1 = x.toAdd.1 at h
      rw [hα] at h
      exact add_left_cancel (h.trans (add_zero x.toAdd.1).symm)
    · intro h
      apply Multiplicative.toAdd.injective
      rw [hα, h, add_zero]
  have hβfix (x : N₈) : β x = x ↔ x.toAdd.2.1 = 0 := by
    constructor
    · intro he
      have h := congrArg (fun y : N₈ => y.toAdd.1) he
      change (β x).toAdd.1 = x.toAdd.1 at h
      rw [hβ] at h
      exact add_left_cancel (h.trans (add_zero x.toAdd.1).symm)
    · intro h
      apply Multiplicative.toAdd.injective
      rw [hβ, h, add_zero]
  have hαne : α ≠ 1 := by
    intro h
    let x : N₈ := Multiplicative.ofAdd (0, 0, 1)
    exact (by decide : (1 : ZMod 2) ≠ 0) ((hαfix x).mp (show α x = x by rw [h]; rfl))
  have hβne : β ≠ 1 := by
    intro h
    let x : N₈ := Multiplicative.ofAdd (0, 1, 0)
    exact (by decide : (1 : ZMod 2) ≠ 0) ((hβfix x).mp (show β x = x by rw [h]; rfl))
  let Rα : Set N₈ := {x | x.toAdd.1 = 0 ∧ x.toAdd.2.2 = 0}
  let Rβ : Set N₈ := {x | x.toAdd.1 = 0 ∧ x.toAdd.2.1 = 0}
  have hRA : Nat.card Rα ≤ 2 := by
    change Nat.card {x : N₈ // x.toAdd.1 = 0 ∧ x.toAdd.2.2 = 0} ≤ 2
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  have hRB : Nat.card Rβ ≤ 2 := by
    change Nat.card {x : N₈ // x.toAdd.1 = 0 ∧ x.toAdd.2.1 = 0} ≤ 2
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  have hcommon : Nat.card {x : N₈ // α x = x ∧ β x = x} ≤ 2 := by
    have he := Equiv.subtypeEquivRight fun x : N₈ => and_congr (hαfix x) (hβfix x)
    have hc : Nat.card {x : N₈ // x.toAdd.2.2 = 0 ∧ x.toAdd.2.1 = 0} ≤ 2 := by
      rw [Nat.card_eq_fintype_card]
      decide +kernel
    exact (Nat.card_congr he).trans_le hc
  have hnorm (b d : N₈) (hb : α b = b) (hd : β d = d) :
      ∃ c : N₈, c * (α c)⁻¹ * b ∈ Rα ∧ c * (β c)⁻¹ * d ∈ Rβ := by
    let c : N₈ := Multiplicative.ofAdd (0, d.toAdd.1, b.toAdd.1)
    have hb₀ := (hαfix b).mp hb
    have hd₀ := (hβfix d).mp hd
    refine ⟨c, ?_, ?_⟩
    · change (c.toAdd + -(α c).toAdd + b.toAdd).1 = 0 ∧
        (c.toAdd + -(α c).toAdd + b.toAdd).2.2 = 0
      rw [hα]
      change 0 + -(0 + b.toAdd.1) + b.toAdd.1 = 0 ∧ b.toAdd.1 + -b.toAdd.1 + b.toAdd.2.2 = 0
      simp [hb₀, CharTwo.add_self_eq_zero]
    · change (c.toAdd + -(β c).toAdd + d.toAdd).1 = 0 ∧
        (c.toAdd + -(β c).toAdd + d.toAdd).2.1 = 0
      rw [hβ]
      change 0 + -(0 + d.toAdd.1) + d.toAdd.1 = 0 ∧ d.toAdd.1 + -d.toAdd.1 + d.toAdd.2.1 = 0
      simp [hd₀, CharTwo.add_self_eq_zero]
  have hN : Nat.card N₈ = 8 := by
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  have hN2 : ∀ a : N₈, a ^ 2 = 1 := by decide +kernel
  exact gWith_joint_normalized_elementary_two_active_five_lifts_le P n hN hN2 α β hαne hβne
    hcommon Rα Rβ hRA hRB hnorm hQ hP

end Erdos1160

/-- info: 'Erdos1160.gWith_rank_five_elementary_common_line_chart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_rank_five_elementary_common_line_chart_le
