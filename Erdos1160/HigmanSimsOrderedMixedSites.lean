module

public import Erdos1160.HigmanSimsPaidCurrentSites
public import Erdos1160.HigmanJacobiTriples
import all Erdos1160.HigmanChooseThreeCast
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith

/-!
# Count the selected mixed sites by strictly increasing triples
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- A selected mixed site specifies a strict defining pair and a third index
no larger than the second endpoint. Two increasing triples encode both orders
of the third index relative to the first endpoint. -/
theorem SimsCurrentSites.card_mixed_le_two_triples {n s : ℕ} {L : SimsWeightChartLayout n 1}
    (P : SimsCurrentSites L s) : Nat.card P.Mixed ≤ 2*(s+1).choose 3 := by
  classical
  let I := Fin (simsSelectedThirdPositions P.b).card
  let label (i : I) := simsSelectedThirdLabel P.b i
  let code (i : I) : JacobiTriple (s+1) ⊕ JacobiTriple (s+1) := by
    let a := P.a (label i).1
    let b := P.b (label i).1
    let k := (label i).2
    have ha : a < b := P.lt _
    have hk : k ≤ b := simsSelectedThirdLabel_selected P.b i
    by_cases h : k ≤ a
    · exact Sum.inl ⟨(k.castSucc, a.succ, b.succ),
        (show k.val < a.val+1 by omega), (show a.val+1 < b.val+1 by omega)⟩
    · exact Sum.inr ⟨(a.castSucc, k.castSucc, b.succ),
        (show a.val < k.val by omega), (show k.val < b.val+1 by omega)⟩
  let read : JacobiTriple (s+1) ⊕ JacobiTriple (s+1) → ℕ × ℕ × ℕ :=
    Sum.elim (fun t => (t.val.2.1.val-1, t.val.2.2.val-1, t.val.1.val))
      (fun t => (t.val.1.val, t.val.2.2.val-1, t.val.2.1.val))
  have hread (i : I) : read (code i) =
      ((P.a (label i).1).val, (P.b (label i).1).val, (label i).2.val) := by
    by_cases h : (label i).2 ≤ P.a (label i).1 <;> simp [code, read, h]
  have hinj : Function.Injective code := by
    intro i j hij
    have he := congrArg read hij
    rw [hread,hread] at he
    have ha : P.a (label i).1 = P.a (label j).1 := Fin.ext (congrArg Prod.fst he)
    have hb : P.b (label i).1 = P.b (label j).1 := Fin.ext (congrArg (fun u => u.2.1) he)
    have hk : (label i).2 = (label j).2 := Fin.ext (congrArg (fun u => u.2.2) he)
    have hp : (label i).1 = (label j).1 := P.distinct (by
      change (P.core (P.a (label i).1),P.core (P.b (label i).1)) =
        (P.core (P.a (label j).1),P.core (P.b (label j).1))
      rw [ha,hb])
    have hl : label i = label j := Prod.ext hp hk
    exact ((simsSelectedThirdPositions P.b).orderEmbOfFin rfl).injective (finProdFinEquiv.symm.injective hl)
  have hcard := Fintype.card_le_of_injective code hinj
  rw [P.card_mixed]
  apply (Nat.sub_le _ _).trans
  simpa only [I, Fintype.card_fin, Fintype.card_sum, card_jacobiTriple, two_mul] using hcard

/-- Polynomial form of the ordered mixed-site count. -/
theorem SimsCurrentSites.three_mul_card_mixed_le {n s : ℕ} {L : SimsWeightChartLayout n 1}
    (P : SimsCurrentSites L s) : 3*Nat.card P.Mixed ≤ 2*(s+1)*s.choose 2 := by
  have h := (Nat.cast_le (α := ℝ)).mpr P.card_mixed_le_two_triples
  push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,cast_choose_three] at h
  have hp : (3:ℝ)*Nat.card P.Mixed ≤ 2*((s:ℝ)+1)*(s.choose 2:ℕ) := by
    rw [Nat.cast_choose_two]; nlinarith only [h]
  exact_mod_cast hp

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.SimsCurrentSites.three_mul_card_mixed_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsCurrentSites.three_mul_card_mixed_le
