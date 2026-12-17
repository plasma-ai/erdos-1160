module

public import Erdos1160.HigmanNoncentralThirdLayerEightAbelianRelators

import Erdos1160.HigmanRankOneResidualCount

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private abbrev OmittedEightBottom {d : ℕ} (q : Idx d × Fin 3) : Prop :=
  q.1.val.1 < q.1.val.2 ∧ 2 ≤ q.1.val.1.val ∧ q.2 ≠ 0

private abbrev AbelianEightCode (d k : ℕ) :=
  (Idx d → Fin k → ZMod 2) × ({q : Idx d × Fin 3 // ¬ OmittedEightBottom q} → ZMod 2) ×
    (Fin 2 → Fin k → Fin 3 → ZMod 2) × (Fin k → Fin 3 → ZMod 2) × (Fin 2 → ZMod 2)

private def abelianEightCode {d k : ℕ} (hd : 2 ≤ d) (c : NoncentralEightRelatorData d k) :
    AbelianEightCode d k :=
  (fun p => (c.coeff p).1, fun q => (c.coeff q.val.1).2 q.val.2,
    fun i => c.action (fullActionEightOutside hd i), c.lowerSquare, c.baseSquare)

private theorem abelianEightCode_injective {d k s : ℕ} (hd : 2 ≤ d) :
    Function.Injective (fun c : {c : NoncentralEightRelatorData d k //
      FullActionAbelianNoncentralEightRelators s c} => abelianEightCode hd c.val) := by
  intro a b h
  apply Subtype.ext
  have hw (p : Idx d) : (a.val.coeff p).1 = (b.val.coeff p).1 :=
    congrArg (fun c : AbelianEightCode d k => c.1 p) h
  have hsq : a.val.lowerSquare = b.val.lowerSquare :=
    congrArg (fun c : AbelianEightCode d k => c.2.2.2.1) h
  have hzsq : a.val.baseSquare = b.val.baseSquare :=
    congrArg (fun c : AbelianEightCode d k => c.2.2.2.2) h
  have hzact : a.val.baseAction = b.val.baseAction :=
    funext fun i => funext fun j => (a.property.1.1 i j).trans (b.property.1.1 i j).symm
  have hlow : a.val.lowerComm = b.val.lowerComm :=
    funext fun q => (a.property.1.2.1 q).trans (b.property.1.2.1 q).symm
  have hact : a.val.action = b.val.action := by
    funext i j l
    by_cases hi : i.val < 2
    · let i' : Fin 2 := ⟨i.val, hi⟩
      have he : fullActionEightOutside hd i' = i := Fin.ext rfl
      have h' := congrArg (fun c : AbelianEightCode d k => c.2.2.1 i' j l) h
      change a.val.action (fullActionEightOutside hd i') j l =
        b.val.action (fullActionEightOutside hd i') j l at h'
      rwa [he] at h'
    · have hi' : 2 ≤ i.val := Nat.le_of_not_gt hi
      exact (a.property.1.2.2.2 i j l hi' (by simp)).trans
        (b.property.1.2.2.2 i j l hi' (by simp)).symm
  have hrecovered (p : FullActionEightStrictPair d) (i : Fin 2) :
      noncentralEightStrictBit a.val p i = noncentralEightStrictBit b.val p i := by
    simp only [noncentralEightStrictBit, eightMixedExponent, hw, hact, hzsq]
  have hcoeff : a.val.coeff = b.val.coeff := by
    funext p
    refine Prod.ext (hw p) ?_
    funext l
    by_cases hdrop : OmittedEightBottom (p, l)
    · let q : FullActionEightStrictPair d := ⟨p, hdrop.1, hdrop.2.1⟩
      let j := l.pred hdrop.2.2
      have hj : j.succ = l := Fin.succ_pred l _
      rw [← hj]
      exact (a.property.2 q j).trans ((hrecovered q j).trans (b.property.2 q j).symm)
    · exact congrArg (fun c : AbelianEightCode d k => c.2.1 ⟨(p, l), hdrop⟩) h
  cases a with
  | mk a ha =>
    cases b with
    | mk b hb =>
      cases a
      cases b
      simp only at hcoeff hsq hlow hact hzact hzsq
      cases hcoeff
      cases hsq
      cases hlow
      cases hact
      cases hzact
      cases hzsq
      rfl

private def eightStrictPairEquivRankOne {d : ℕ} (hd : 2 ≤ d) :
    FullActionEightStrictPair d ≃ RankOneHPair (d - 1) := by
  let down (i : Fin d) (hi : 2 ≤ i.val) : Fin (d - 1) := ⟨i.val - 1, by have := i.isLt; omega⟩
  let up (i : Fin (d - 1)) : Fin d := ⟨i.val + 1, by have := i.isLt; omega⟩
  have hright (p : FullActionEightStrictPair d) : 2 ≤ p.val.val.2.val :=
    p.property.2.trans p.val.property
  have hdown (p : FullActionEightStrictPair d) :
      down p.val.val.1 p.property.2 < down p.val.val.2 (hright p) := by
    change p.val.val.1.val - 1 < p.val.val.2.val - 1
    have h : p.val.val.1.val < p.val.val.2.val := p.property.1
    have := p.property.2
    omega
  have hup (p : RankOneHPair (d - 1)) : up p.val.val.1 < up p.val.val.2 := by
    change p.val.val.1.val + 1 < p.val.val.2.val + 1
    exact Nat.add_lt_add_right p.property.1 _
  refine
    { toFun := fun p => ⟨⟨(down p.val.val.1 p.property.2, down p.val.val.2 (hright p)), (hdown p).le⟩,
        hdown p, by have := p.property.2; change 0 < p.val.val.1.val - 1; omega⟩
      invFun := fun p => ⟨⟨(up p.val.val.1, up p.val.val.2), (hup p).le⟩,
        hup p, by have := p.property.2; change 2 ≤ p.val.val.1.val + 1; omega⟩
      left_inv := fun p => ?_
      right_inv := fun p => ?_ }
  · apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · change p.val.val.1.val - 1 + 1 = p.val.val.1.val
      have := p.property.2
      omega
    · change p.val.val.2.val - 1 + 1 = p.val.val.2.val
      have := hright p
      omega
  · apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (Fin.ext (Nat.add_sub_cancel _ _)) (Fin.ext (Nat.add_sub_cancel _ _))

private theorem card_omittedEightBottom {d : ℕ} (hd : 2 ≤ d) :
    Nat.card {q : Idx d × Fin 3 // OmittedEightBottom q} = 2 * (d - 2).choose 2 := by
  let e : {q : Idx d × Fin 3 // OmittedEightBottom q} ≃ FullActionEightStrictPair d × Fin 2 :=
    { toFun := fun q => (⟨q.val.1, q.property.1, q.property.2.1⟩, q.val.2.pred q.property.2.2)
      invFun := fun q => ⟨(q.1.val, q.2.succ), q.1.property.1, q.1.property.2, Fin.succ_ne_zero _⟩
      left_inv := fun q => Subtype.ext (Prod.ext rfl (Fin.succ_pred q.val.2 q.property.2.2))
      right_inv := fun q => Prod.ext (Subtype.ext rfl) (Fin.pred_succ q.2 (h := Fin.succ_ne_zero _)) }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_fin, Nat.card_congr (eightStrictPairEquivRankOne hd),
    Nat.card_eq_fintype_card, card_rankOneHPair, Nat.sub_sub, Nat.mul_comm]

private theorem card_retainedEightBottom {d : ℕ} (hd : 2 ≤ d) :
    Nat.card {q : Idx d × Fin 3 // ¬ OmittedEightBottom q} =
      (d * (d + 1) / 2) * 3 - 2 * (d - 2).choose 2 := by
  classical
  have h := Nat.card_congr (Equiv.sumCompl (OmittedEightBottom (d := d)))
  rw [Nat.card_sum, card_omittedEightBottom hd, Nat.card_prod, Nat.card_fin,
    Nat.card_eq_fintype_card (α := Idx d), card_idx] at h
  omega

/-- Count the full-action charts with abelian second layer and a fixed
normalized mixed rank. -/
theorem gWith_fullActionAbelianNoncentralEightChart_le {d k s : ℕ} (hd : 2 ≤ d) :
    gWith (HasFullActionAbelianNoncentralEightChart d k s) (2 ^ ((3 + k) + d)) ≤
      2 ^ ((k + 3) * (d * (d + 1) / 2) + 9 * k + 2 - 2 * (d - 2).choose 2) := by
  let X := {c : NoncentralEightRelatorData d k // FullActionAbelianNoncentralEightRelators s c}
  let D := d * (d + 1) / 2
  let S := 2 * (d - 2).choose 2
  let F (c : X) := abelianEightCode hd c.val
  have hF : Function.Injective F := abelianEightCode_injective hd
  let _ : Finite X := Finite.of_injective F hF
  have hS : S ≤ D * 3 := by
    have h := Finite.card_subtype_le (OmittedEightBottom (d := d))
    rw [card_omittedEightBottom hd, Nat.card_prod, Nat.card_fin,
      Nat.card_eq_fintype_card (α := Idx d), card_idx] at h
    exact h
  calc
    _ ≤ Nat.card X := gWith_noncentralEightChart_le (FullActionAbelianNoncentralEightRelators s)
    _ ≤ Nat.card (AbelianEightCode d k) := Nat.card_le_card_of_injective F hF
    _ = (2 ^ k) ^ D * (2 ^ (D * 3 - S) * (((2 ^ 3) ^ k) ^ 2 * ((2 ^ 3) ^ k * 2 ^ 2))) := by
      simp only [AbelianEightCode, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod,
        Nat.card_eq_fintype_card (α := Idx d), card_idx, card_retainedEightBottom hd, D, S]
    _ = _ := by
      simp only [← pow_mul, ← pow_add]
      congr 1
      change k * D + (D * 3 - S + (3 * k * 2 + (3 * k + 2))) = (k + 3) * D + 9 * k + 2 - S
      rw [Nat.add_mul k 3 D, Nat.mul_comm 3 D]
      omega

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_fullActionAbelianNoncentralEightChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_fullActionAbelianNoncentralEightChart_le
