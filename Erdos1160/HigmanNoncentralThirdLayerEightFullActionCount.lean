module

public import Erdos1160.HigmanNoncentralThirdLayerEightChart
public import Erdos1160.BinaryAlternatingBasis

import Erdos1160.HigmanCount
import Mathlib.Logic.Equiv.Prod

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- The first two upper generators act on the third-layer quotient.
The lower form has `p` symplectic pairs, and the mixed action on the
radical and centralizer has rank `s`. -/
def FullActionNonabelianNoncentralEightRelators {d k : ℕ} (p s : ℕ)
    (c : NoncentralEightRelatorData d k) : Prop :=
  (∀ i j, c.baseAction i j = if i.val = j.val then 1 else 0) ∧
  (∀ q, c.lowerComm q = binaryAlternatingEntry p q.val.val.1.val q.val.val.2.val) ∧
  (∀ (q : Idx d) j, 2 ≤ q.val.1.val → j.val < 2 * p → (c.coeff q).1 j = 0) ∧
  (∀ i j l, 2 ≤ i.val → 2 * p ≤ j.val →
    c.action i j l = if l.val = 0 ∧ i.val - 2 = j.val - 2 * p ∧ i.val - 2 < s then 1 else 0)

/-- Groups with a full-action chart and the indicated normalized ranks. -/
def HasFullActionNonabelianNoncentralEightChart (d k p s : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ c : NoncentralEightRelatorData d k,
    FullActionNonabelianNoncentralEightRelators p s c ∧ Nonempty (NoncentralEightChart c G)

private abbrev UpperOmitted {d k : ℕ} (p : ℕ) (q : Idx d × Fin k) : Prop :=
  2 ≤ q.1.val.1.val ∧ q.2.val < 2 * p

private abbrev MixedOmitted {d k : ℕ} (p : ℕ) (q : Fin d × Fin k) : Prop :=
  2 ≤ q.1.val ∧ 2 * p ≤ q.2.val

private abbrev FullActionNoncentralEightCode (d k p : ℕ) :=
  ({q : Idx d × Fin k // ¬ UpperOmitted p q} → ZMod 2) ×
    (Idx d → Fin 3 → ZMod 2) ×
    ({q : Fin d × Fin k // ¬ MixedOmitted p q} → Fin 3 → ZMod 2) ×
    (Fin k → Fin 3 → ZMod 2) × (Fin 2 → ZMod 2)

private def fullActionChartCode {d k p : ℕ} (c : NoncentralEightRelatorData d k) :
    FullActionNoncentralEightCode d k p :=
  ((fun q => (c.coeff q.val.1).1 q.val.2), (fun q => (c.coeff q).2),
    (fun q => c.action q.val.1 q.val.2), c.lowerSquare, c.baseSquare)

private theorem fullActionChartCode_injective {d k p s : ℕ} :
    Function.Injective (fun c : {c : NoncentralEightRelatorData d k //
      FullActionNonabelianNoncentralEightRelators p s c} => fullActionChartCode (p := p) c.val) := by
  intro a b h
  apply Subtype.ext
  have hu := congrArg (fun c : FullActionNoncentralEightCode d k p => c.1) h
  have hbase := congrArg (fun c : FullActionNoncentralEightCode d k p => c.2.1) h
  have hmixed := congrArg (fun c : FullActionNoncentralEightCode d k p => c.2.2.1) h
  have hsq : a.val.lowerSquare = b.val.lowerSquare :=
    congrArg (fun c : FullActionNoncentralEightCode d k p => c.2.2.2.1) h
  have hzsq : a.val.baseSquare = b.val.baseSquare :=
    congrArg (fun c : FullActionNoncentralEightCode d k p => c.2.2.2.2) h
  have hzact : a.val.baseAction = b.val.baseAction :=
    funext fun i => funext fun j => (a.property.1 i j).trans (b.property.1 i j).symm
  have hlow : a.val.lowerComm = b.val.lowerComm :=
    funext fun q => (a.property.2.1 q).trans (b.property.2.1 q).symm
  have hcoeff : a.val.coeff = b.val.coeff := by
    funext q
    refine Prod.ext ?_ (congrFun hbase q)
    funext j
    by_cases hj : UpperOmitted p (q, j)
    · exact (a.property.2.2.1 q j hj.1 hj.2).trans (b.property.2.2.1 q j hj.1 hj.2).symm
    · exact congrFun hu ⟨(q, j), hj⟩
  have hact : a.val.action = b.val.action := by
    funext i j l
    by_cases hj : MixedOmitted p (i, j)
    · exact (a.property.2.2.2 i j l hj.1 hj.2).trans (b.property.2.2.2 i j l hj.1 hj.2).symm
    · exact congrFun (congrFun hmixed ⟨(i, j), hj⟩) l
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

private def tailFinEquiv {a n : ℕ} (h : a ≤ n) : {i : Fin n // a ≤ i.val} ≃ Fin (n - a) where
  toFun i := ⟨i.val.val - a, by have := i.val.isLt; have := i.property; omega⟩
  invFun i := ⟨⟨a + i.val, by have := i.isLt; omega⟩, Nat.le_add_right _ _⟩
  left_inv i := Subtype.ext (Fin.ext (by have := i.property; change a + (i.val.val - a) = i.val.val; omega))
  right_inv i := Fin.ext (by change a + i.val - a = i.val; omega)

private def frontFinEquiv {a n : ℕ} (h : a ≤ n) : {i : Fin n // i.val < a} ≃ Fin a where
  toFun i := ⟨i.val.val, i.property⟩
  invFun i := ⟨Fin.castLE h i, i.isLt⟩
  left_inv _ := Subtype.ext (Fin.ext rfl)
  right_inv _ := Fin.ext rfl

private def tailIdxEquiv {d : ℕ} (hd : 2 ≤ d) : {p : Idx d // 2 ≤ p.val.1.val} ≃ Idx (d - 2) := by
  let e := tailFinEquiv hd
  have hright (p : {p : Idx d // 2 ≤ p.val.1.val}) : 2 ≤ p.val.val.2.val :=
    p.property.trans p.val.property
  let F (p : {p : Idx d // 2 ≤ p.val.1.val}) : Idx (d - 2) :=
    ⟨(e ⟨p.val.val.1, p.property⟩, e ⟨p.val.val.2, hright p⟩), Nat.sub_le_sub_right p.val.property _⟩
  let U (p : Idx (d - 2)) : {p : Idx d // 2 ≤ p.val.1.val} :=
    ⟨⟨((e.symm p.val.1).val, (e.symm p.val.2).val), Nat.add_le_add_left p.property _⟩,
      (e.symm p.val.1).property⟩
  refine ⟨F, U, fun p => ?_, fun p => ?_⟩
  · apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (congrArg Subtype.val (e.symm_apply_apply ⟨p.val.val.1, p.property⟩))
      (congrArg Subtype.val (e.symm_apply_apply ⟨p.val.val.2, hright p⟩))
  · apply Subtype.ext
    exact Prod.ext (e.apply_symm_apply p.val.1) (e.apply_symm_apply p.val.2)

private theorem card_upperOmitted {d k p : ℕ} (hd : 2 ≤ d) (hk : 2 * p ≤ k) :
    Nat.card {q : Idx d × Fin k // UpperOmitted p q} = 2 * p * ((d - 2) * (d - 1) / 2) := by
  let e := Equiv.subtypeProdEquivProd.trans ((tailIdxEquiv hd).prodCongr (frontFinEquiv hk))
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card (α := Idx (d - 2)), card_idx,
    show d - 2 + 1 = d - 1 by omega, Nat.mul_comm]

private theorem card_mixedOmitted {d k p : ℕ} (hd : 2 ≤ d) (hk : 2 * p ≤ k) :
    Nat.card {q : Fin d × Fin k // MixedOmitted p q} = (d - 2) * (k - 2 * p) := by
  let e := Equiv.subtypeProdEquivProd.trans ((tailFinEquiv hd).prodCongr (tailFinEquiv hk))
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_fin, Nat.card_fin]

private theorem card_subtype_complement {α : Type*} [Finite α] (P : α → Prop) :
    Nat.card {q // ¬ P q} = Nat.card α - Nat.card {q // P q} := by
  classical
  have h := Nat.card_congr (Equiv.sumCompl P)
  rw [Nat.card_sum] at h
  omega

private theorem card_mixedRetained {d k p : ℕ} (hd : 2 ≤ d) (hk : 2 * p ≤ k) :
    Nat.card {q : Fin d × Fin k // ¬ MixedOmitted p q} = 2 * k + (d - 2) * (2 * p) := by
  rw [card_subtype_complement, card_mixedOmitted hd hk, Nat.card_prod, Nat.card_fin, Nat.card_fin]
  have h : d * k = 2 * k + (d - 2) * (2 * p) + (d - 2) * (k - 2 * p) := by
    calc
      _ = (2 + (d - 2)) * k := congrArg (fun a : ℕ => a * k) (by omega)
      _ = 2 * k + (d - 2) * k := Nat.add_mul _ _ _
      _ = 2 * k + (d - 2) * (2 * p + (k - 2 * p)) :=
        congrArg (fun a : ℕ => 2 * k + (d - 2) * a) (by omega)
      _ = _ := by rw [Nat.mul_add, Nat.add_assoc]
  omega

/-- Count the full-action charts with fixed normalized lower and mixed ranks. -/
theorem gWith_fullActionNonabelianNoncentralEightChart_le {d k p s : ℕ}
    (hd : 2 ≤ d) (hk : 2 * p ≤ k) :
    gWith (HasFullActionNonabelianNoncentralEightChart d k p s) (2 ^ ((3 + k) + d)) ≤
      2 ^ ((k + 3) * (d * (d + 1) / 2) + 3 * k + 2 + 3 * (2 * k + (d - 2) * (2 * p)) -
        (2 * p) * ((d - 2) * (d - 1) / 2)) := by
  let X := {c : NoncentralEightRelatorData d k // FullActionNonabelianNoncentralEightRelators p s c}
  let D := d * (d + 1) / 2
  let S := (2 * p) * ((d - 2) * (d - 1) / 2)
  let A := 2 * k + (d - 2) * (2 * p)
  let F (c : X) := fullActionChartCode (p := p) c.val
  have hF : Function.Injective F := fullActionChartCode_injective
  let _ : Finite X := Finite.of_injective F hF
  have hS : S ≤ D * k := by
    have h := Finite.card_subtype_le (UpperOmitted (d := d) (k := k) p)
    rw [card_upperOmitted hd hk, Nat.card_prod, Nat.card_eq_fintype_card (α := Idx d), card_idx,
      Nat.card_fin] at h
    exact h
  have hupper : Nat.card {q : Idx d × Fin k // ¬ UpperOmitted p q} = D * k - S := by
    rw [card_subtype_complement, card_upperOmitted hd hk, Nat.card_prod,
      Nat.card_eq_fintype_card (α := Idx d), card_idx, Nat.card_fin]
  calc
    _ ≤ Nat.card X := gWith_noncentralEightChart_le (FullActionNonabelianNoncentralEightRelators p s)
    _ ≤ Nat.card (FullActionNoncentralEightCode d k p) := Nat.card_le_card_of_injective F hF
    _ = 2 ^ (D * k - S) * ((2 ^ 3) ^ D * ((2 ^ 3) ^ A * ((2 ^ 3) ^ k * 2 ^ 2))) := by
      simp only [FullActionNoncentralEightCode, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod,
        Nat.card_eq_fintype_card (α := Idx d), card_idx, hupper, card_mixedRetained hd hk, A, D]
    _ = _ := by
      simp only [← pow_mul, ← pow_add]
      congr 1
      change D * k - S + (3 * D + (3 * A + (3 * k + 2))) = (k + 3) * D + 3 * k + 2 + 3 * A - S
      rw [Nat.add_mul k 3 D, Nat.mul_comm k D]
      omega

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_fullActionNonabelianNoncentralEightChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_fullActionNonabelianNoncentralEightChart_le
