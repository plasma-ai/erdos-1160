module

public import Erdos1160.HigmanNoncentralThirdLayerFourChart
public import Erdos1160.HigmanRankOneResidualCount

import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Fintype.Sum

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

/-- The mixed action and the first two layers of the upper coefficients reconstruct
one bottom coefficient on each strict pair in the upper hyperplane. -/
def noncentralCyclicStrictBit {d k : ℕ} (c : NoncentralFourRelatorData (d + 1) (k + 1))
    (p : RankOneHPair (d + 1)) : ZMod 2 :=
  let i := p.val.val.1
  let j := p.val.val.2
  (∑ l, (c.coeff p.val).1 l * c.action 0 l 0) +
    (∑ l, (c.coeff ⟨(0, j), Fin.zero_le j⟩).1 l * c.action i l 0) +
    (∑ l, (c.coeff ⟨(0, i), Fin.zero_le i⟩).1 l * c.action j l 0)

/-- The cyclic case with normalized conjugation and mixed action, and with
the binary Jacobi reconstruction on the strict upper hyperplane pairs. -/
def NoncentralCyclicFourRelators {d k : ℕ} (r : ℕ)
    (c : NoncentralFourRelatorData (d + 1) (k + 1)) : Prop :=
  (∀ p : RankOneHPair (d + 1), (c.coeff p.val).1 0 = 0 ∧
    (c.coeff p.val).2 1 = noncentralCyclicStrictBit c p) ∧
    (∀ p, c.lowerComm p = 0) ∧
    (∀ i j, c.action i j 1 = if i = 0 ∧ j = 0 then 1 else 0) ∧
    (∀ i, c.baseAction i = if i = 0 then 1 else 0) ∧
    c.baseSquare = 1 ∧
    ∀ (i : Fin d) (j : Fin k),
      c.action i.succ j.succ 0 = if i.val = j.val ∧ i.val < r then 1 else 0

/-- Groups with a normalized noncentral cyclic chart of the prescribed rank. -/
def HasNoncentralCyclicFourChart {d k : ℕ} (r : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ c : NoncentralFourRelatorData (d + 1) (k + 1),
    NoncentralCyclicFourRelators r c ∧ Nonempty (NoncentralFourChart c G)

private abbrev CyclicFourUpperIndex (d k : ℕ) := Idx (d + 1) × (Fin (k + 1) ⊕ Fin 2)

private def cyclicFourOmitted {d k : ℕ} (u : CyclicFourUpperIndex d k) : Prop :=
  (u.1.val.1 < u.1.val.2 ∧ 0 < u.1.val.1.val) ∧ (u.2 = .inl 0 ∨ u.2 = .inr 1)

private instance {d k : ℕ} (u : CyclicFourUpperIndex d k) : Decidable (cyclicFourOmitted u) := by
  unfold cyclicFourOmitted
  infer_instance

private theorem card_cyclicFourOmitted (d k : ℕ) :
    Fintype.card {u : CyclicFourUpperIndex d k // cyclicFourOmitted u} = 2 * d.choose 2 := by
  classical
  let e : {u : CyclicFourUpperIndex d k // cyclicFourOmitted u} ≃ RankOneHPair (d + 1) × Bool :=
    { toFun := fun u => (⟨u.val.1, u.property.1⟩, decide (u.val.2 = Sum.inr 1))
      invFun := fun u => ⟨(u.1.val, if u.2 then .inr 1 else .inl 0), u.1.property, by
        cases u.2 <;> simp⟩
      left_inv := fun u => by
        apply Subtype.ext
        refine Prod.ext rfl ?_
        change (if decide (u.val.2 = Sum.inr 1) then Sum.inr 1 else Sum.inl 0) = u.val.2
        rcases u.property.2 with h | h <;> simp [h]
      right_inv := fun u => by
        refine Prod.ext (Subtype.ext rfl) ?_
        change decide ((if u.2 then Sum.inr (1 : Fin 2) else Sum.inl (0 : Fin (k + 1))) = Sum.inr 1) = u.2
        cases u.2 <;> simp }
  rw [Fintype.card_congr e, Fintype.card_prod, card_rankOneHPair, Fintype.card_bool,
    Nat.add_sub_cancel, Nat.mul_comm]

private abbrev CyclicFourRetained (d k : ℕ) := {u : CyclicFourUpperIndex d k // ¬ cyclicFourOmitted u}

private abbrev CyclicFourCode (d k : ℕ) :=
  (CyclicFourRetained d k → ZMod 2) × (Fin (k + 1) → Fin 2 → ZMod 2) ×
    (Fin (k + 1) → ZMod 2) × (Fin d → ZMod 2)

private theorem card_cyclicFourCode (d k : ℕ) :
    Nat.card (CyclicFourCode d k) =
      2 ^ ((k + 1 + 2) * ((d + 1) * (d + 1 + 1) / 2) +
        2 * (k + 1) + (k + 1 + d) - 2 * d.choose 2) := by
  classical
  let D := (d + 1) * (d + 1 + 1) / 2
  let S := 2 * d.choose 2
  let X := {u : CyclicFourUpperIndex d k // cyclicFourOmitted u}
  let Y := CyclicFourRetained d k
  have hY : Fintype.card Y = (k + 1 + 2) * D - S := by
    rw [Fintype.card_subtype_compl cyclicFourOmitted, card_cyclicFourOmitted,
      Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, card_idx, Nat.mul_comm]
  have hS : S ≤ (k + 1 + 2) * D := by
    have h := Fintype.card_le_of_injective (fun p : X => p.val) Subtype.val_injective
    simpa only [X, card_cyclicFourOmitted, Fintype.card_prod, Fintype.card_sum,
      Fintype.card_fin, card_idx, D, S, Nat.mul_comm D] using h
  calc
    _ = 2 ^ ((k + 1 + 2) * D - S) * ((2 ^ 2) ^ (k + 1) * (2 ^ (k + 1) * 2 ^ d)) := by
      simp only [CyclicFourCode, Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
      change 2 ^ Nat.card Y * ((2 ^ 2) ^ (k + 1) * (2 ^ (k + 1) * 2 ^ d)) = _
      rw [Nat.card_eq_fintype_card, hY]
    _ = 2 ^ ((k + 1 + 2) * D + 2 * (k + 1) + (k + 1 + d) - S) := by
      simp only [← pow_mul, ← pow_add]
      congr 1
      omega

/-- The exact number of retained binary coordinates for a fixed chart rank. -/
theorem gWith_noncentralCyclicFourChart_le_exact {d k : ℕ} (r : ℕ) :
    gWith (HasNoncentralCyclicFourChart (d := d) (k := k) r) (2 ^ ((2 + (k + 1)) + (d + 1))) ≤
      2 ^ ((k + 1 + 2) * ((d + 1) * (d + 1 + 1) / 2) +
        2 * (k + 1) + (k + 1 + d) - 2 * d.choose 2) := by
  let X := {c : NoncentralFourRelatorData (d + 1) (k + 1) // NoncentralCyclicFourRelators r c}
  let value (c : X) (u : CyclicFourUpperIndex d k) : ZMod 2 :=
    u.2.elim (c.val.coeff u.1).1 (c.val.coeff u.1).2
  let code (c : X) : CyclicFourCode d k :=
    (fun u => value c u.val, c.val.lowerSquare, (fun j => c.val.action 0 j 0),
      (fun i => c.val.action i.succ 0 0))
  have hcode : Function.Injective code := by
    intro a b h
    apply Subtype.ext
    have hlow (p : Idx (d + 1)) (j : Fin (k + 1)) : (a.val.coeff p).1 j = (b.val.coeff p).1 j := by
      by_cases he : cyclicFourOmitted ((p, Sum.inl j) : CyclicFourUpperIndex d k)
      · let q : RankOneHPair (d + 1) := ⟨p, he.1⟩
        have hj : j = 0 := by
          rcases he.2 with hj | hj
          · exact Sum.inl.inj hj
          · contradiction
        subst j
        exact (a.property.1 q).1.trans (b.property.1 q).1.symm
      · exact congrArg (fun z : CyclicFourCode d k => z.1 ⟨(p, Sum.inl j), he⟩) h
    have ha0 (i : Fin (d + 1)) (j : Fin (k + 1)) : a.val.action i j 0 = b.val.action i j 0 := by
      refine Fin.cases ?_ (fun i => ?_) i
      · exact congrArg (fun z : CyclicFourCode d k => z.2.2.1 j) h
      · refine Fin.cases ?_ (fun j => ?_) j
        · exact congrArg (fun z : CyclicFourCode d k => z.2.2.2 i) h
        · exact (a.property.2.2.2.2.2 i j).trans (b.property.2.2.2.2.2 i j).symm
    have hstrict (p : RankOneHPair (d + 1)) : noncentralCyclicStrictBit a.val p =
        noncentralCyclicStrictBit b.val p := by
      unfold noncentralCyclicStrictBit
      simp only [hlow, ha0]
    have hbottom (p : Idx (d + 1)) (j : Fin 2) : (a.val.coeff p).2 j = (b.val.coeff p).2 j := by
      by_cases he : cyclicFourOmitted ((p, Sum.inr j) : CyclicFourUpperIndex d k)
      · let q : RankOneHPair (d + 1) := ⟨p, he.1⟩
        have hj : j = 1 := by
          rcases he.2 with hj | hj
          · contradiction
          · exact Sum.inr.inj hj
        subst j
        exact (a.property.1 q).2.trans ((hstrict q).trans (b.property.1 q).2.symm)
      · exact congrArg (fun z : CyclicFourCode d k => z.1 ⟨(p, Sum.inr j), he⟩) h
    have hc : a.val.coeff = b.val.coeff := by
      funext p
      exact Prod.ext (funext (hlow p)) (funext (hbottom p))
    have hs : a.val.lowerSquare = b.val.lowerSquare :=
      congrArg (fun z : CyclicFourCode d k => z.2.1) h
    have hcomm : a.val.lowerComm = b.val.lowerComm :=
      funext fun p => (a.property.2.1 p).trans (b.property.2.1 p).symm
    have ha : a.val.action = b.val.action := by
      funext i j s
      have hb : ∀ s : Fin 2, s = 0 ∨ s = 1 := by decide +kernel
      rcases hb s with rfl | rfl
      · exact ha0 i j
      · exact (a.property.2.2.1 i j).trans (b.property.2.2.1 i j).symm
    have hba : a.val.baseAction = b.val.baseAction :=
      funext fun i => (a.property.2.2.2.1 i).trans (b.property.2.2.2.1 i).symm
    have hbs : a.val.baseSquare = b.val.baseSquare :=
      a.property.2.2.2.2.1.trans b.property.2.2.2.2.1.symm
    cases a with
    | mk a ha' =>
      cases b with
      | mk b hb' =>
        cases a
        cases b
        simp only at hc hs hcomm ha hba hbs
        cases hc
        cases hs
        cases hcomm
        cases ha
        cases hba
        cases hbs
        rfl
  exact (gWith_noncentralFourChart_le (NoncentralCyclicFourRelators r)).trans
    ((Nat.card_le_card_of_injective code hcode).trans_eq (card_cyclicFourCode d k))

/-- A fixed chart rank determines the interior action matrix. The binary
Jacobi equations remove one further bit from each strict hyperplane pair. -/
theorem gWith_noncentralCyclicFourChart_le {d k : ℕ} (hd : 1 ≤ d) (r : ℕ) :
    gWith (HasNoncentralCyclicFourChart (d := d) (k := k) r) (2 ^ ((2 + (k + 1)) + (d + 1))) ≤
      2 ^ ((k + 1 + 2) * ((d + 1) * (d + 1 + 1) / 2) +
        2 * (k + 1) + (d + 1 + (k + 1)) - (d + 1 - 2) ^ 2) := by
  have hsave : (d + 1 - 2) ^ 2 ≤ 2 * d.choose 2 := by
    have hmul : 2 * d.choose 2 = (d - 1) * d := by
      rw [Nat.choose_two_right, Nat.mul_comm d (d - 1)]
      obtain ⟨q, hq⟩ := Nat.even_mul_succ_self (d - 1)
      rw [show d - 1 + 1 = d by omega] at hq
      omega
    change (d + 1 - 2) ^ 2 ≤ 2 * d.choose 2
    rw [hmul, show d + 1 - 2 = d - 1 by omega, pow_two]
    exact Nat.mul_le_mul_left _ (by omega)
  apply (gWith_noncentralCyclicFourChart_le_exact (d := d) (k := k) r).trans
  apply Nat.pow_le_pow_right (by decide)
  omega

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_noncentralCyclicFourChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_noncentralCyclicFourChart_le

/-- info: 'Erdos1160.Higman.gWith_noncentralCyclicFourChart_le_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_noncentralCyclicFourChart_le_exact
