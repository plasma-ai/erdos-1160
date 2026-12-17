module

public import Erdos1160.HigmanNoncentralThirdLayerFourChart
public import Erdos1160.BinaryAlternatingBasis

import Erdos1160.HigmanCount
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

/-- A chart with the first four lower coordinates omitted on the centralizer
and the projected action recovered from the head relators. -/
def HighAlternatingNoncentralFourRelators {d k : ℕ} (s : ℕ)
    (c : NoncentralFourRelatorData (d + 1) (4 + k)) : Prop :=
  c.baseSquare = 0 ∧
  (∀ i, c.baseAction i = if i = 0 then 1 else 0) ∧
  (∀ p, c.lowerComm p = binaryAlternatingEntry s p.val.val.1.val p.val.val.2.val) ∧
  (∀ p : Idx (d + 1), 0 < p.val.1.val → ∀ j : Fin 4, (c.coeff p).1 (j.castAdd k) = 0) ∧
  (∀ i j, c.action i j 1 =
    ∑ l, (c.coeff ⟨(0, i), Fin.zero_le i⟩).1 l * binaryAlternatingEntry s l.val j.val)

/-- Groups represented by a chart for a fixed number of symplectic pairs. -/
def HasHighAlternatingNoncentralFourChart {d k : ℕ} (s : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ c : NoncentralFourRelatorData (d + 1) (4 + k),
    HighAlternatingNoncentralFourRelators s c ∧ Nonempty (NoncentralFourChart c G)

private def headPair {d : ℕ} (j : Fin (d + 1)) : Idx (d + 1) := ⟨(0, j), Fin.zero_le j⟩

private def tailPair {d : ℕ} (p : Idx d) : Idx (d + 1) :=
  ⟨(p.val.1.succ, p.val.2.succ), Fin.succ_le_succ_iff.mpr p.property⟩

private abbrev HighAlternatingFourCode (d k : ℕ) :=
  (Fin (d + 1) → Fin (4 + k) → ZMod 2) × (Idx d → Fin k → ZMod 2) ×
    (Idx (d + 1) → Fin 2 → ZMod 2) × (Fin (4 + k) → Fin 2 → ZMod 2) ×
    (Fin (d + 1) → Fin (4 + k) → ZMod 2)

private def highAlternatingFourCode {d k : ℕ} (c : NoncentralFourRelatorData (d + 1) (4 + k)) :
    HighAlternatingFourCode d k :=
  (fun j => (c.coeff (headPair j)).1, fun p j => (c.coeff (tailPair p)).1 (j.natAdd 4),
    fun p => (c.coeff p).2, c.lowerSquare, fun i j => c.action i j 0)

private theorem coeff_eq_of_highAlternatingFourCode {d k s : ℕ}
    {a b : NoncentralFourRelatorData (d + 1) (4 + k)}
    (ha : HighAlternatingNoncentralFourRelators s a) (hb : HighAlternatingNoncentralFourRelators s b)
    (h : highAlternatingFourCode a = highAlternatingFourCode b) : a.coeff = b.coeff := by
  have hhead : (fun j => (a.coeff (headPair j)).1) = (fun j => (b.coeff (headPair j)).1) :=
    congrArg (fun z : HighAlternatingFourCode d k => z.1) h
  have htail : (fun (p : Idx d) (j : Fin k) => (a.coeff (tailPair p)).1 (j.natAdd 4)) =
      (fun p j => (b.coeff (tailPair p)).1 (j.natAdd 4)) := congrArg (fun z => z.2.1) h
  have hbase : (fun p => (a.coeff p).2) = (fun p => (b.coeff p).2) := congrArg (fun z => z.2.2.1) h
  funext p
  refine Prod.ext ?_ (congrFun hbase p)
  obtain ⟨⟨i, j⟩, hij⟩ := p
  revert hij
  refine Fin.cases (fun _ => congrFun hhead j) (fun i hij => ?_) i
  revert hij
  refine Fin.cases (fun hij => False.elim (not_le_of_gt (Fin.succ_pos i) hij)) (fun j hij => ?_) j
  let p : Idx d := ⟨(i, j), Fin.succ_le_succ_iff.mp hij⟩
  change (a.coeff (tailPair p)).1 = (b.coeff (tailPair p)).1
  funext l
  refine Fin.addCases (fun l => ?_) (fun l => congrFun (congrFun htail p) l) l
  exact (ha.2.2.2.1 (tailPair p) (Nat.succ_pos _) l).trans
    (hb.2.2.2.1 (tailPair p) (Nat.succ_pos _) l).symm

private theorem highAlternatingFourCode_injective {d k s : ℕ} :
    Function.Injective (fun c : {c : NoncentralFourRelatorData (d + 1) (4 + k) //
      HighAlternatingNoncentralFourRelators s c} => highAlternatingFourCode c.val) := by
  intro a b h
  apply Subtype.ext
  have hc := coeff_eq_of_highAlternatingFourCode a.property b.property h
  have hs : a.val.lowerSquare = b.val.lowerSquare := congrArg (fun z => z.2.2.2.1) h
  have hcomm : a.val.lowerComm = b.val.lowerComm := funext fun p =>
    (a.property.2.2.1 p).trans (b.property.2.2.1 p).symm
  have ha : a.val.action = b.val.action := by
    funext i j l
    fin_cases l
    · exact congrFun (congrFun (congrArg (fun z => z.2.2.2.2) h) i) j
    · change a.val.action i j 1 = b.val.action i j 1
      rw [a.property.2.2.2.2 i j, b.property.2.2.2.2 i j, hc]
  have hba : a.val.baseAction = b.val.baseAction := funext fun i =>
    (a.property.2.1 i).trans (b.property.2.1 i).symm
  have hbs : a.val.baseSquare = b.val.baseSquare := a.property.1.trans b.property.1.symm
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

/-- The first four symplectic coordinates are absent from each centralizer
relator, and only one of the two mixed-action arrays remains free. -/
theorem gWith_highAlternatingNoncentralFourChart_le {d k : ℕ} (s : ℕ) :
    gWith (HasHighAlternatingNoncentralFourChart (d := d) (k := k) s) (2 ^ ((2 + (4 + k)) + (d + 1))) ≤
      2 ^ ((4 + k + 2) * ((d + 1) * (d + 1 + 1) / 2) + (d + 1) * (4 + k) + 2 * (4 + k) -
        4 * (d * (d + 1) / 2)) := by
  let D := (d + 1) * (d + 1 + 1) / 2
  let D₀ := d * (d + 1) / 2
  have hD : D = D₀ + (d + 1) := by
    change (d + 1) * (d + 1 + 1) / 2 = d * (d + 1) / 2 + (d + 1)
    rw [show (d + 1) * (d + 1 + 1) = d * (d + 1) + (d + 1) * 2 by ring,
      Nat.add_mul_div_right _ _ (by decide)]
  calc
    _ ≤ Nat.card {c // HighAlternatingNoncentralFourRelators s c} :=
      gWith_noncentralFourChart_le (HighAlternatingNoncentralFourRelators s)
    _ ≤ Nat.card (HighAlternatingFourCode d k) :=
      Nat.card_le_card_of_injective _ highAlternatingFourCode_injective
    _ = ((2 ^ (4 + k)) ^ (d + 1)) * ((2 ^ k) ^ D₀ * ((2 ^ 2) ^ D *
        ((2 ^ 2) ^ (4 + k) * (2 ^ (4 + k)) ^ (d + 1)))) := by
      simp only [HighAlternatingFourCode, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod,
        Nat.card_eq_fintype_card (α := Idx d), Nat.card_eq_fintype_card (α := Idx (d + 1)), card_idx, D, D₀]
    _ = _ := by
      simp only [← pow_mul, ← pow_add]
      congr 1
      have hcoeff : (4 + k + 2) * D = (4 + k) * (d + 1) + k * D₀ + 2 * D + 4 * D₀ := by
        calc
          _ = (4 + k) * D + 2 * D := Nat.add_mul _ _ _
          _ = _ := by rw [hD]; ring
      change _ = (4 + k + 2) * D + (d + 1) * (4 + k) + 2 * (4 + k) - 4 * D₀
      rw [Nat.mul_comm (d + 1) (4 + k)]
      omega

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_highAlternatingNoncentralFourChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_highAlternatingNoncentralFourChart_le
