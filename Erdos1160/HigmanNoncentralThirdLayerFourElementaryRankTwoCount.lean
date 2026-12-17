module

public import Erdos1160.HigmanNoncentralThirdLayerFourEffective
public import Erdos1160.BinaryAlternatingBasis

import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

/-- The first upper generator is outside the centralizer of the third layer.
The first two lower coordinates carry the alternating commutator form, and
the mixed action on its radical has a normalized binary matrix. -/
def ElementaryRankTwoNoncentralFourRelators {d k r : ℕ} (hk : r ≤ k)
    (c : NoncentralFourRelatorData (d + 1) (k + 2)) : Prop :=
  c.baseSquare = 0 ∧
  (∀ i, c.baseAction i = if i = 0 then 1 else 0) ∧
  (∀ p, c.lowerComm p = if p.val.val.1.val = 0 ∧ p.val.val.2.val = 1 then 1 else 0) ∧
  (∀ p : Idx (d + 1), 0 < p.val.1.val → (c.coeff p).1 0 = 0 ∧ (c.coeff p).1 1 = 0) ∧
  (∀ (i : Fin d) (j : Fin k), c.action i.succ j.succ.succ 0 =
    diagonalCommutatorPairing hk i (Pi.single j 1)) ∧
  (∀ (i : Fin (d + 1)) (j : Fin k), c.action i j.succ.succ 1 = 0)

/-- Groups with a chart for a fixed mixed-action rank on the radical. -/
def HasDiagonalElementaryRankTwoNoncentralFourChart {d k r : ℕ} (hk : r ≤ k)
    (G : FiniteGrp.{0}) : Prop :=
  ∃ c : NoncentralFourRelatorData (d + 1) (k + 2),
    ElementaryRankTwoNoncentralFourRelators hk c ∧ Nonempty (NoncentralFourChart c G)

private def headPair {d : ℕ} (j : Fin (d + 1)) : Idx (d + 1) := ⟨(0, j), Fin.zero_le j⟩

private def tailPair {d : ℕ} (p : Idx d) : Idx (d + 1) :=
  ⟨(p.val.1.succ, p.val.2.succ), Fin.succ_le_succ_iff.mpr p.property⟩

private abbrev UpperCoefficientsCode (d k : ℕ) :=
  (Fin (d + 1) → Fin (k + 2) → ZMod 2) × (Idx d → Fin k → ZMod 2) ×
    (Idx (d + 1) → Fin 2 → ZMod 2)

private abbrev MixedActionCode (d k : ℕ) :=
  (Fin (k + 2) → ZMod 2) × ((Fin d → ZMod 2) × (Fin d → ZMod 2)) ×
    ((Fin (d + 1) → ZMod 2) × (Fin (d + 1) → ZMod 2))

private abbrev ElementaryRankTwoNoncentralFourCode (d k : ℕ) :=
  UpperCoefficientsCode d k × (Fin (k + 2) → Fin 2 → ZMod 2) × MixedActionCode d k

private def elementaryRankTwoChartCode {d k : ℕ} (c : NoncentralFourRelatorData (d + 1) (k + 2)) :
    ElementaryRankTwoNoncentralFourCode d k :=
  ((fun j => (c.coeff (headPair j)).1, fun p j => (c.coeff (tailPair p)).1 j.succ.succ,
    fun p => (c.coeff p).2), c.lowerSquare,
    (fun j => c.action 0 j 0), ((fun i => c.action i.succ 0 0), (fun i => c.action i.succ 1 0)),
    ((fun i => c.action i 0 1), (fun i => c.action i 1 1)))

private theorem chartCoeff_eq_of_code {d k r : ℕ} {hk : r ≤ k}
    {a b : NoncentralFourRelatorData (d + 1) (k + 2)}
    (ha : ElementaryRankTwoNoncentralFourRelators hk a)
    (hb : ElementaryRankTwoNoncentralFourRelators hk b)
    (hcode : elementaryRankTwoChartCode a = elementaryRankTwoChartCode b) : a.coeff = b.coeff := by
  have hhead : (fun j => (a.coeff (headPair j)).1) = (fun j => (b.coeff (headPair j)).1) :=
    congrArg (fun c => c.1.1) hcode
  have htail : (fun (p : Idx d) (j : Fin k) => (a.coeff (tailPair p)).1 j.succ.succ) =
      (fun p j => (b.coeff (tailPair p)).1 j.succ.succ) := congrArg (fun c => c.1.2.1) hcode
  have hbase : (fun p => (a.coeff p).2) = (fun p => (b.coeff p).2) :=
    congrArg (fun c => c.1.2.2) hcode
  funext p
  refine Prod.ext ?_ (congrFun hbase p)
  obtain ⟨⟨i, j⟩, hij⟩ := p
  revert hij
  refine Fin.cases (fun hij => congrFun hhead j) (fun i hij => ?_) i
  revert hij
  refine Fin.cases (fun hij => False.elim (not_le_of_gt (Fin.succ_pos i) hij)) (fun j hij => ?_) j
  let p : Idx d := ⟨(i, j), Fin.succ_le_succ_iff.mp hij⟩
  change (a.coeff (tailPair p)).1 = (b.coeff (tailPair p)).1
  have hai := ha.2.2.2.1 (tailPair p) (Nat.succ_pos _)
  have hbi := hb.2.2.2.1 (tailPair p) (Nat.succ_pos _)
  funext l
  refine Fin.cases (hai.1.trans hbi.1.symm) (fun l => ?_) l
  exact Fin.cases (hai.2.trans hbi.2.symm) (fun l => congrFun (congrFun htail p) l) l

private theorem chartAction_eq_of_code {d k r : ℕ} {hk : r ≤ k}
    {a b : NoncentralFourRelatorData (d + 1) (k + 2)}
    (ha : ElementaryRankTwoNoncentralFourRelators hk a)
    (hb : ElementaryRankTwoNoncentralFourRelators hk b)
    (hcode : elementaryRankTwoChartCode a = elementaryRankTwoChartCode b) : a.action = b.action := by
  have houtside : (fun j => a.action 0 j 0) = (fun j => b.action 0 j 0) :=
    congrArg (fun c => c.2.2.1) hcode
  have hfirst : (fun i : Fin d => a.action i.succ 0 0) = (fun i => b.action i.succ 0 0) :=
    congrArg (fun c => c.2.2.2.1.1) hcode
  have hsecond : (fun i : Fin d => a.action i.succ 1 0) = (fun i => b.action i.succ 1 0) :=
    congrArg (fun c => c.2.2.2.1.2) hcode
  have hqfirst : (fun i => a.action i 0 1) = (fun i => b.action i 0 1) :=
    congrArg (fun c => c.2.2.2.2.1) hcode
  have hqsecond : (fun i => a.action i 1 1) = (fun i => b.action i 1 1) :=
    congrArg (fun c => c.2.2.2.2.2) hcode
  have hblock (i : Fin d) (j : Fin k) : a.action i.succ j.succ.succ 0 = b.action i.succ j.succ.succ 0 :=
    (ha.2.2.2.2.1 i j).trans (hb.2.2.2.2.1 i j).symm
  have hquot (i : Fin (d + 1)) (j : Fin k) : a.action i j.succ.succ 1 = b.action i j.succ.succ 1 :=
    (ha.2.2.2.2.2 i j).trans (hb.2.2.2.2.2 i j).symm
  funext i j l
  fin_cases l
  · refine Fin.cases (congrFun houtside j) (fun i => ?_) i
    refine Fin.cases (congrFun hfirst i) (fun j => ?_) j
    exact Fin.cases (congrFun hsecond i) (hblock i) j
  · refine Fin.cases (congrFun hqfirst i) (fun j => ?_) j
    exact Fin.cases (congrFun hqsecond i) (hquot i) j

private theorem elementaryRankTwoChartCode_injective {d k r : ℕ} (hk : r ≤ k) :
    Function.Injective (fun c : {c : NoncentralFourRelatorData (d + 1) (k + 2) //
      ElementaryRankTwoNoncentralFourRelators hk c} => elementaryRankTwoChartCode c.val) := by
  intro a b hcode
  apply Subtype.ext
  have hcoeff := chartCoeff_eq_of_code a.property b.property hcode
  have haction := chartAction_eq_of_code a.property b.property hcode
  have hsq : a.val.lowerSquare = b.val.lowerSquare := congrArg (fun c => c.2.1) hcode
  have hcomm : a.val.lowerComm = b.val.lowerComm :=
    funext fun p => (a.property.2.2.1 p).trans (b.property.2.2.1 p).symm
  have hact : a.val.baseAction = b.val.baseAction :=
    funext fun i => (a.property.2.1 i).trans (b.property.2.1 i).symm
  have hbase : a.val.baseSquare = b.val.baseSquare := a.property.1.trans b.property.1.symm
  cases a with
  | mk a ha =>
    cases b with
    | mk b hb =>
      cases a
      cases b
      simp only at hcoeff haction hsq hcomm hact hbase
      cases hcoeff
      cases haction
      cases hsq
      cases hcomm
      cases hact
      cases hbase
      rfl

private theorem triangular_number_succ (d : ℕ) :
    (d + 1) * (d + 1 + 1) / 2 = d * (d + 1) / 2 + (d + 1) := by
  rw [show (d + 1) * (d + 1 + 1) = d * (d + 1) + (d + 1) * 2 by ring, Nat.add_mul_div_right _ _ (by decide)]

/-- The projected mixed action follows from the two alternating coordinates of
an upper relator involving the generator outside the centralizer. -/
def ElementaryRankTwoNoncentralFourProjected {d k : ℕ}
    (c : NoncentralFourRelatorData (d + 1) (k + 2)) : Prop :=
  ∀ i j, c.action i j 1 =
    ∑ l, (c.coeff ⟨(0, i), Fin.zero_le i⟩).1 l * binaryAlternatingEntry 1 l.val j.val

/-- Groups with a chart that also recovers the projected mixed action. -/
def HasProjectedElementaryRankTwoNoncentralFourChart {d k r : ℕ} (hk : r ≤ k)
    (G : FiniteGrp.{0}) : Prop :=
  ∃ c : NoncentralFourRelatorData (d + 1) (k + 2),
    (ElementaryRankTwoNoncentralFourRelators hk c ∧ ElementaryRankTwoNoncentralFourProjected c) ∧
      Nonempty (NoncentralFourChart c G)

private abbrev ProjectedElementaryRankTwoCode (d k : ℕ) :=
  UpperCoefficientsCode d k × (Fin (k + 2) → Fin 2 → ZMod 2) ×
    (Fin (k + 2) → ZMod 2) × (Fin d → ZMod 2) × (Fin d → ZMod 2)

private def projectedElementaryRankTwoCode {d k : ℕ}
    (c : NoncentralFourRelatorData (d + 1) (k + 2)) : ProjectedElementaryRankTwoCode d k :=
  let a := elementaryRankTwoChartCode c
  (a.1, a.2.1, a.2.2.1, a.2.2.2.1.1, a.2.2.2.1.2)

private theorem projectedElementaryRankTwoCode_injective {d k r : ℕ} (hk : r ≤ k) :
    Function.Injective (fun c : {c : NoncentralFourRelatorData (d + 1) (k + 2) //
      ElementaryRankTwoNoncentralFourRelators hk c ∧ ElementaryRankTwoNoncentralFourProjected c} =>
        projectedElementaryRankTwoCode c.val) := by
  intro a b h
  have hu : (elementaryRankTwoChartCode a.val).1 = (elementaryRankTwoChartCode b.val).1 :=
    congrArg (fun z : ProjectedElementaryRankTwoCode d k => z.1) h
  have hhead (i : Fin (d + 1)) : (a.val.coeff (headPair i)).1 = (b.val.coeff (headPair i)).1 :=
    congrFun (congrArg Prod.fst hu) i
  have hp (i : Fin (d + 1)) (j : Fin (k + 2)) : a.val.action i j 1 = b.val.action i j 1 := by
    rw [a.property.2 i j, b.property.2 i j]
    change (∑ l, (a.val.coeff (headPair i)).1 l * _) = (∑ l, (b.val.coeff (headPair i)).1 l * _)
    rw [hhead i]
  have hfull : elementaryRankTwoChartCode a.val = elementaryRankTwoChartCode b.val := by
    refine Prod.ext hu (Prod.ext (congrArg (fun z => z.2.1) h) ?_)
    refine Prod.ext (congrArg (fun z => z.2.2.1) h) ?_
    refine Prod.ext (Prod.ext (congrArg (fun z => z.2.2.2.1) h) (congrArg (fun z => z.2.2.2.2) h)) ?_
    exact Prod.ext (funext fun i => hp i 0) (funext fun i => hp i 1)
  have he := elementaryRankTwoChartCode_injective hk
    (a₁ := ⟨a.val, a.property.1⟩) (a₂ := ⟨b.val, b.property.1⟩) hfull
  have hv := congrArg (fun t : {c : NoncentralFourRelatorData (d + 1) (k + 2) //
    ElementaryRankTwoNoncentralFourRelators hk c} => t.val) he
  exact Subtype.ext hv

/-- Count the charts with the projected mixed action recovered. -/
theorem gWith_projectedElementaryRankTwoNoncentralFourChart_le {d k r : ℕ} (hk : r ≤ k) :
    gWith (HasProjectedElementaryRankTwoNoncentralFourChart (d := d) hk) (2 ^ ((2 + (k + 2)) + (d + 1))) ≤
      2 ^ ((k + 2 + 2) * ((d + 1) * (d + 1 + 1) / 2) + 3 * (k + 2) + 2 * d -
        2 * (d * (d + 1) / 2)) := by
  let P (c : NoncentralFourRelatorData (d + 1) (k + 2)) :=
    ElementaryRankTwoNoncentralFourRelators hk c ∧ ElementaryRankTwoNoncentralFourProjected c
  let D := (d + 1) * (d + 1 + 1) / 2
  let D₀ := d * (d + 1) / 2
  have hD : D = D₀ + (d + 1) := triangular_number_succ d
  calc
    _ ≤ Nat.card {c // P c} := gWith_noncentralFourChart_le P
    _ ≤ Nat.card (ProjectedElementaryRankTwoCode d k) :=
      Nat.card_le_card_of_injective _ (projectedElementaryRankTwoCode_injective hk)
    _ = ((2 ^ (k + 2)) ^ (d + 1) * ((2 ^ k) ^ D₀ * (2 ^ 2) ^ D)) *
        ((2 ^ 2) ^ (k + 2) * (2 ^ (k + 2) * (2 ^ d * 2 ^ d))) := by
      simp only [ProjectedElementaryRankTwoCode, UpperCoefficientsCode, Nat.card_prod, Nat.card_fun, Nat.card_fin,
        Nat.card_zmod, Nat.card_eq_fintype_card (α := Idx d), Nat.card_eq_fintype_card (α := Idx (d + 1)),
        card_idx, D, D₀, mul_assoc]
    _ = _ := by
      simp only [← pow_mul, ← pow_add]
      congr 1
      have hcoeff : (k + 2 + 2) * D = (k + 2) * (d + 1) + k * D₀ + 2 * D + 2 * D₀ := by
        calc
          _ = (k + 2) * D + 2 * D := Nat.add_mul _ _ _
          _ = _ := by rw [hD]; ring
      change _ = (k + 2 + 2) * D + 3 * (k + 2) + 2 * d - 2 * D₀
      omega

/-- Count a normalized elementary chart using two fewer bits on each upper
relator whose generators are both in the centralizer. -/
theorem gWith_diagonalElementaryRankTwoNoncentralFourChart_le {d k r : ℕ} (hk : r ≤ k) :
    gWith (HasDiagonalElementaryRankTwoNoncentralFourChart (d := d) hk) (2 ^ ((2 + (k + 2)) + (d + 1))) ≤
      2 ^ ((k + 2 + 2) * ((d + 1) * (d + 1 + 1) / 2) + 3 * (k + 2) + 4 * d + 2 -
        ((d + 1) - 3) ^ 2) := by
  let X := {c : NoncentralFourRelatorData (d + 1) (k + 2) // ElementaryRankTwoNoncentralFourRelators hk c}
  let D := (d + 1) * (d + 1 + 1) / 2
  let D₀ := d * (d + 1) / 2
  have hD : D = D₀ + (d + 1) := triangular_number_succ d
  have hdiv := Nat.two_dvd_mul_add_one d
  have hs : ((d + 1) - 3) ^ 2 ≤ 2 * D₀ := by
    calc
      _ ≤ d ^ 2 := Nat.pow_le_pow_left (by omega) _
      _ ≤ d * (d + 1) := by rw [pow_two]; exact Nat.mul_le_mul_left d (by omega)
      _ = _ := by rw [Nat.mul_comm 2]; exact (Nat.div_mul_cancel hdiv).symm
  calc
    _ ≤ Nat.card X := gWith_noncentralFourChart_le (ElementaryRankTwoNoncentralFourRelators hk)
    _ ≤ Nat.card (ElementaryRankTwoNoncentralFourCode d k) :=
      Nat.card_le_card_of_injective _ (elementaryRankTwoChartCode_injective hk)
    _ = ((2 ^ (k + 2)) ^ (d + 1) * ((2 ^ k) ^ D₀ * (2 ^ 2) ^ D)) *
        ((2 ^ 2) ^ (k + 2) * (2 ^ (k + 2) * (2 ^ d * 2 ^ d) * (2 ^ (d + 1) * 2 ^ (d + 1)))) := by
      simp only [ElementaryRankTwoNoncentralFourCode, UpperCoefficientsCode, MixedActionCode, Nat.card_prod,
        Nat.card_fun, Nat.card_fin, Nat.card_zmod, Nat.card_eq_fintype_card (α := Idx d),
        Nat.card_eq_fintype_card (α := Idx (d + 1)), card_idx, D, D₀, mul_assoc]
    _ = 2 ^ ((k + 2 + 2) * D + 3 * (k + 2) + 4 * d + 2 - 2 * D₀) := by
      simp only [← pow_mul, ← pow_add]
      congr 1
      have hcoeff : (k + 2 + 2) * D = (k + 2) * (d + 1) + k * D₀ + 2 * D + 2 * D₀ := by
        calc
          _ = (k + 2) * D + 2 * D := Nat.add_mul _ _ _
          _ = _ := by rw [hD]; ring
      omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hs _)

/-- The mixed-action rank ranges from zero to the smaller chart dimension. -/
def HasElementaryRankTwoNoncentralFourChart (d k : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ r : ℕ, r ≤ d ∧ ∃ hk : r ≤ k, HasDiagonalElementaryRankTwoNoncentralFourChart (d := d) hk G

/-- Sum the normalized-rank count for the elementary third-layer case. -/
theorem gWith_elementaryRankTwoNoncentralFourChart_le (d k : ℕ) :
    gWith (HasElementaryRankTwoNoncentralFourChart d k) (2 ^ ((2 + (k + 2)) + (d + 1))) ≤
      (d + 1) * 2 ^ ((k + 2 + 2) * ((d + 1) * (d + 1 + 1) / 2) + 3 * (k + 2) + 4 * d + 2 -
        ((d + 1) - 3) ^ 2) := by
  let I := {r : Fin (d + 1) // r.val ≤ k}
  let n := 2 ^ ((2 + (k + 2)) + (d + 1))
  let Q (i : I) := HasDiagonalElementaryRankTwoNoncentralFourChart (d := d) i.property
  let B := 2 ^ ((k + 2 + 2) * ((d + 1) * (d + 1 + 1) / 2) + 3 * (k + 2) + 4 * d + 2 -
    ((d + 1) - 3) ^ 2)
  have hI : Fintype.card I ≤ d + 1 :=
    (Fintype.card_le_of_injective (Subtype.val : I → Fin (d + 1))
      Subtype.val_injective).trans_eq (Fintype.card_fin (d + 1))
  calc
    _ ≤ ∑ i, gWith (Q i) n := by
      apply gWith_le_sum_of_order_cover Q
      rintro G _ ⟨r, hd, hk, hchart⟩
      exact ⟨⟨⟨r, Nat.lt_succ_of_le hd⟩, hk⟩, hchart⟩
    _ ≤ ∑ _i : I, B := Finset.sum_le_sum fun i _ => gWith_diagonalElementaryRankTwoNoncentralFourChart_le i.property
    _ = Fintype.card I * B := by simp
    _ ≤ _ := Nat.mul_le_mul_right B hI

/-- The normalized elementary rank-two charts obey the effective tail count. -/
theorem gWith_elementaryRankTwoNoncentralFourChartCover_le_effective
    (n : ℕ) (hn : 256 ≤ n) (P : FiniteGrp.{0} → Prop)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ n → P G →
      ∃ d k : ℕ, (d + 1) + (k + 2) + 2 = n ∧ 1 ≤ d ∧ HasElementaryRankTwoNoncentralFourChart d k G) :
    (gWith P (2 ^ n) : ℝ) ≤ (2 : ℝ) ^ (higmanExponent (n + 1) - n - 10) := by
  let Q (d k : ℕ) := HasElementaryRankTwoNoncentralFourChart (d - 1) (k - 2)
  apply gWith_noncentralFourChartCover_le_effective n 2 2 P Q
  · intro G hG hP
    obtain ⟨d, k, hdk, hd, h⟩ := hcover G hG hP
    refine ⟨d + 1, k + 2, hdk, by omega, by omega, ?_⟩
    simpa [Q] using h
  · intro d k hdk hd hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ d by omega)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_comm 1 d, Nat.add_comm 2 k] at *
    have h := gWith_elementaryRankTwoNoncentralFourChart_le d k
    have hQ : Q (d + 1) (k + 2) = HasElementaryRankTwoNoncentralFourChart d k := by simp [Q]
    rw [hQ]
    let a := 3 * (k + 2) + 4 * d + 2
    let E := (k + 2 + 2) * ((d + 1) * (d + 1 + 1) / 2) + a - ((d + 1) - 3) ^ 2
    have hx := raw_noncentral_four_low_exponent_le_effective (a := a) hn hdk (by dsimp [a]; omega)
    change (E : ℝ) + (3 * (n : ℝ) + 10) ≤ higmanExponent (n + 1) - n at hx
    have hEA : (E : ℝ) ≤ noncentralFourChartExponent n 2 := by
      unfold noncentralFourChartExponent
      norm_num only [Nat.cast_ofNat]
      linarith only [hx]
    have hE : gWith (HasElementaryRankTwoNoncentralFourChart d k) (2 ^ ((2 + (k + 2)) + (d + 1))) ≤
        (d + 1) * 2 ^ E := by
      simpa only [E, a, Nat.add_assoc] using h
    have hdn : d ≤ n := by omega
    have hs : (d : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hdn
    have hS : (d : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by
      exact hs.trans (by nlinarith [show (0 : ℝ) ≤ n by positivity])
    calc
      _ ≤ (((d + 1) * 2 ^ E : ℕ) : ℝ) := by exact_mod_cast hE
      _ = ((d : ℝ) + 1) * (2 : ℝ) ^ (E : ℝ) := by push_cast; rw [Real.rpow_natCast]
      _ ≤ _ := mul_le_mul hS (Real.rpow_le_rpow_of_exponent_le (by norm_num) hEA) (by positivity) (by positivity)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_elementaryRankTwoNoncentralFourChartCover_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_elementaryRankTwoNoncentralFourChartCover_le_effective
