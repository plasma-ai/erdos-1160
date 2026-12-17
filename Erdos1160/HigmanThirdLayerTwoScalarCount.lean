module

public import Erdos1160.HigmanCentralThirdLayerChart
public import Erdos1160.HigmanThirdLayerTwoScalarCoefficients
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.FinCases

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

/-- The first action coordinate is the diagonal pairing, and the upper coefficients
satisfy its Jacobi equations. -/
def DiagonalTwoScalarRelators {d k r : ℕ} (hk : r ≤ k)
    (c : CentralThirdLayerRelatorData d k 2) : Prop :=
  (∀ i j, c.action i j 0 = diagonalCommutatorPairing hk i (Pi.single j 1)) ∧
    jacobiCoefficientMap (diagonalCommutatorPairing hk) (fun p => (c.coeff p).1) = 0

/-- The groups admitting a chart with a two-dimensional central layer and the
normalized first action coordinate. -/
def HasDiagonalTwoScalarChart {k r : ℕ} (d : ℕ) (hk : r ≤ k) (G : FiniteGrp.{0}) : Prop :=
  ∃ c : CentralThirdLayerRelatorData d k 2,
    DiagonalTwoScalarRelators hk c ∧ Nonempty (CentralThirdLayerChart c G)

/-- The coefficient cardinality bounds the group classes charted at a fixed rank. -/
theorem gWith_diagonalTwoScalarChart_le {d k r : ℕ} (hd : r ≤ d) (hk : r ≤ k) :
    gWith (HasDiagonalTwoScalarChart d hk) (2 ^ ((2 + k) + d)) ≤
      2 ^ ((k + 2) * (d * (d + 1) / 2) + d * k + 2 * k - (d.choose 3 - (d - r).choose 3)) := by
  let X := {c : CentralThirdLayerRelatorData d k 2 // DiagonalTwoScalarRelators hk c}
  let e (c : X) : CentralThirdLayerTwoScalarCoefficients (d := d) hk :=
    (⟨fun p => (c.val.coeff p).1, c.property.2⟩, (fun p => (c.val.coeff p).2),
      c.val.lowerSquare, fun i j => c.val.action i j 1)
  have he : Function.Injective e := by
    intro a b hab
    apply Subtype.ext
    have hfst := congrArg (fun c : CentralThirdLayerTwoScalarCoefficients (d := d) hk => c.1.val) hab
    have hsnd := congrArg (fun c : CentralThirdLayerTwoScalarCoefficients (d := d) hk => c.2.1) hab
    have hlow := congrArg (fun c : CentralThirdLayerTwoScalarCoefficients (d := d) hk => c.2.2.1) hab
    have hfree := congrArg (fun c : CentralThirdLayerTwoScalarCoefficients (d := d) hk => c.2.2.2) hab
    have hc : a.val.coeff = b.val.coeff :=
      funext fun p => Prod.ext (congrFun hfst p) (congrFun hsnd p)
    have ha : a.val.action = b.val.action := by
      funext i j l
      fin_cases l
      · exact (a.property.1 i j).trans (b.property.1 i j).symm
      · exact congrFun (congrFun hfree i) j
    cases a with
    | mk a ha' =>
      cases b with
      | mk b hb' =>
        cases a
        cases b
        simp only at hc hlow ha
        cases hc
        cases hlow
        cases ha
        rfl
  calc
    _ ≤ Nat.card X := gWith_centralThirdLayerChart_le (DiagonalTwoScalarRelators hk)
    _ ≤ Nat.card (CentralThirdLayerTwoScalarCoefficients (d := d) hk) :=
      Nat.card_le_card_of_injective e he
    _ = _ := card_centralThirdLayerTwoScalarCoefficients hd hk

/-- Admissible ranks above the selected threshold for the normalized scalar pairing. -/
abbrev ThirdLayerTwoScalarRankAtLeast (d k s : ℕ) :=
  {r : Fin (d + 1) // s ≤ r.val ∧ r.val ≤ k}

/-- Ranks at least three for the normalized scalar pairing. -/
abbrev ThirdLayerTwoScalarLargeRank (d k : ℕ) := ThirdLayerTwoScalarRankAtLeast d k 3

/-- The groups admitting a normalized first action coordinate above the selected rank threshold. -/
def HasRankAtLeastTwoScalarChart (d k s : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ r : ThirdLayerTwoScalarRankAtLeast d k s, HasDiagonalTwoScalarChart d r.property.2 G

/-- The groups admitting a normalized first action coordinate of rank at least three. -/
def HasLargeRankTwoScalarChart (d k : ℕ) (G : FiniteGrp.{0}) : Prop :=
  HasRankAtLeastTwoScalarChart d k 3 G

/-- Taking the union over ranks costs at most a factor of `d + 1`. -/
theorem gWith_rankAtLeastTwoScalarChart_le (d k s : ℕ) :
    gWith (HasRankAtLeastTwoScalarChart d k s) (2 ^ ((2 + k) + d)) ≤
      (d + 1) * 2 ^ ((k + 2) * (d * (d + 1) / 2) + d * k + 2 * k - (d.choose 3 - (d - s).choose 3)) := by
  classical
  let I := ThirdLayerTwoScalarRankAtLeast d k s
  let n := 2 ^ ((2 + k) + d)
  let B := 2 ^ ((k + 2) * (d * (d + 1) / 2) + d * k + 2 * k - (d.choose 3 - (d - s).choose 3))
  let Y (i : I) := classesWith (HasDiagonalTwoScalarChart d i.property.2) n
  have hunion : classesWith (HasRankAtLeastTwoScalarChart d k s) n = ⋃ i : I, Y i := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨G, ⟨hG, i, hi⟩, he⟩
      exact ⟨i, G, ⟨hG, hi⟩, he⟩
    · rintro ⟨i, G, ⟨hG, hi⟩, he⟩
      exact ⟨G, ⟨hG, i, hi⟩, he⟩
  have hI : Fintype.card I ≤ d + 1 :=
    (Fintype.card_le_of_injective (Subtype.val : I → Fin (d + 1))
      Subtype.val_injective).trans_eq (Fintype.card_fin (d + 1))
  have hb (i : I) : gWith (HasDiagonalTwoScalarChart d i.property.2) n ≤ B := by
    apply (gWith_diagonalTwoScalarChart_le (Nat.le_of_lt_succ i.val.isLt) i.property.2).trans
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.sub_le_sub_left
    apply Nat.sub_le_sub_left
    exact Nat.choose_le_choose 3 (Nat.sub_le_sub_left i.property.1 d)
  calc
    _ ≤ ∑ i : I, gWith (HasDiagonalTwoScalarChart d i.property.2) n := by
      change (classesWith (HasRankAtLeastTwoScalarChart d k s) n).ncard ≤ ∑ i : I, (Y i).ncard
      rw [hunion]
      exact Set.ncard_iUnion_le_of_fintype Y
    _ ≤ ∑ _i : I, B := Finset.sum_le_sum (fun i _ => hb i)
    _ = Fintype.card I * B := by simp
    _ ≤ _ := Nat.mul_le_mul_right B hI

/-- Taking the union over ranks at least three costs at most a factor of `d + 1`. -/
theorem gWith_largeRankTwoScalarChart_le (d k : ℕ) :
    gWith (HasLargeRankTwoScalarChart d k) (2 ^ ((2 + k) + d)) ≤
      (d + 1) * 2 ^ ((k + 2) * (d * (d + 1) / 2) + d * k + 2 * k - (d.choose 3 - (d - 3).choose 3)) :=
  gWith_rankAtLeastTwoScalarChart_le d k 3

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_diagonalTwoScalarChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_diagonalTwoScalarChart_le

/-- info: 'Erdos1160.Higman.gWith_largeRankTwoScalarChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_largeRankTwoScalarChart_le
