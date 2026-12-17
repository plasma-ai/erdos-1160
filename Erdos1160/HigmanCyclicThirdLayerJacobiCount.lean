module

public import Erdos1160.HigmanCyclicThirdLayerChart
public import Erdos1160.HigmanJacobiProfile
public import Erdos1160.HigmanThirdLayerRankOneUnion

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- The action is fixed by the two chosen bases and the upper
commutator coefficients satisfy Jacobi. -/
def DiagonalCyclicThirdLayerRelators {d k r : ℕ} (hk : r ≤ k) (c : CyclicThirdLayerRelatorData d k) : Prop :=
  (c.action = fun i j => diagonalCommutatorPairing hk i (Pi.single j 1)) ∧
    jacobiCoefficientMap (diagonalCommutatorPairing hk) (fun p => (c.coeff p).1) = 0

/-- A diagonal cyclic chart with its Jacobi constraints. -/
def HasDiagonalCyclicThirdLayerChart {k r : ℕ} (d : ℕ) (hk : r ≤ k) (G : FiniteGrp.{0}) : Prop :=
  ∃ c : CyclicThirdLayerRelatorData d k,
    DiagonalCyclicThirdLayerRelators hk c ∧ Nonempty (CyclicThirdLayerChart c G)

private abbrev DiagonalCyclicThirdLayerCode {d k r : ℕ} (hk : r ≤ k) :=
  (jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hk)).ker × (Idx d → ZMod 4) × (Fin k → ZMod 4)

/-- There are two free bits per upper relator in the cyclic central layer.
The lower coefficients are counted in the Jacobi kernel. -/
theorem gWith_diagonalCyclicThirdLayerChart_le {d k r : ℕ} (hd : r ≤ d) (hk : r ≤ k) :
    gWith (HasDiagonalCyclicThirdLayerChart d hk) (2 ^ ((2 + k) + d)) ≤
      2 ^ ((k + 2) * (d * (d + 1) / 2) + 2 * k - (d.choose 3 - (d - r).choose 3)) := by
  let X := {c : CyclicThirdLayerRelatorData d k // DiagonalCyclicThirdLayerRelators hk c}
  let e (c : X) : DiagonalCyclicThirdLayerCode (d := d) hk :=
    (⟨fun p => (c.val.coeff p).1, c.property.2⟩, (fun p => (c.val.coeff p).2), c.val.lowerSquare)
  have he : Function.Injective e := by
    intro a b hab
    apply Subtype.ext
    have hfst := congrArg (fun c : DiagonalCyclicThirdLayerCode (d := d) hk => c.1.val) hab
    have hsnd := congrArg (fun c : DiagonalCyclicThirdLayerCode (d := d) hk => c.2.1) hab
    have hlow := congrArg (fun c : DiagonalCyclicThirdLayerCode (d := d) hk => c.2.2) hab
    have hc : a.val.coeff = b.val.coeff :=
      funext fun p => Prod.ext (congrFun hfst p) (congrFun hsnd p)
    have ha : a.val.action = b.val.action := a.property.1.trans b.property.1.symm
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
    _ ≤ Nat.card X := gWith_cyclicThirdLayerChart_le (DiagonalCyclicThirdLayerRelators hk)
    _ ≤ Nat.card (DiagonalCyclicThirdLayerCode (d := d) hk) := Nat.card_le_card_of_injective e he
    _ = _ := by
      unfold DiagonalCyclicThirdLayerCode
      simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod,
        Nat.card_eq_fintype_card (α := Idx d), card_idx, card_ker_diagonalJacobi hd hk]
      change _ * ((2 ^ 2) ^ _ * (2 ^ 2) ^ _) = _
      simp only [← pow_mul, ← pow_add]
      have h := finrank_ker_diagonalJacobi_add_choose hd hk
      congr 1
      rw [Nat.add_mul]
      omega

/-- Keep the normalized action rank among the finite chart parameters. -/
def HasLargeRankCyclicThirdLayerChart (d k : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ r : {r : Fin (d + 1) // 3 ≤ r.val ∧ r.val ≤ k}, HasDiagonalCyclicThirdLayerChart d r.property.2 G

/-- The rank index costs at most a factor of d+1 after retaining the
saving for rank three. -/
theorem gWith_largeRankCyclicThirdLayerChart_le (d k : ℕ) :
    gWith (HasLargeRankCyclicThirdLayerChart d k) (2 ^ ((2 + k) + d)) ≤
      (d + 1) * 2 ^ ((k + 2) * (d * (d + 1) / 2) + 2 * k - (d.choose 3 - (d - 3).choose 3)) := by
  classical
  let I := {r : Fin (d + 1) // 3 ≤ r.val ∧ r.val ≤ k}
  let n := 2 ^ ((2 + k) + d)
  let B := 2 ^ ((k + 2) * (d * (d + 1) / 2) + 2 * k - (d.choose 3 - (d - 3).choose 3))
  let Q (i : I) := HasDiagonalCyclicThirdLayerChart d i.property.2
  have hI : Fintype.card I ≤ d + 1 :=
    (Fintype.card_le_of_injective (Subtype.val : I → Fin (d + 1))
      Subtype.val_injective).trans_eq (Fintype.card_fin (d + 1))
  have hb (i : I) : gWith (Q i) n ≤ B := by
    apply (gWith_diagonalCyclicThirdLayerChart_le (Nat.le_of_lt_succ i.val.isLt) i.property.2).trans
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.sub_le_sub_left
    apply Nat.sub_le_sub_left
    exact Nat.choose_le_choose 3 (Nat.sub_le_sub_left i.property.1 d)
  calc
    _ ≤ ∑ i : I, gWith (Q i) n := gWith_le_sum_of_order_cover Q (fun _ _ h => h)
    _ ≤ ∑ _i : I, B := Finset.sum_le_sum fun i _ => hb i
    _ = Fintype.card I * B := by simp
    _ ≤ _ := Nat.mul_le_mul_right B hI

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_largeRankCyclicThirdLayerChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_largeRankCyclicThirdLayerChart_le
