module

public import Erdos1160.ElementaryExtensionChart
public import Mathlib.Data.Fin.VecNotation
import Erdos1160.DihedralBinaryKernelCount

/-!
# Counting rank-five charts with a pointwise-fixed kernel

One fixed lift and two rotation orbits determine a chart. The rotation
norms determine both within-orbit swaps and two of the four cross swaps.
-/

@[expose] public section

open CategoryTheory GroupExtension

namespace Erdos1160

/-- The five binary quotient coordinates of a rank-five extension. -/
abbrev RankFivePointwiseQuotient := Multiplicative (Fin 5 → ZMod 2)

/-- The independent action, square, and swap data. -/
abbrev RankFivePointwiseData (N : Type) [Group N] :=
  MulAut N × (Fin 3 → N) × (Fin 2 → N)

/-- Only the fixed lift may act nontrivially on the kernel. -/
def pointwiseChartAction {N : Type} [Group N] (d : RankFivePointwiseData N)
    (i : Fin 5) : MulAut N :=
  if i = 0 then d.1 else 1

/-- Squares agree within each orbit. -/
def pointwiseChartSquare {N : Type} [Group N] (d : RankFivePointwiseData N) (i : Fin 5) : N :=
  ![d.2.1 0, d.2.1 1, d.2.1 1, d.2.1 2, d.2.1 2] i

/-- The swaps determined by the norm and seed data. -/
def pointwiseChartSwap {N : Type} [Group N] (d : RankFivePointwiseData N) (i j : Fin 5) : N :=
  (![![1, 1, 1, 1, 1],
     ![1, 1, (d.2.1 1)⁻¹ ^ 3, d.2.2 0, d.2.2 1],
     ![1, 1, 1, (d.2.2 0)⁻¹ * (d.2.2 1)⁻¹, d.2.2 0],
     ![1, 1, 1, 1, (d.2.1 2)⁻¹ ^ 3],
     ![1, 1, 1, 1, 1]] : Fin 5 → Fin 5 → N) i j

/-- An ordered extension chart encoded by the fixed lift's action, three
squares, and two swaps. -/
def RankFivePointwiseRotationChart (N : Type) [Group N] (E : FiniteGrp.{0}) : Prop :=
  ∃ (S : GroupExtension N E RankFivePointwiseQuotient) (x : Fin 5 → E)
    (d : RankFivePointwiseData N),
    Function.Bijective (elementaryExtensionWord S x) ∧
    (∀ i, S.conjAct (x i) = pointwiseChartAction d i) ∧
    (∀ i, x i ^ 2 = S.inl (pointwiseChartSquare d i)) ∧
    ∀ i j, i < j → x j * x i = S.inl (pointwiseChartSwap d i j) * (x i * x j)

/-- Bound the charts over one fixed order-eight kernel. -/
theorem gWith_rank_five_pointwise_rotation_chart_le (N : Type) [Group N] [Finite N]
    (hN : Nat.card N = 8) (n : ℕ) :
    gWith (RankFivePointwiseRotationChart N) n ≤ 512 * 8 ^ 5 := by
  classical
  let P := RankFivePointwiseRotationChart N
  let C := classesWith P n
  let : Finite C := (classesWith_finite P n).to_subtype
  have hrep (c : C) : ∃ E : FiniteGrp.{0}, P E ∧ cls E = c.val := by
    obtain ⟨E, ⟨_, hP⟩, hE⟩ := c.property
    exact ⟨E, hP, hE⟩
  choose E hP hcls using hrep
  choose S x d hbij hact hsq hswap using hP
  have hd : Function.Injective d := by
    intro c c' h
    have he := mulEquiv_of_same_elementary_lifts (S c) (S c') (x c) (x c')
      (fun i => (hact c i).trans (by rw [h]; exact (hact c' i).symm))
      (fun i => ⟨pointwiseChartSquare (d c) i, hsq c i, by rw [h]; exact hsq c' i⟩)
      (fun i j hij => ⟨pointwiseChartSwap (d c) i j, hswap c i j hij, by rw [h]; exact hswap c' i j hij⟩)
      (hbij c) (hbij c')
    exact Subtype.ext ((hcls c).symm.trans (((cls_eq_iff _ _).2 he).trans (hcls c')))
  let : Finite (MulAut N) :=
    Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  have hA : Nat.card (MulAut N) ≤ 512 := by
    have hr := rank_le_of_card_two_pow N (a := 3) hN
    exact (card_mulAut_le_card_pow_rank N).trans
      (by rw [hN]; exact Nat.pow_le_pow_right (by decide) hr)
  change Nat.card C ≤ _
  apply (Nat.card_le_card_of_injective d hd).trans
  change Nat.card (MulAut N × (Fin 3 → N) × (Fin 2 → N)) ≤ _
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin, hN]
  exact Nat.mul_le_mul_left _ (by decide : (8 : ℕ) ^ 3 * 8 ^ 2 ≤ 8 ^ 5) |>.trans'
    (Nat.mul_le_mul_right _ hA)

end Erdos1160

/-- info: 'Erdos1160.gWith_rank_five_pointwise_rotation_chart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_rank_five_pointwise_rotation_chart_le
