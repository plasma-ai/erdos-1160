module

public import Erdos1160.HigmanSimsActualWeightChart
public import Erdos1160.Classes

import Mathlib.GroupTheory.Nilpotent

/-!
# Counting isomorphism classes by complete Sims chart codes
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup

variable {G H : Type*} [Group G] [Group H]

private noncomputable def simsWeightOneEquivStripOfBot (G : Type*) [Group G]
    (cut : ℕ) (hbot : simsWeightSubgroup G cut = ⊥) :
    G ≃* simsWeightStrip G 1 cut := by
  let q := simsWeightStripMap G 1 cut
  have hker : q.ker = ⊥ := by
    change (simsWeightStripMap G 1 cut).ker = ⊥
    rw [simsWeightStripMap_ker, hbot, MonoidHom.comap_bot]
    exact (MonoidHom.ker_eq_bot_iff _).mpr Subtype.val_injective
  exact (Subgroup.topEquiv (G := G)).symm.trans
    (MulEquiv.ofBijective q ⟨(MonoidHom.ker_eq_bot_iff _).mp hker,
      simsWeightStripMap_surjective G 1 cut⟩)

/-- Equal ordered radix blocks and complete realized word arrays determine
the ambient group up to isomorphism. -/
theorem SimsStoredWeightChart.mulEquiv [Finite G] [Finite H]
    [Group.IsNilpotent G] [Group.IsNilpotent H] {n : ℕ}
    {layout : SimsWeightChartLayout n 1} {ord : List (Fin n)}
    (X : SimsStoredWeightChart G layout ord) (Y : SimsStoredWeightChart H layout ord)
    (hblocks : ∀ j, List.ofFn (X.actual.radixExponent j) = List.ofFn (Y.actual.radixExponent j))
    (hpower : X.power = Y.power)
    (hbracket : ∀ a b, a < b → ∀ c, X.bracket a b c = Y.bracket a b c) :
    Nonempty (G ≃* H) := by
  obtain ⟨dG, hG⟩ := (Subgroup.nilpotent_iff_lowerCentralSeries (G := G)).mp inferInstance
  obtain ⟨dH, hH⟩ := (Subgroup.nilpotent_iff_lowerCentralSeries (G := H)).mp inferInstance
  let cut := max dG dH + 1
  have hG' : simsWeightSubgroup G (dG + 1) = ⊥ := by
    simpa only [simsWeightSubgroup, Nat.add_sub_cancel] using hG
  have hH' : simsWeightSubgroup H (dH + 1) = ⊥ := by
    simpa only [simsWeightSubgroup, Nat.add_sub_cancel] using hH
  have hcutG : simsWeightSubgroup G cut = ⊥ :=
    le_bot_iff.mp ((simsWeightSubgroup_antitone (G := G)
      (Nat.add_le_add_right (le_max_left dG dH) 1)).trans_eq hG')
  have hcutH : simsWeightSubgroup H cut = ⊥ :=
    le_bot_iff.mp ((simsWeightSubgroup_antitone (G := H)
      (Nat.add_le_add_right (le_max_right dG dH) 1)).trans_eq hH')
  have hcut : 1 ≤ cut := Nat.succ_le_succ (Nat.zero_le _)
  have hdepth : cut ≤ 1 + cut + 1 := by omega
  obtain ⟨e, _⟩ := exists_simsWeightStripEquiv_of_actualCharts X Y hcut hdepth
    (fun j _ _ => hblocks j) hpower (fun a b hab c _ _ => hbracket a b hab c)
  exact ⟨(simsWeightOneEquivStripOfBot G cut hcutG).trans
    (e.trans (simsWeightOneEquivStripOfBot H cut hcutH).symm)⟩

/-- A complete code fixes the shared layout, the ordered radix blocks, and
the power and commutator arrays of a chart. -/
structure SimsStoredWeightChartCode where
  size : ℕ
  layout : SimsWeightChartLayout size 1
  radixExponent : ∀ j, Fin (layout.layerSize j) → ℕ
  power : Fin size → Fin size → ℕ
  bracket : Fin size → Fin size → Fin size → ℕ

/-- A group realizes the code when the stored chart on its
actual marks has the recorded coefficients. -/
def SimsStoredWeightChartCode.RealizedBy (C : SimsStoredWeightChartCode) (G : Type*) [Group G] : Prop :=
  ∃ X : SimsStoredWeightChart G C.layout (List.finRange C.size),
    (∀ j, List.ofFn (X.actual.radixExponent j) = List.ofFn (C.radixExponent j)) ∧
    X.power = C.power ∧
    ∀ a b, a < b → ∀ c, X.bracket a b c = C.bracket a b c

/-- A finite cover by complete chart codes bounds the isomorphism classes
of 2-groups with the stated property. The code family may use different
layouts for different recorded profiles. -/
theorem gWith_le_nat_card_of_simsStoredWeightChartCode {m : ℕ} {C : Type*} [Finite C]
    (code : C → SimsStoredWeightChartCode) (P : FiniteGrp.{0} → Prop)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ m → P G →
      ∃ i : C, (code i).RealizedBy G) : gWith P (2 ^ m) ≤ Nat.card C := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S := classesWith P (2 ^ m)
  have hrep (x : S) : ∃ G : FiniteGrp.{0}, Nat.card G = 2 ^ m ∧ P G ∧ cls G = x.val := by
    obtain ⟨G, ⟨hG, hP⟩, he⟩ := x.property
    exact ⟨G, hG, hP, he⟩
  choose G hG hP hcls using hrep
  choose index hindex using fun x => hcover (G x) (hG x) (hP x)
  have hindex_injective : Function.Injective index := by
    intro x y hxy
    obtain ⟨X, hXblocks, hXpower, hXbracket⟩ := hindex x
    have hy : (code (index x)).RealizedBy (G y) := hxy.symm ▸ hindex y
    obtain ⟨Y, hYblocks, hYpower, hYbracket⟩ := hy
    let : Group.IsNilpotent (G x) := (IsPGroup.of_card (hG x)).isNilpotent
    let : Group.IsNilpotent (G y) := (IsPGroup.of_card (hG y)).isNilpotent
    have he := X.mulEquiv Y (fun j => (hXblocks j).trans (hYblocks j).symm)
      (hXpower.trans hYpower.symm)
      (fun a b hab c => (hXbracket a b hab c).trans (hYbracket a b hab c).symm)
    exact Subtype.ext ((hcls x).symm.trans (((cls_eq_iff _ _).mpr he).trans (hcls y)))
  exact Nat.card_le_card_of_injective index hindex_injective

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.SimsStoredWeightChart.mulEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsStoredWeightChart.mulEquiv

/--
info: 'Erdos1160.Higman.gWith_le_nat_card_of_simsStoredWeightChartCode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_le_nat_card_of_simsStoredWeightChartCode
