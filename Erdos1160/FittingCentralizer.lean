module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Solvable

import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# A centralizer bound for solvable groups
-/

@[expose] public section

namespace Erdos1160

/-- In a solvable group, a normal subgroup containing every normal nilpotent
subgroup contains its own centralizer. -/
theorem centralizer_le_of_normal_nilpotent_le {G : Type*} [Group G] [Group.IsSolvable G]
    (F : Subgroup G) [F.Normal]
    (hF : ∀ D : Subgroup G, D.Normal → Group.IsNilpotent D → D ≤ F) :
    Subgroup.centralizer (F : Set G) ≤ F := by
  let C := Subgroup.centralizer (F : Set G)
  let : C.Normal := inferInstanceAs (Subgroup.centralizer (F : Set G)).Normal
  let D (n : ℕ) := (derivedSeries C n).map C.subtype
  have hD (n : ℕ) : D n ≤ C := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hD₀ : D 0 = C := by
    change (derivedSeries C 0).map C.subtype = C
    rw [derivedSeries_zero, Subgroup.map_top, Subgroup.range_subtype]
  have hstep (n : ℕ) (hn : D (n + 1) ≤ F) : D n ≤ F := by
    have hnormal : ((derivedSeries C n).map C.subtype).Normal := inferInstance
    apply hF (D n) hnormal
    apply (Subgroup.isNilpotent_iff_lowerCentralSeries (D n)).mpr
    refine ⟨2, ?_⟩
    have hcomm : ⁅D n, D n⁆ = D (n + 1) := by
      change ⁅(derivedSeries C n).map C.subtype, (derivedSeries C n).map C.subtype⁆ =
        (derivedSeries C (n + 1)).map C.subtype
      rw [derivedSeries_succ, Subgroup.map_commutator]
    rw [show (2 : ℕ) = 1 + 1 by rfl, Subgroup.lowerCentralSeries_succ,
      Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero, hcomm]
    exact Subgroup.commutator_eq_bot_iff_le_centralizer.mpr
      (hn.trans (Subgroup.le_centralizer_iff.mp (hD n)))
  have hdesc (n : ℕ) : D n ≤ F → C ≤ F := by
    induction n with
    | zero => exact fun h => hD₀ ▸ h
    | succ n ih => exact fun hn => ih (hstep n hn)
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := C)
  apply hdesc n
  change (derivedSeries C n).map C.subtype ≤ F
  rw [hn, Subgroup.map_bot]
  exact bot_le

end Erdos1160

/-- info: 'Erdos1160.centralizer_le_of_normal_nilpotent_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.centralizer_le_of_normal_nilpotent_le
