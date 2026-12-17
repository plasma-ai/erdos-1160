module

public import Erdos1160.RankFiveFourTwoTwoTopRows
public import Erdos1160.RankFiveMixedSixteenTopCharts
public import Erdos1160.RankFiveFourTwoTwoAutomorphisms

/-!
# The trivial projected action cover

The canonical inversion row belongs to the inversion family. The other four
rows give the corresponding marked charts for the trivial projected action.
-/

@[expose] public section

open CategoryTheory GroupExtension

namespace Erdos1160

local notation "N₁₆" => InversionMixedKernelSixteen
local notation "Q₅" => RankFiveInversionBinaryQuotient

local instance topProjectionFintype : Fintype N₁₆ :=
  inferInstanceAs (Fintype (ZMod 4 × (Fin 2 → ZMod 2)))
local instance topProjectionDecidableEq : DecidableEq N₁₆ :=
  inferInstanceAs (DecidableEq (ZMod 4 × (Fin 2 → ZMod 2)))

private theorem topMarkingRow_eq_chart (k : Fin 4) (i : Fin 5) :
    topMarkingAut (topMarkingRow k.succ i) = mixedSixteenTopAction (mixedSixteenTopRow k i) :=
  MulEquiv.ext ((by decide +kernel : ∀ (l : Fin 4) (h : Fin 5) (a : N₁₆),
    topMarkingMap (topMarkingRow l.succ h) a = mixedSixteenTopMap (mixedSixteenTopRow l h) a) k i)

private theorem topMarkingInversionRow :
    topMarkingAut (topMarkingRow 0 0) = MulEquiv.inv N₁₆ :=
  MulEquiv.ext (by decide +kernel : ∀ a : N₁₆, topMarkingMap (topMarkingRow 0 0) a = a⁻¹)

/-- Cover the nontrivial action images whose elementary coordinates are fixed. -/
theorem rankFiveFourTwoTwo_top_chart_cover (P : FiniteGrp.{0})
    (S : GroupExtension N₁₆ P Q₅) (hΦ : S.inl.range = frattini P)
    (ht : ∀ x : P, ∃ (d : ZMod 2) (b : MixedSixteenPlane),
       S.conjAct x = mixedSixteenFullAut d b 0 mixedSixteenPlaneIdentity)
    (hne : ∃ x : P, S.conjAct x ≠ 1) :
    RankFiveMixedSixteenInvertingFrattini P ∨ RankFiveMixedSixteenTopCharts P := by
  have hy (x : P) (a : N₁₆) : (S.conjAct x a).toAdd.2 = a.toAdd.2 := by
    obtain ⟨d, b, h⟩ := ht x
    rw [h, mixedSixteenFullAut_second]
    simp
  obtain ⟨j, U, x, hU, hx, hmarks, hzero⟩ := rankFiveFourTwoTwo_top_marking S hΦ hne hy
  by_cases hj : j = 0
  · subst j
    exact Or.inl ⟨U, hU, hzero rfl, x 0, (hmarks 0).trans topMarkingInversionRow⟩
  · let k : Fin 4 := ⟨j.val - 1, by omega⟩
    have hk : k.succ = j := Fin.ext (by change j.val - 1 + 1 = j.val; omega)
    refine Or.inr ⟨k, U, x, hx, fun i => ?_⟩
    rw [← topMarkingRow_eq_chart, hk]
    exact hmarks i

end Erdos1160
