module

public import Erdos1160.HigmanSimsBoundedHomCount
public import Erdos1160.HigmanSimsBreadthFeasibility

meta import Lean.Elab.Tactic.Omega

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators
attribute [local instance] simsReadLayerCommGroup

variable {G : Type*} [Group G] [Finite G] {n s : ℕ} {L : SimsWeightChartLayout n 1}

/-- The bounded graded maps between two fixed actual abelian layers. -/
abbrev SimsBoundedGradedAdjoint (G : Type*) [Group G] (u b : ℕ) :=
  {f : SimsReadAddLayer G u →+ SimsReadAddLayer G (1 + u) // Nat.card f.range ≤ 2 ^ b}

/-- The ordinary bracket against each core mark is a map in the bounded alphabet. -/
noncomputable def SimsCurrentSites.gradedAdjoint (P : SimsCurrentSites L s) (X : SimsActualWeightChart G L)
    {u : ℕ} (hu : 0 < u) (k : Fin s) : SimsBoundedGradedAdjoint G u (P.breadth X u) := by
  let z := X.homogeneousMark 1 (P.mark k) (P.weight_mark k).ge
  have hz : z ∈ P.markedCore X := AddSubgroup.subset_closure (Set.mem_range_self k)
  refine ⟨simsRightHomogeneousBracket G 1 u z, ?_⟩
  obtain ⟨h, hmax⟩ := exists_simsReferenceMaxAdjoint (P.markedCore X) u
  have hm := simsMaxAdjointOrder_eq_of_max (P.markedCore X) u h hmax
  exact (hmax ⟨z, hz⟩).trans_eq (hm.symm.trans (P.breadth_spec X hu).2)

/-- A common cap bounds all core maps on fixed consecutive ordinary layers. -/
theorem card_simsBoundedGradedAdjointTuples_le (X : SimsActualWeightChart G L)
    {s u b : ℕ} (hu : 0 < u) (hb : b ≤ ∑ t, X.radixExponent (u + 1) t) :
    let x := ∑ t, X.radixExponent u t
    let y := ∑ t, X.radixExponent (u + 1) t
    Nat.card (Fin s → SimsBoundedGradedAdjoint G u b) ≤ 2 ^ (s * (b * (x + y - b + 1))) := by
  intro x y
  have hY : Nat.card (SimsReadAddLayer G (1 + u)) = 2 ^ y := by
    rw [Nat.add_comm 1 u]
    exact X.card_homogeneousLayer_eq_two_pow (Nat.succ_pos u)
  have h := card_simsBoundedAddHom_le (SimsReadAddLayer G u) (SimsReadAddLayer G (1 + u))
    (X.card_homogeneousLayer_eq_two_pow hu) hY hb
  rw [Nat.card_fun, Nat.card_fin, Nat.mul_comm s, pow_mul]
  exact Nat.pow_le_pow_left h s

/-- The maximal core breadth supplies the cap for the actual graded adjoints. -/
theorem SimsCurrentSites.card_gradedAdjointTuples_le (P : SimsCurrentSites L s) (X : SimsActualWeightChart G L)
    {u : ℕ} (hu : 0 < u) :
    let x := ∑ t, X.radixExponent u t
    let y := ∑ t, X.radixExponent (u + 1) t
    let b := P.breadth X u
    Nat.card (Fin s → SimsBoundedGradedAdjoint G u b) ≤ 2 ^ (s * (b * (x + y - b + 1))) :=
  card_simsBoundedGradedAdjointTuples_le X hu ((P.breadth_le_min X hu).trans (min_le_right _ _))

end Erdos1160.Higman
