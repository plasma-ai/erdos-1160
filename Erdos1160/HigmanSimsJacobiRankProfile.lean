module

public import Erdos1160.HigmanSimsFixedMixedProfile
public import Erdos1160.HigmanSimsJacobiFirstTable
public import Erdos1160.HigmanSimsProfileUnion

import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
meta import Lean.Elab.Tactic.Omega

/-!
# Counting scalar Jacobi profiles by action rank
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

local notation "𝔽₂" => ZMod 2
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {m d c : ℕ} {P : SimsOuterProfile m d c}

namespace SimsOuterProfile.Witness

variable {G : Type*} [Group G] [Finite G] {W : P.Witness G}

/-- A scalar action of this rank occurs on an actual third-layer coordinate. -/
def HasScalarJacobiRank (W : P.Witness G) (a : ℕ) : Prop :=
  ∃ (D : W.BinaryLeadingData) (t : Fin (P.layout.layerSize 3)) (J : W.BinaryScalarJacobiData D t),
    Module.finrank 𝔽₂ J.action.range = a

/-- With binary radices in the first three layers and a single third mark,
every witness belongs to a positive rank bounded by both input dimensions. -/
theorem exists_hasScalarJacobiRank [Group.IsNilpotent G] (W : P.Witness G)
    (h₁ : ∀ j, P.radixExponent 1 j = 1) (h₂ : ∀ j, P.radixExponent 2 j = 1)
    (h₃ : ∀ j, P.radixExponent 3 j = 1) (hsize : P.layout.layerSize 3 = 1) :
    ∃ a ∈ Finset.Icc 1 (min (P.layout.layerSize 1) (P.layout.layerSize 2)), W.HasScalarJacobiRank a := by
  obtain ⟨D⟩ := W.nonempty_binaryLeadingData h₁ h₂
  let t : Fin (P.layout.layerSize 3) := ⟨0, by omega⟩
  obtain ⟨J⟩ := W.nonempty_binaryScalarJacobiData D h₃ t
  refine ⟨_, Finset.mem_Icc.mpr ⟨?_, le_min ?_ ?_⟩, D, t, J, rfl⟩
  · by_contra! hz
    have hr : Module.finrank 𝔽₂ J.action.range = 0 := by omega
    exact J.nonzero (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hr))
  · simpa only [SimsBinaryLayer, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      using J.action.finrank_range_le
  · have hd := Submodule.finrank_le J.action.range
    simpa only [SimsBinaryLayer, Module.finrank_linearMap_self, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] using hd

/-- The only weight-three coordinate reads every selected mixed digit from
the scalar action on the corresponding first and second basis vectors. -/
theorem BinaryScalarJacobiData.selectedMixedTable_eq {D : W.BinaryLeadingData} {t : Fin (P.layout.layerSize 3)}
    (J : W.BinaryScalarJacobiData D t) (h₃ : P.layout.layerSize 3 = 1) :
    W.chart.selectedMixedTable P.sites = fun i _ =>
      (J.action (Pi.basisFun 𝔽₂ _ (P.sites.core (P.sites.mixedSite i).2))
        (Pi.basisFun 𝔽₂ _ (P.sites.mixedSite i).1)).val := by
  funext i u
  have hu : u = t := Fin.ext (by have := u.isLt; have := t.isLt; omega)
  subst u
  exact (J.entry (P.sites.mixedSite i).1 (P.sites.core (P.sites.mixedSite i).2)).symm

/-- The joint action and first table replace the first and selected mixed
leading costs. The higher core rows and positive-excess costs remain. -/
noncomputable def jacobiBracketExponent (W : P.Witness G) (a : ℕ) : ℕ :=
  simsJacobiFirstTableExponent (P.layout.layerSize 1) (P.layout.layerSize 2) a +
    (P.sites.higherLeadingCost P.radixExponent +
      ∑ j ∈ Finset.range (c - 2), P.sites.positiveExcessCost W.chart.actual (j + 1))

/-- The radix and breadth data fix the continuation cost across witnesses. -/
theorem jacobiBracketExponent_eq {H : Type*} [Group H] [Finite H] (W : P.Witness G) (V : P.Witness H) (a : ℕ) :
    W.jacobiBracketExponent a = V.jacobiBracketExponent a := by
  unfold jacobiBracketExponent
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  have hj : 0 < 2 + (j + 1) := by omega
  simp only [SimsCurrentSites.positiveExcessCost, W.radix, V.radix, W.breadth _ hj, V.breadth _ hj]

end SimsOuterProfile.Witness

/-- Count the classes at one action rank with prescribed power words. -/
theorem gWith_simsJacobiRankProfilePower_le {R : Type} [Group R] [Finite R] [Group.IsNilpotent R]
    (V : P.Witness R) (a : ℕ) (h₂ : ∀ j, P.radixExponent 2 j = 1) (h₃ : P.layout.layerSize 3 = 1) :
    gWith (fun G => ∃ W : P.Witness G, W.chart.power = V.chart.power ∧ W.HasScalarJacobiRank a) (2 ^ m) ≤
      2 ^ V.jacobiBracketExponent a := by
  classical
  let K := simsJacobiFirstTables P a
  let : Finite (SimsProfileScalarAction P) := Finite.of_injective
    (fun f : SimsProfileScalarAction P => fun x y => f x y)
    (fun _ _ he => LinearMap.ext fun x => LinearMap.ext fun y => congrFun (congrFun he x) y)
  let first (k : K) := k.val.2
  let mixed (k : K) (i : P.sites.Mixed) (_ : Fin (P.layout.layerSize 3)) :=
    (k.val.1 (Pi.basisFun 𝔽₂ _ (P.sites.core (P.sites.mixedSite i).2))
      (Pi.basisFun 𝔽₂ _ (P.sites.mixedSite i).1)).val
  refine (gWith_le_of_order_cover ?_).trans ((gWith_simsLeadingKeyProfilePower_le V first mixed h₂).trans ?_)
  · rintro G _ ⟨W, hp, D, t, J, hJ⟩
    have hmem := J.mem_jacobiFirstTables
    rw [hJ] at hmem
    let k : K := ⟨(J.action, W.chart.firstBinaryTable), hmem⟩
    exact ⟨W, hp, k, rfl, J.selectedMixedTable_eq h₃⟩
  · exact (Nat.mul_le_mul_right _ (card_simsJacobiFirstTables_le P a)).trans_eq (pow_add _ _ _).symm

/-- Sum over the possible power arrays at a fixed rank. Any witness of the
profile supplies the common exponent. -/
theorem gWith_simsJacobiRankOuterProfile_le {R : Type*} [Group R] [Finite R] (V : P.Witness R) (a : ℕ)
    (h₂ : ∀ j, P.radixExponent 2 j = 1) (h₃ : P.layout.layerSize 3 = 1) :
    gWith (fun G => ∃ W : P.Witness G, W.HasScalarJacobiRank a) (2 ^ m) ≤
      2 ^ (simsPowerArrayExponent P.layout P.radixExponent c + V.jacobiBracketExponent a) := by
  refine gWith_simsOuterProfilePowerUnion_le P (fun _ W => W.HasScalarJacobiRank a) _ ?_
  intro G hG W _
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  exact (gWith_simsJacobiRankProfilePower_le W a h₂ h₃).trans_eq
    (congrArg (fun e => 2 ^ e) (W.jacobiBracketExponent_eq V a))

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.gWith_simsJacobiRankOuterProfile_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_simsJacobiRankOuterProfile_le

/--
info: 'Erdos1160.Higman.SimsOuterProfile.Witness.exists_hasScalarJacobiRank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsOuterProfile.Witness.exists_hasScalarJacobiRank
