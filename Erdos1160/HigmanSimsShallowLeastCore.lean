module

public import Erdos1160.HigmanSimsBinaryLeastCore
public import Erdos1160.HigmanSimsJacobiProfileUnion
public import Erdos1160.HigmanSimsLeastCoreCover
public import Erdos1160.HigmanSimsPrescribedFirstSecond
public import Erdos1160.HigmanSimsShallowDecomposableBudget

import all Erdos1160.HigmanSimsShallowJacobiChart
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Count shallow profiles that use an intrinsic least Sims core
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators
open Submodule

local notation "𝔽₂" => ZMod 2
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem SimsFlag.length_le_rank_add_one {K V W : Type*}
    [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {β : V →ₗ[K] V →ₗ[K] W} {l : List V} (flag : SimsFlag β l) :
    l.length ≤ Module.finrank K W + 1 := by
  have hf : l.length ≤ Module.finrank K (map₂ β (simsListSpan K l) (simsListSpan K l)) + 1 := by
    induction flag with
    | nil => simp
    | singleton => simp
    | cons _ ha hout ih =>
      have hi := finrank_lt_finrank_of_lt (simsFlag_strict_cons ha hout)
      simp only [List.length_cons]
      omega
  exact hf.trans (Nat.add_le_add_right (Submodule.finrank_le _) _)

/-- A group has a shaped profile with the core size of its prescribed first
two ordinary layers. -/
def HasSimsShallowLeastCoreProfile (k : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ (P : SimsOuterProfile (3 * k) (2 * k) 5) (_W : P.Witness G) (S : SimsPrescribedFirstSecond G),
    SimsShallowJacobiShape P ∧ P.coreSize = S.flag.length

/-- The least-core size bound gives a Jacobi branch for a small core.
Every large core forces enough independent decomposable first-table forms. -/
theorem shallowJacobi_or_halfDecomposable_of_leastCore {k : ℕ} {G : FiniteGrp.{0}}
    (hk : 512 ≤ k) (hG : Nat.card G = 2 ^ (3 * k)) (hg : HasSimsShallowLeastCoreProfile k G) :
    HasSimsShallowJacobiProfile k G ∨ HasSimsShallowHalfDecomposable k G := by
  obtain ⟨P, W, S, hP, hcore⟩ := hg
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  obtain ⟨D⟩ := W.nonempty_binaryLeadingData hP.binaryFirst hP.binarySecond
  by_cases hs : 3 * P.coreSize ≤ 2 * k
  · obtain ⟨_, π₂, _, hπ₂, _⟩ := D.exists_intrinsicProjections S
    let : Module.Finite 𝔽₂ (OrdinaryLeadingSpace G) := Module.Finite.of_basis S.basis
    have hdim := LinearMap.finrank_le_finrank_of_surjective hπ₂
    change Module.finrank 𝔽₂ (OrdinaryLeadingSpace G) ≤
      Module.finrank 𝔽₂ (Fin (P.layout.layerSize 2) → 𝔽₂) at hdim
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hP.second] at hdim
    have hs' := S.isFlag.length_le_rank_add_one
    rw [← hcore] at hs'
    obtain ⟨a, ha, hW⟩ := W.exists_hasScalarJacobiRank hP.binaryFirst hP.binarySecond
      (SimsShallowJacobiShape.binary_of_height hP.three) (SimsShallowJacobiShape.size_one hP.three)
    have ha₁ := (Finset.mem_Icc.mp ha).1
    have ha₂ := ((Finset.mem_Icc.mp ha).2.trans (min_le_right _ _))
    rw [hP.second] at ha₂
    exact Or.inl ⟨P, W, a, hP, hW, ha₂, by omega⟩
  · have hspan : Submodule.span 𝔽₂ {w | ∃ x y, D.pairing x y = w} = ⊤ := by
      apply top_unique
      rw [← (Pi.basisFun 𝔽₂ (Fin (P.layout.layerSize 2))).span_eq]
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨_, _, D.pivot i⟩
    have hgap : P.layout.layerSize 2 + 6 ≤ 2 * (P.coreSize - 1) := by
      rw [hP.second]
      omega
    have hc := hasSimsDecomposableLeadingSpan_of_leastCore D.pairing
      (Pi.basisFun 𝔽₂ _) (Pi.basisFun 𝔽₂ _) D.alternating hspan
      (D.coreSize_le_finrank_of_spanning S hcore) hgap
    rw [← D.firstBinaryTable_eq] at hc
    exact Or.inr ⟨P, hP, W, hc.mono (by omega : k / 2 ≤ P.coreSize - 2)⟩

/-- Sum the two counts for the whole shallow family with an intrinsic least
core. Both families use the same adjacent-exponent Higman allowance. -/
theorem gWith_simsShallowLeastCoreProfile_le_higman {k : ℕ} (hk : 512 ≤ k) :
    (gWith (HasSimsShallowLeastCoreProfile k) (2 ^ (3 * k)) : ℝ) ≤
      2 * (2 : ℝ) ^ (higmanExponent (3 * k + 1) - 3 * k) := by
  let F : Fin 2 → FiniteGrp.{0} → Prop := ![HasSimsShallowJacobiProfile k, HasSimsShallowHalfDecomposable k]
  have hcover : gWith (HasSimsShallowLeastCoreProfile k) (2 ^ (3 * k)) ≤
      gWith (HasSimsShallowJacobiProfile k) (2 ^ (3 * k)) +
        gWith (HasSimsShallowHalfDecomposable k) (2 ^ (3 * k)) := by
    have hs := gWith_le_sum_of_order_cover F (P := HasSimsShallowLeastCoreProfile k) (n := 2 ^ (3 * k))
      (fun G hG hg =>
        (shallowJacobi_or_halfDecomposable_of_leastCore hk hG hg).elim (fun h => ⟨0, h⟩) (fun h => ⟨1, h⟩))
    simpa [F, Fin.sum_univ_two] using hs
  have hd := gWith_simsShallowHalfDecomposable_le_higman hk
  have hd' : (gWith (HasSimsShallowHalfDecomposable k) (2 ^ (3 * k)) : ℝ) ≤
      2 ^ (higmanExponent (3 * k + 1) - 3 * k) := hd.trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (sub_le_self _ (by positivity)))
  rw [two_mul]
  exact (by exact_mod_cast hcover : (_ : ℝ) ≤ _ + _).trans
    (add_le_add (gWith_simsShallowJacobiProfile_le_higman hk) hd')

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.gWith_simsShallowLeastCoreProfile_le_higman' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_simsShallowLeastCoreProfile_le_higman
