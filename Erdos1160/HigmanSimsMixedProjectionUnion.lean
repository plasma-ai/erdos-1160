module

public import Erdos1160.HigmanSimsProjectedJacobiProfile
public import Erdos1160.HigmanSimsRankOneMixedKeys
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Sum the single and pair projections in a binary Sims outer profile
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

local notation "𝔽₂" => ZMod 2

/-- A third-layer coordinate or an unordered pair of distinct coordinates. -/
abbrev SimsMixedProjectionCode (t : ℕ) := Fin t ⊕ SimsLeadingPair t

namespace SimsMixedProjectionCode

variable {t : ℕ}

/-- Decode the selected scalar functional on the third layer. -/
def functional : SimsMixedProjectionCode t → Module.Dual 𝔽₂ (Fin t → 𝔽₂)
  | .inl i => LinearMap.proj i
  | .inr p => (LinearMap.proj p.val.1 : Module.Dual 𝔽₂ (Fin t → 𝔽₂)) + LinearMap.proj p.val.2

/-- The first recorded coordinate has coefficient one in the selected functional. -/
def pivot : SimsMixedProjectionCode t → Fin t
  | .inl i => i
  | .inr p => p.val.1

theorem functional_pivot (k : SimsMixedProjectionCode t) : k.functional (Pi.basisFun 𝔽₂ _ k.pivot) = 1 := by
  cases k with
  | inl i => simp [functional, pivot, Pi.basisFun_apply]
  | inr p =>
    have hn : p.val.2 ≠ p.val.1 := p.property.ne'
    simp [functional, pivot, Pi.basisFun_apply, hn]

theorem card (t : ℕ) : Nat.card (SimsMixedProjectionCode t) = t + t.choose 2 := by
  rw [Nat.card_sum, Nat.card_fin]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]

end SimsMixedProjectionCode

variable {m d c : ℕ} {P : SimsOuterProfile m d c}

namespace SimsOuterProfile.Witness

variable {G : Type*} [Group G] [Finite G] {W : P.Witness G}

theorem IsSingleOrPairMixedProjection.exists_code {ℓ : Module.Dual 𝔽₂ (SimsBinaryLayer P 3)}
    (h : IsSingleOrPairMixedProjection P ℓ) : ∃ k : SimsMixedProjectionCode (P.layout.layerSize 3), k.functional = ℓ := by
  rcases h with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · exact ⟨Sum.inl i, rfl⟩
  · exact ⟨Sum.inr ⟨(i, j), hij⟩, rfl⟩

/-- The scalar action takes the full first layer to the dual of the second. -/
theorem HasProjectedJacobiRank.le_min {ℓ : Module.Dual 𝔽₂ (SimsBinaryLayer P 3)} {a : ℕ}
    (h : W.HasProjectedJacobiRank ℓ a) : a ≤ min d (P.layout.layerSize 2) := by
  obtain ⟨D, J, rfl⟩ := h
  let f := (mixedJacobiAction J).compr₂ ℓ
  refine _root_.le_min ?_ ?_
  · simpa only [f, SimsBinaryLayer, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, P.2.1.property]
      using f.finrank_range_le
  · simpa only [f, SimsBinaryLayer, Module.finrank_linearMap_self, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      using Submodule.finrank_le f.range

/-- A stored coordinate or pair supports a mixed scalar action of rank at least two. -/
def HasHighMixedProjection (W : P.Witness G) : Prop :=
  ∃ (ℓ : Module.Dual 𝔽₂ (SimsBinaryLayer P 3)) (a : ℕ), IsSingleOrPairMixedProjection P ℓ ∧
    2 ≤ a ∧ W.HasProjectedJacobiRank ℓ a

/-- The full profile at third height at least two is covered by the high and low
projection families on actual witnesses. -/
theorem high_or_low_mixedProjection [Group.IsNilpotent G] (W : P.Witness G)
    (h₁ : ∀ j, P.radixExponent 1 j = 1) (h₂ : ∀ j, P.radixExponent 2 j = 1) (ht : 2 ≤ P.height 3) :
    W.HasHighMixedProjection ∨ W.HasLowMixedProjections := by
  classical
  obtain ⟨D, J, _⟩ := W.exists_highProjection_or_rankOneMixedKey h₁ h₂ ht
  by_cases h : ∃ ℓ : Module.Dual 𝔽₂ (SimsBinaryLayer P 3), IsSingleOrPairMixedProjection P ℓ ∧
      2 ≤ Module.finrank 𝔽₂ ((mixedJacobiAction J).compr₂ ℓ).range
  · obtain ⟨ℓ, hℓ, hr⟩ := h
    exact Or.inl ⟨ℓ, _, hℓ, hr, D, J, rfl⟩
  · push Not at h
    exact Or.inr ⟨D, J, fun ℓ hℓ => by have := h ℓ hℓ; omega⟩

end SimsOuterProfile.Witness

/-- Count the high-projection family by exactly the coordinate and pair choices
and the possible full scalar ranks. The sum is empty if the rank cannot exceed one. -/
theorem gWith_simsHighMixedProjectionOuterProfile_le {R : Type*} [Group R] [Finite R]
    (V : P.Witness R) (h₂ : ∀ j, P.radixExponent 2 j = 1) :
    let r := P.layout.layerSize 2
    let t := P.layout.layerSize 3
    let power := simsPowerArrayExponent P.layout P.radixExponent c
    gWith (fun G => ∃ W : P.Witness G, W.HasHighMixedProjection) (2 ^ m) ≤
      (t + t.choose 2) * ∑ a ∈ Finset.Icc 2 (min d r),
        2 ^ (power + ((t - 1) * Nat.card P.sites.Mixed + V.jacobiBracketExponent a)) := by
  classical
  intro r t power
  let ranks := Finset.Icc 2 (min d r)
  let I := SimsMixedProjectionCode t × ↥ranks
  let F (i : I) (G : FiniteGrp.{0}) := ∃ W : P.Witness G, W.HasProjectedJacobiRank i.1.functional i.2.val
  let B (a : ℕ) := 2 ^ (power + ((t - 1) * Nat.card P.sites.Mixed + V.jacobiBracketExponent a))
  have hf (i : I) : gWith (F i) (2 ^ m) ≤ B i.2.val :=
    gWith_simsProjectedJacobiRankOuterProfile_le V i.2.val h₂ i.1.functional i.1.pivot i.1.functional_pivot
  calc
    _ ≤ ∑ i : I, gWith (F i) (2 ^ m) := by
      apply gWith_le_sum_of_order_cover
      rintro G _ ⟨W, ℓ, a, hℓ, ha, hW⟩
      obtain ⟨k, rfl⟩ := hℓ.exists_code
      exact ⟨(k, ⟨a, Finset.mem_Icc.mpr ⟨ha, hW.le_min⟩⟩), W, hW⟩
    _ ≤ ∑ i : I, B i.2.val := Finset.sum_le_sum fun i _ => hf i
    _ = _ := by
      change (∑ i : SimsMixedProjectionCode t × ↥ranks, B i.2.val) = (t + t.choose 2) * ∑ a ∈ ranks, B a
      rw [Fintype.sum_prod_type]
      change (∑ _ : SimsMixedProjectionCode t, ∑ a : ↥ranks, B a.val) = _
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
        SimsMixedProjectionCode.card]
      exact congrArg (fun z => (t + t.choose 2) * z) (ranks.sum_attach B)

/-- All groups with this outer profile are covered by the projected scalar and
rank-one key bounds. The common-second term occurs only at third height two. -/
theorem gWith_simsMixedProjectionOuterProfile_le {R : Type*} [Group R] [Finite R] (V : P.Witness R)
    (h₁ : ∀ j, P.radixExponent 1 j = 1) (h₂ : ∀ j, P.radixExponent 2 j = 1) (ht : 2 ≤ P.height 3) :
    let r := P.layout.layerSize 2
    let t := P.layout.layerSize 3
    let power := simsPowerArrayExponent P.layout P.radixExponent c
    gWith (fun G => Nonempty (P.Witness G)) (2 ^ m) ≤
      (t + t.choose 2) * (∑ a ∈ Finset.Icc 2 (min d r),
        2 ^ (power + ((t - 1) * Nat.card P.sites.Mixed + V.jacobiBracketExponent a))) +
      2 ^ (power + V.decomposableMixedBracketExponent t (P.coreSize + r * t)) +
      (if t = 2 then 2 ^ (power + V.decomposableMixedBracketExponent 1 (r + P.coreSize * t)) else 0) := by
  classical
  intro r t power
  let F : Fin 2 → FiniteGrp.{0} → Prop :=
    ![fun G => ∃ W : P.Witness G, W.HasHighMixedProjection, fun G => ∃ W : P.Witness G, W.HasLowMixedProjections]
  have cover := gWith_le_sum_of_order_cover F (P := fun G => Nonempty (P.Witness G)) (n := 2 ^ m) (by
    rintro G hG ⟨W⟩
    let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
    rcases W.high_or_low_mixedProjection h₁ h₂ ht with h | h
    · exact ⟨0, W, h⟩
    · exact ⟨1, W, h⟩)
  rw [Fin.sum_univ_two] at cover
  by_cases hnon : ∃ G : FiniteGrp.{0}, Nat.card G = 2 ^ m ∧ Nonempty (P.Witness G)
  · obtain ⟨G, hG, ⟨W⟩⟩ := hnon
    let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
    have h₃ := W.higher_radix_one_of_binaryFirst h₁ (u := 2) le_rfl
    have he : P.height 3 = t := by
      change (∑ i, P.radixExponent (2 + 1) i) = _
      simp [h₃, t]
    have hlo := gWith_simsLowMixedProjectionsOuterProfile_le V h₂ (by change 0 < t; omega)
    have hkey : (t ≤ 2) = (t = 2) := propext (by omega)
    change _ ≤ _ + (if t ≤ 2 then _ else _) at hlo
    simp only [hkey] at hlo
    exact (cover.trans (Nat.add_le_add (gWith_simsHighMixedProjectionOuterProfile_le V h₂) hlo)).trans_eq
      (Nat.add_assoc _ _ _).symm
  · let T := {G : FiniteGrp.{0} | Nat.card G = 2 ^ m ∧ Nonempty (P.Witness G)}
    have he : T = ∅ := Set.not_nonempty_iff_eq_empty.mp hnon
    unfold gWith
    change (Quotient.mk _ '' T).ncard ≤ _
    rw [he, Set.image_empty, Set.ncard_empty]
    exact Nat.zero_le _

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.gWith_simsMixedProjectionOuterProfile_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_simsMixedProjectionOuterProfile_le
