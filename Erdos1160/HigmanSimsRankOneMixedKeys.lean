module

public import Erdos1160.HigmanSimsRankOneMixedSpace
public import Erdos1160.HigmanSimsFixedMixedProfile
public import Erdos1160.HigmanSimsProfileUnion
import all Erdos1160.HigmanSimsRankOneMixedSpace
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Joint first-table and mixed-digit keys for rank-one scalar actions
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

local notation "𝔽₂" => ZMod 2

variable {m d c : ℕ} {P : SimsOuterProfile m d c}

/-- The scalar factor is recorded on its marked inputs. The other factor has
one vector of output coordinates for each mark of the opposite input. -/
abbrev SimsMixedFactorKey (u v t : ℕ) := (Fin u → 𝔽₂) × (Fin v → Fin t → 𝔽₂)

theorem card_simsMixedFactorKey (u v t : ℕ) :
    Nat.card (SimsMixedFactorKey u v t) = 2 ^ (u + v * t) := by
  simp only [SimsMixedFactorKey, Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul, ← pow_add]
  rw [Nat.mul_comm]

namespace SimsOuterProfile

/-- Decode mixed digits from a scalar on the marked core and vectors on the second layer. -/
def commonFirstMixedDigits (P : SimsOuterProfile m d c)
    (k : SimsMixedFactorKey P.coreSize (P.layout.layerSize 2) (P.layout.layerSize 3))
    (i : P.sites.Mixed) (t : Fin (P.layout.layerSize 3)) : ℕ :=
  (k.1 (P.sites.mixedSite i).2 * k.2 (P.sites.mixedSite i).1 t).val

/-- Decode mixed digits from a scalar on the second layer and vectors on the marked core. -/
def commonSecondMixedDigits (P : SimsOuterProfile m d c)
    (k : SimsMixedFactorKey (P.layout.layerSize 2) P.coreSize (P.layout.layerSize 3))
    (i : P.sites.Mixed) (t : Fin (P.layout.layerSize 3)) : ℕ :=
  (k.2 (P.sites.mixedSite i).2 t * k.1 (P.sites.mixedSite i).1).val

namespace Witness

variable {G : Type*} [Group G] [Finite G] {W : P.Witness G} {D : W.BinaryLeadingData}
variable (J : ∀ t, W.BinaryScalarJacobiData D t)

/-- The first table contains the specified independent decomposable forms and the
mixed table decodes from a key of the given finite type. -/
def HasDecomposableMixedKey (W : P.Witness G) {K : Type*} (q : ℕ)
    (mixed : K → P.sites.Mixed → Fin (P.layout.layerSize 3) → ℕ) : Prop :=
  HasSimsDecomposableLeadingSpan W.chart.firstBinaryTable q ∧
    ∃ k, W.chart.selectedMixedTable P.sites = mixed k

abbrev HasCommonFirstMixedKey (W : P.Witness G) :=
  W.HasDecomposableMixedKey (P.layout.layerSize 3) P.commonFirstMixedDigits

abbrev HasCommonSecondMixedKey (W : P.Witness G) :=
  W.HasDecomposableMixedKey 1 P.commonSecondMixedDigits

/-- Read the common first functional on the selected core and the vector-valued
second map on the second-layer basis. -/
theorem hasCommonFirstMixedKey_of_factor
    (α : Module.Dual 𝔽₂ (SimsBinaryLayer P 1)) (B : SimsBinaryLayer P 2 →ₗ[𝔽₂] SimsBinaryLayer P 3)
    (hf : ∀ t x y, (J t).action x y = α x * B y t)
    (hA : HasSimsDecomposableLeadingSpan W.chart.firstBinaryTable (P.layout.layerSize 3)) :
    W.HasCommonFirstMixedKey := by
  let k := (fun i => α (Pi.basisFun 𝔽₂ _ (P.sites.core i)), fun j => B (Pi.basisFun 𝔽₂ _ j))
  refine ⟨hA, k, ?_⟩
  funext i t
  exact ((J t).entry (P.sites.mixedSite i).1 (P.sites.core (P.sites.mixedSite i).2)).symm.trans
    (congrArg ZMod.val (hf t _ _))

/-- Read the common second functional on its basis and the vector-valued first
map only on the selected core. -/
theorem hasCommonSecondMixedKey_of_factor
    (b : Module.Dual 𝔽₂ (SimsBinaryLayer P 2)) (A : SimsBinaryLayer P 1 →ₗ[𝔽₂] SimsBinaryLayer P 3)
    (hf : ∀ t x y, (J t).action x y = A x t * b y)
    (hA : HasSimsDecomposableLeadingSpan W.chart.firstBinaryTable 1) :
    W.HasCommonSecondMixedKey := by
  let k := (fun j => b (Pi.basisFun 𝔽₂ _ j), fun i => A (Pi.basisFun 𝔽₂ _ (P.sites.core i)))
  refine ⟨hA, k, ?_⟩
  funext i t
  exact ((J t).entry (P.sites.mixedSite i).1 (P.sites.core (P.sites.mixedSite i).2)).symm.trans
    (congrArg ZMod.val (hf t _ _))

/-- The one- and two-coordinate scalar tests give either a high-rank projection
or a joint key for the actual stored tables. -/
theorem highProjection_or_rankOneMixedKey (ht : 0 < P.layout.layerSize 3) :
    (∃ ℓ : Module.Dual 𝔽₂ (SimsBinaryLayer P 3), IsSingleOrPairMixedProjection P ℓ ∧
      2 ≤ Module.finrank 𝔽₂ ((mixedJacobiAction J).compr₂ ℓ).range) ∨
    W.HasCommonFirstMixedKey ∨ (P.layout.layerSize 3 ≤ 2 ∧ W.HasCommonSecondMixedKey) := by
  classical
  by_cases high : ∃ ℓ : Module.Dual 𝔽₂ (SimsBinaryLayer P 3), IsSingleOrPairMixedProjection P ℓ ∧
      2 ≤ Module.finrank 𝔽₂ ((mixedJacobiAction J).compr₂ ℓ).range
  · exact Or.inl high
  right
  push Not at high
  obtain ⟨hr, hp⟩ := mixed_scalar_le_one J fun ℓ hℓ => by have := high ℓ hℓ; omega
  rcases decomposable_or_two_of_rankOneMixed J ht hr hp with
    ⟨⟨α, B, _, _, hf⟩, hA⟩ | ⟨⟨b, A, _, _, hf⟩, hn, hA⟩
  · exact Or.inl (hasCommonFirstMixedKey_of_factor J α B hf hA)
  · exact Or.inr ⟨hn, hasCommonSecondMixedKey_of_factor J b A hf hA⟩

/-- No single coordinate or sum of two coordinates gives rank at least two
in this actual mixed action. -/
def HasLowMixedProjections (W : P.Witness G) : Prop :=
  ∃ (D : W.BinaryLeadingData) (J : ∀ i, W.BinaryScalarJacobiData D i),
    ∀ ℓ : Module.Dual 𝔽₂ (SimsBinaryLayer P 3), IsSingleOrPairMixedProjection P ℓ →
      Module.finrank 𝔽₂ ((mixedJacobiAction J).compr₂ ℓ).range ≤ 1

theorem HasLowMixedProjections.rankOneMixedKey (h : W.HasLowMixedProjections) (ht : 0 < P.layout.layerSize 3) :
    W.HasCommonFirstMixedKey ∨ (P.layout.layerSize 3 ≤ 2 ∧ W.HasCommonSecondMixedKey) := by
  obtain ⟨D, J, hlow⟩ := h
  rcases highProjection_or_rankOneMixedKey J ht with ⟨ℓ, hℓ, ha⟩ | hkeys
  · have := hlow ℓ hℓ
    omega
  · exact hkeys

/-- Binary first and second layers suffice to apply the joint-key cover to a
group witness with third height at least two. -/
theorem exists_highProjection_or_rankOneMixedKey [Group.IsNilpotent G] (W : P.Witness G)
    (h₁ : ∀ j, P.radixExponent 1 j = 1) (h₂ : ∀ j, P.radixExponent 2 j = 1) (ht : 2 ≤ P.height 3) :
    ∃ (D : W.BinaryLeadingData) (J : ∀ i, W.BinaryScalarJacobiData D i),
      (∃ ℓ : Module.Dual 𝔽₂ (SimsBinaryLayer P 3), IsSingleOrPairMixedProjection P ℓ ∧
        2 ≤ Module.finrank 𝔽₂ ((mixedJacobiAction J).compr₂ ℓ).range) ∨
      W.HasCommonFirstMixedKey ∨ (P.height 3 = 2 ∧ W.HasCommonSecondMixedKey) := by
  classical
  have h₃ := W.higher_radix_one_of_binaryFirst h₁ (u := 2) le_rfl
  have he : P.height 3 = P.layout.layerSize 3 := by
    change (∑ i, P.radixExponent (2 + 1) i) = _
    simp [h₃]
  obtain ⟨D⟩ := W.nonempty_binaryLeadingData h₁ h₂
  let J i := Classical.choice (W.nonempty_binaryScalarJacobiData D h₃ i)
  refine ⟨D, J, ?_⟩
  rcases highProjection_or_rankOneMixedKey J (by omega) with h | h | ⟨hn, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨by omega, h⟩)

end Witness

end SimsOuterProfile

/-- Cost of the first table and its mixed key, followed by the higher leading
and all positive-excess rows. -/
noncomputable def SimsOuterProfile.Witness.decomposableMixedBracketExponent {G : Type*} [Group G] [Finite G]
    (W : P.Witness G) (q bits : ℕ) : ℕ :=
  let r := P.layout.layerSize 2
  (r ^ 2 + 2 * P.layout.layerSize 1 * q + (r - q) * (P.layout.layerSize 1).choose 2 + bits) +
    (P.sites.higherLeadingCost P.radixExponent + ∑ j ∈ Finset.range (c - 2), P.sites.positiveExcessCost W.chart.actual (j + 1))

private theorem gWith_decomposableMixedKeyProfilePower_le {K : Type*} [Finite K] {R : Type} [Group R] [Finite R]
    [Group.IsNilpotent R] (V : P.Witness R) (q bits : ℕ)
    (mixed : K → P.sites.Mixed → Fin (P.layout.layerSize 3) → ℕ) (hcard : Nat.card K ≤ 2 ^ bits)
    (h₂ : ∀ j, P.radixExponent 2 j = 1) :
    gWith (fun G => ∃ W : P.Witness G, W.chart.power = V.chart.power ∧ W.HasDecomposableMixedKey q mixed)
      (2 ^ m) ≤ 2 ^ V.decomposableMixedBracketExponent q bits := by
  classical
  let tables := {A : SimsFirstBinaryTable P.layout // HasSimsDecomposableLeadingSpan A q}
  let first (k : tables × K) := k.1.val
  let digits (k : tables × K) := mixed k.2
  refine (gWith_le_of_order_cover ?_).trans ((gWith_simsLeadingKeyProfilePower_le V first digits h₂).trans ?_)
  · rintro G _ ⟨W, hp, hA, k, hm⟩
    exact ⟨W, hp, (⟨W.chart.firstBinaryTable, hA⟩, k), rfl, hm⟩
  · have hA := card_simsDecomposableLeadingMatrices_le (P.layout.layerSize 1) (P.layout.layerSize 2) q
    rw [Nat.card_prod]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul hA hcard)).trans_eq (by
      unfold SimsOuterProfile.Witness.decomposableMixedBracketExponent
      rw [← pow_add, ← pow_add])

/-- Sum the joint leading-key bound over the power arrays for this outer profile. -/
theorem gWith_simsDecomposableMixedKeyOuterProfile_le {K : Type*} [Finite K] {R : Type*} [Group R] [Finite R]
    (V : P.Witness R) (q bits : ℕ) (mixed : K → P.sites.Mixed → Fin (P.layout.layerSize 3) → ℕ)
    (hcard : Nat.card K ≤ 2 ^ bits) (h₂ : ∀ j, P.radixExponent 2 j = 1) :
    gWith (fun G => ∃ W : P.Witness G, W.HasDecomposableMixedKey q mixed) (2 ^ m) ≤
      2 ^ (simsPowerArrayExponent P.layout P.radixExponent c + V.decomposableMixedBracketExponent q bits) := by
  apply gWith_simsOuterProfilePowerUnion_le P
  intro G hG W _
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  have he : W.decomposableMixedBracketExponent q bits = V.decomposableMixedBracketExponent q bits := by
    unfold SimsOuterProfile.Witness.decomposableMixedBracketExponent
    dsimp only
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    have hj : 0 < 2 + (j + 1) := by omega
    simp only [SimsCurrentSites.positiveExcessCost, W.radix, V.radix, W.breadth _ hj, V.breadth _ hj]
  exact (gWith_decomposableMixedKeyProfilePower_le W q bits mixed hcard h₂).trans_eq (congrArg (fun e => 2 ^ e) he)

/-- A common first functional costs one scalar per core generator and one
third-layer vector per second generator, with one decomposable form per third mark. -/
theorem gWith_simsCommonFirstMixedKeyOuterProfile_le {R : Type*} [Group R] [Finite R] (V : P.Witness R)
    (h₂ : ∀ j, P.radixExponent 2 j = 1) :
    let r := P.layout.layerSize 2
    let t := P.layout.layerSize 3
    gWith (fun G => ∃ W : P.Witness G, W.HasCommonFirstMixedKey) (2 ^ m) ≤
      2 ^ (simsPowerArrayExponent P.layout P.radixExponent c + V.decomposableMixedBracketExponent t (P.coreSize + r * t)) := by
  intro r t
  exact gWith_simsDecomposableMixedKeyOuterProfile_le V t _ P.commonFirstMixedDigits
    (card_simsMixedFactorKey P.coreSize r t).le h₂

/-- A common second functional costs one scalar per second generator and one
third-layer vector per core generator. The first table has a decomposable form. -/
theorem gWith_simsCommonSecondMixedKeyOuterProfile_le {R : Type*} [Group R] [Finite R] (V : P.Witness R)
    (h₂ : ∀ j, P.radixExponent 2 j = 1) :
    let r := P.layout.layerSize 2
    let t := P.layout.layerSize 3
    gWith (fun G => ∃ W : P.Witness G, W.HasCommonSecondMixedKey) (2 ^ m) ≤
      2 ^ (simsPowerArrayExponent P.layout P.radixExponent c + V.decomposableMixedBracketExponent 1 (r + P.coreSize * t)) := by
  intro r t
  exact gWith_simsDecomposableMixedKeyOuterProfile_le V 1 _ P.commonSecondMixedDigits
    (card_simsMixedFactorKey r P.coreSize t).le h₂

/-- Sum both low-rank branches at this outer profile. At third rank greater
than two, only the common-first key contributes. -/
theorem gWith_simsLowMixedProjectionsOuterProfile_le {R : Type*} [Group R] [Finite R] (V : P.Witness R)
    (h₂ : ∀ j, P.radixExponent 2 j = 1) (ht : 0 < P.layout.layerSize 3) :
    let r := P.layout.layerSize 2
    let t := P.layout.layerSize 3
    let power := simsPowerArrayExponent P.layout P.radixExponent c
    gWith (fun G => ∃ W : P.Witness G, W.HasLowMixedProjections) (2 ^ m) ≤
      2 ^ (power + V.decomposableMixedBracketExponent t (P.coreSize + r * t)) +
        if t ≤ 2 then 2 ^ (power + V.decomposableMixedBracketExponent 1 (r + P.coreSize * t)) else 0 := by
  intro r t power
  by_cases htwo : t ≤ 2
  · rw [ite_eq_left htwo]
    let F : Fin 2 → FiniteGrp.{0} → Prop :=
      ![fun G => ∃ W : P.Witness G, W.HasCommonFirstMixedKey, fun G => ∃ W : P.Witness G, W.HasCommonSecondMixedKey]
    have hcover := gWith_le_sum_of_order_cover F (P := fun G => ∃ W : P.Witness G, W.HasLowMixedProjections)
      (n := 2 ^ m) (by
        rintro G _ ⟨W, h⟩
        rcases h.rankOneMixedKey ht with h₁ | ⟨_, h₂'⟩
        · exact ⟨0, W, h₁⟩
        · exact ⟨1, W, h₂'⟩)
    rw [Fin.sum_univ_two] at hcover
    exact hcover.trans (Nat.add_le_add (gWith_simsCommonFirstMixedKeyOuterProfile_le V h₂)
      (gWith_simsCommonSecondMixedKeyOuterProfile_le V h₂))
  · rw [ite_eq_right htwo, Nat.add_zero]
    refine (gWith_le_of_order_cover ?_).trans (gWith_simsCommonFirstMixedKeyOuterProfile_le V h₂)
    rintro G _ ⟨W, h⟩
    exact ⟨W, (h.rankOneMixedKey ht).resolve_right (fun hh => htwo hh.1)⟩

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.SimsOuterProfile.Witness.exists_highProjection_or_rankOneMixedKey' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsOuterProfile.Witness.exists_highProjection_or_rankOneMixedKey

/--
info: 'Erdos1160.Higman.gWith_simsCommonFirstMixedKeyOuterProfile_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_simsCommonFirstMixedKeyOuterProfile_le

/--
info: 'Erdos1160.Higman.gWith_simsCommonSecondMixedKeyOuterProfile_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_simsCommonSecondMixedKeyOuterProfile_le

/--
info: 'Erdos1160.Higman.gWith_simsLowMixedProjectionsOuterProfile_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_simsLowMixedProjectionsOuterProfile_le
