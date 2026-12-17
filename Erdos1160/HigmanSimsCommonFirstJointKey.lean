module

public import Erdos1160.HigmanSimsRankOneMixedKeys

import Erdos1160.HigmanBinaryRankOnePencil
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.LinearCombination

/-!
# Count common-first mixed actions with the prescribed first-table pivots
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

local notation "𝔽₂" => ZMod 2
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance finite_binary_linearMap {V Z : Type*}
    [AddCommGroup V] [Module 𝔽₂ V] [AddCommGroup Z] [Module 𝔽₂ Z] [Finite V] [Finite Z] :
    Finite (V →ₗ[𝔽₂] Z) :=
  Finite.of_injective (fun f : V →ₗ[𝔽₂] Z => (f : V → Z)) DFunLike.coe_injective

variable {m d c : ℕ} {P : SimsOuterProfile m d c}

namespace SimsOuterProfile.Witness

variable {G : Type*} [Group G] [Finite G] {W : P.Witness G}
variable {D : W.BinaryLeadingData}

/-- Commutator pairings are symmetric in the binary coordinates. -/
theorem BinaryLeadingData.pairing_swap (D : W.BinaryLeadingData) (x y : SimsBinaryLayer P 1) :
    D.pairing y x = D.pairing x y := by
  have h := D.alternating (x + y)
  rw [(D.pairing (x + y)).map_add, D.pairing.map_add, LinearMap.add_apply, LinearMap.add_apply,
    D.alternating x, D.alternating y, zero_add, add_zero] at h
  funext i
  have hi := congrFun h i
  change D.pairing y x i + D.pairing x y i = 0 at hi
  have htwo : (2 : 𝔽₂) = 0 := by decide
  linear_combination hi - D.pairing x y i * htwo

/-- The common first functional and one vector-valued first-layer map
determine the entire projection of the leading pairing by the second map. -/
theorem commonFirst_projection_of_jacobi (J : ∀ t, W.BinaryScalarJacobiData D t)
    (α : Module.Dual 𝔽₂ (SimsBinaryLayer P 1))
    (B : SimsBinaryLayer P 2 →ₗ[𝔽₂] SimsBinaryLayer P 3) (hα : α ≠ 0)
    (hf : ∀ t x y, (J t).action x y = α x * B y t) :
    ∃ L : SimsBinaryLayer P 1 →ₗ[𝔽₂] SimsBinaryLayer P 3,
      ∀ x y, B (D.pairing x y) = α x • L y + α y • L x := by
  obtain ⟨u, hu⟩ := exists_binary_evaluation_one α hα
  refine ⟨B.comp (D.pairing u), fun x y => ?_⟩
  funext i
  have hj := (J i).jacobi x y u
  rw [hf, hf, hf, hu, one_mul, D.pairing_swap u y] at hj
  change B (D.pairing x y) i = α x * B (D.pairing u y) i + α y * B (D.pairing u x) i
  have htwo : (2 : 𝔽₂) = 0 := by decide
  linear_combination hj - (α x * B (D.pairing u y) i + α y * B (D.pairing u x) i) * htwo

/-- The actual mixed action has one common first-layer factor and a
surjective second-layer factor. -/
def HasCommonFirstFactor (W : P.Witness G) : Prop :=
  ∃ (D : W.BinaryLeadingData) (J : ∀ t, W.BinaryScalarJacobiData D t)
    (α : Module.Dual 𝔽₂ (SimsBinaryLayer P 1)) (B : SimsBinaryLayer P 2 →ₗ[𝔽₂] SimsBinaryLayer P 3),
      α ≠ 0 ∧ Function.Surjective B ∧ ∀ t x y, (J t).action x y = α x * B y t

end SimsOuterProfile.Witness

private def commonFirstPivot (P : SimsOuterProfile m d c) :
    Fin (P.layout.layerSize 2) ↪ SimsLeadingPair (P.layout.layerSize 1) where
  toFun j := ⟨(P.sites.core (P.sites.a j), P.sites.core (P.sites.b j)), P.sites.core.strictMono (P.sites.lt j)⟩
  inj' _ _ h := P.sites.distinct (congrArg Subtype.val h)

private theorem card_commonFirst_freePairs (P : SimsOuterProfile m d c) :
    Nat.card ((Set.range (commonFirstPivot P))ᶜ : Set (SimsLeadingPair (P.layout.layerSize 1))) =
      (P.layout.layerSize 1).choose 2 - P.layout.layerSize 2 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_compl_set, Fintype.card_range, Fintype.card_fin]
  rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]

private abbrev CommonFirstColumnFibre (P : SimsOuterProfile m d c)
    (B : SimsBinaryLayer P 2 →ₗ[𝔽₂] SimsBinaryLayer P 3)
    (p : SimsLeadingPair (P.layout.layerSize 1) → SimsBinaryLayer P 3) :=
  {A : SimsLeadingPair (P.layout.layerSize 1) → SimsBinaryLayer P 2 //
    (∀ j, A (commonFirstPivot P j) = Pi.basisFun 𝔽₂ _ j) ∧ ∀ i, B (A i) = p i}

private theorem card_commonFirstColumnFibre_le (P : SimsOuterProfile m d c)
    (B : SimsBinaryLayer P 2 →ₗ[𝔽₂] SimsBinaryLayer P 3) (hB : Function.Surjective B)
    (p : SimsLeadingPair (P.layout.layerSize 1) → SimsBinaryLayer P 3) :
    Nat.card (CommonFirstColumnFibre P B p) ≤
      2 ^ ((P.layout.layerSize 2 - P.layout.layerSize 3) *
        ((P.layout.layerSize 1).choose 2 - P.layout.layerSize 2)) := by
  classical
  let F := CommonFirstColumnFibre P B p
  by_cases hF : Nonempty F
  · obtain ⟨A₀⟩ := hF
    let I : Set (SimsLeadingPair (P.layout.layerSize 1)) := (Set.range (commonFirstPivot P))ᶜ
    let encode (A : F) (i : I) : B.ker :=
      ⟨A.val i.val - A₀.val i.val, LinearMap.mem_ker.mpr (by
        rw [map_sub, A.property.2, A₀.property.2, sub_self])⟩
    have hinj : Function.Injective encode := by
      intro A A' he
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ Set.range (commonFirstPivot P)
      · obtain ⟨j, rfl⟩ := hi
        exact (A.property.1 j).trans (A'.property.1 j).symm
      · have h := congrArg (fun f : I → B.ker => (f ⟨i, hi⟩).val) he
        change A.val i - A₀.val i = A'.val i - A₀.val i at h
        exact sub_left_inj.mp h
    have hd := B.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hB, finrank_top] at hd
    simp only [SimsBinaryLayer, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
    change P.layout.layerSize 3 + Module.finrank 𝔽₂ B.ker = P.layout.layerSize 2 at hd
    have hker : Nat.card B.ker = 2 ^ (P.layout.layerSize 2 - P.layout.layerSize 3) := by
      rw [Module.natCard_eq_pow_finrank (K := 𝔽₂), Nat.card_zmod]
      congr 1
      omega
    exact (Nat.card_le_card_of_injective encode hinj).trans_eq (by
      rw [Nat.card_fun, show Nat.card I = _ from card_commonFirst_freePairs P, hker, ← pow_mul])
  · let : IsEmpty F := not_nonempty_iff.mp hF
    exact (Nat.card_of_isEmpty (α := F)).trans_le (Nat.zero_le _)

private abbrev CommonFirstProjectionData (P : SimsOuterProfile m d c) :=
  Module.Dual 𝔽₂ (SimsBinaryLayer P 1) ×
    ({B : SimsBinaryLayer P 2 →ₗ[𝔽₂] SimsBinaryLayer P 3 // Function.Surjective B} ×
      (SimsBinaryLayer P 1 →ₗ[𝔽₂] SimsBinaryLayer P 3))

private noncomputable def commonFirstProjection (P : SimsOuterProfile m d c) (k : CommonFirstProjectionData P)
    (p : SimsLeadingPair (P.layout.layerSize 1)) : SimsBinaryLayer P 3 :=
  let a := Pi.basisFun 𝔽₂ (Fin (P.layout.layerSize 1)) p.val.1
  let b := Pi.basisFun 𝔽₂ (Fin (P.layout.layerSize 1)) p.val.2
  k.1 a • k.2.2 b + k.1 b • k.2.2 a

private abbrev CommonFirstJointKey (P : SimsOuterProfile m d c) :=
  Σ k : CommonFirstProjectionData P, CommonFirstColumnFibre P k.2.1.val (commonFirstProjection P k)

/-- The key records the factors and the projected pairing, then pays only
for kernel values at the nonpivot columns. -/
def simsCommonFirstJointKeyExponent (d r t : ℕ) : ℕ :=
  d + (r + d) * t + (r - t) * (d.choose 2 - r)

private theorem card_commonFirstJointKey_le (P : SimsOuterProfile m d c) :
    Nat.card (CommonFirstJointKey P) ≤
      2 ^ simsCommonFirstJointKeyExponent (P.layout.layerSize 1) (P.layout.layerSize 2) (P.layout.layerSize 3) := by
  classical
  let d' := P.layout.layerSize 1
  let r := P.layout.layerSize 2
  let t := P.layout.layerSize 3
  let V := SimsBinaryLayer P 1
  let W := SimsBinaryLayer P 2
  let Z := SimsBinaryLayer P 3
  let B := {B : W →ₗ[𝔽₂] Z // Function.Surjective B}
  let E := CommonFirstProjectionData P
  let : Fintype E := Fintype.ofFinite _
  have hα : Nat.card (Module.Dual 𝔽₂ V) = 2 ^ d' := by
    rw [Module.natCard_eq_pow_finrank (K := 𝔽₂), Nat.card_zmod, Module.finrank_linearMap_self]
    simp [V, SimsBinaryLayer, d']
  have hB : Nat.card B ≤ 2 ^ (r * t) := by
    refine (Nat.card_le_card_of_injective (Subtype.val : B → W →ₗ[𝔽₂] Z) Subtype.val_injective).trans_eq ?_
    rw [Module.natCard_eq_pow_finrank (K := 𝔽₂), Nat.card_zmod, Module.finrank_linearMap]
    simp [W, Z, SimsBinaryLayer, r, t]
  have hL : Nat.card (V →ₗ[𝔽₂] Z) = 2 ^ (d' * t) := by
    rw [Module.natCard_eq_pow_finrank (K := 𝔽₂), Nat.card_zmod, Module.finrank_linearMap]
    simp [V, Z, SimsBinaryLayer, d', t]
  have hE : Nat.card E ≤ 2 ^ (d' + (r + d') * t) := by
    change Nat.card ((Module.Dual 𝔽₂ V) × (B × (V →ₗ[𝔽₂] Z))) ≤ _
    rw [Nat.card_prod, Nat.card_prod, hα, hL, Nat.add_mul, pow_add, pow_add]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hB)
  let C := 2 ^ ((r - t) * (d'.choose 2 - r))
  have hK : Nat.card (CommonFirstJointKey P) ≤ Nat.card E * C := by
    unfold CommonFirstJointKey
    rw [Nat.card_sigma, Nat.card_eq_fintype_card (α := E)]
    exact (Finset.sum_le_sum fun k _ => card_commonFirstColumnFibre_le P _ k.2.1.property _).trans_eq
      (by simp [C, E, r, t, d'])
  exact hK.trans ((Nat.mul_le_mul_right C hE).trans_eq (pow_add _ _ _).symm)

/-- Count the common-first rank-one actions for fixed power words. -/
theorem gWith_simsCommonFirstJointProfilePower_le {R : Type} [Group R] [Finite R] [Group.IsNilpotent R]
    (V : P.Witness R) (h₂ : ∀ j, P.radixExponent 2 j = 1) :
    gWith (fun G => ∃ W : P.Witness G, W.chart.power = V.chart.power ∧ W.HasCommonFirstFactor) (2 ^ m) ≤
      2 ^ (simsCommonFirstJointKeyExponent (P.layout.layerSize 1) (P.layout.layerSize 2) (P.layout.layerSize 3) +
        (P.sites.higherLeadingCost P.radixExponent +
          ∑ j ∈ Finset.range (c - 2), P.sites.positiveExcessCost V.chart.actual (j + 1))) := by
  classical
  let first (k : CommonFirstJointKey P) : SimsFirstBinaryTable P.layout := fun t p => k.2.val p t
  let mixed (k : CommonFirstJointKey P) (i : P.sites.Mixed) (t : Fin (P.layout.layerSize 3)) :=
    (k.1.1 (Pi.basisFun 𝔽₂ _ (P.sites.core (P.sites.mixedSite i).2)) *
      k.1.2.1.val (Pi.basisFun 𝔽₂ _ (P.sites.mixedSite i).1) t).val
  refine (gWith_le_of_order_cover ?_).trans ((gWith_simsLeadingKeyProfilePower_le V first mixed h₂).trans ?_)
  · rintro G _ ⟨W, hp, D, J, α, B, hα, hB, hf⟩
    obtain ⟨L, hL⟩ := SimsOuterProfile.Witness.commonFirst_projection_of_jacobi J α B hα hf
    let k : CommonFirstProjectionData P := (α, ⟨B, hB⟩, L)
    let A (p : SimsLeadingPair (P.layout.layerSize 1)) :=
      D.pairing (Pi.basisFun 𝔽₂ _ p.val.1) (Pi.basisFun 𝔽₂ _ p.val.2)
    let key : CommonFirstJointKey P :=
      ⟨k, A, (fun j => D.pivot j), (fun p => hL _ _)⟩
    refine ⟨W, hp, key, ?_, ?_⟩
    · rw [D.firstBinaryTable_eq]
      funext t p
      change (Pi.basisFun 𝔽₂ _).coord t (A p) = A p t
      simp only [Module.Basis.coord_apply, Pi.basisFun_repr]
    · funext i t
      exact ((J t).entry (P.sites.mixedSite i).1 (P.sites.core (P.sites.mixedSite i).2)).symm.trans
        (congrArg ZMod.val (hf t _ _))
  · exact (Nat.mul_le_mul_right _ (card_commonFirstJointKey_le P)).trans_eq (pow_add _ _ _).symm

/-- Count the common-first rank-one actions over every power array of the profile. -/
theorem gWith_simsCommonFirstJointOuterProfile_le {R : Type*} [Group R] [Finite R]
    (V : P.Witness R) (h₂ : ∀ j, P.radixExponent 2 j = 1) :
    gWith (fun G => ∃ W : P.Witness G, W.HasCommonFirstFactor) (2 ^ m) ≤
      2 ^ (simsPowerArrayExponent P.layout P.radixExponent c +
        (simsCommonFirstJointKeyExponent (P.layout.layerSize 1) (P.layout.layerSize 2) (P.layout.layerSize 3) +
          (P.sites.higherLeadingCost P.radixExponent +
            ∑ j ∈ Finset.range (c - 2), P.sites.positiveExcessCost V.chart.actual (j + 1)))) := by
  apply gWith_simsOuterProfilePowerUnion_le P
  intro G hG W _
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  have he : (∑ j ∈ Finset.range (c - 2), P.sites.positiveExcessCost W.chart.actual (j + 1)) =
      ∑ j ∈ Finset.range (c - 2), P.sites.positiveExcessCost V.chart.actual (j + 1) := by
    apply Finset.sum_congr rfl
    intro j _
    have hj : 0 < 2 + (j + 1) := by omega
    simp only [SimsCurrentSites.positiveExcessCost, W.radix, V.radix, W.breadth _ hj, V.breadth _ hj]
  simpa only [he] using gWith_simsCommonFirstJointProfilePower_le W h₂

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.gWith_simsCommonFirstJointOuterProfile_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_simsCommonFirstJointOuterProfile_le
