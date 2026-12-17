module

public import Erdos1160.HigmanSimsCommonFirstPowerArray
import all Erdos1160.HigmanSimsCommonFirstJointKey
import Erdos1160.HigmanSimsFixedMixedProfile
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# The common-first profile count with its stored power restrictions
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

local notation "𝔽₂" => ZMod 2
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance finite_square_linearMap {V Z : Type*}
    [AddCommGroup V] [Module 𝔽₂ V] [AddCommGroup Z] [Module 𝔽₂ Z] [Finite V] [Finite Z] :
    Finite (V →ₗ[𝔽₂] Z) :=
  Finite.of_injective (fun f : V →ₗ[𝔽₂] Z => (f : V → Z)) DFunLike.coe_injective

variable {m d c : ℕ} {P : SimsOuterProfile m d c}

/-- A common-first chart pays the tight joint first-table cost and the reduced
full power cost, with the usual higher-row continuation budget. -/
theorem gWith_simsCommonFirstStoredPowerOuterProfile_le {R : Type*} [Group R] [Finite R]
    (V : P.Witness R) (h₁ : ∀ j, P.radixExponent 1 j = 1)
    (h₂ : ∀ j, P.radixExponent 2 j = 1) (h₃ : ∀ j, P.radixExponent 3 j = 1) :
    gWith (fun G => ∃ W : P.Witness G, W.HasCommonFirstFactor) (2 ^ m) ≤
      2 ^ ((simsPowerArrayExponent P.layout P.radixExponent c - (d + P.layout.layerSize 2) * P.layout.layerSize 3) +
        (simsCommonFirstJointKeyExponent (P.layout.layerSize 1) (P.layout.layerSize 2) (P.layout.layerSize 3) +
          (P.sites.higherLeadingCost P.radixExponent +
            ∑ j ∈ Finset.range (c - 2), P.sites.positiveExcessCost V.chart.actual (j + 1)))) := by
  classical
  let powCost := simsPowerArrayExponent P.layout P.radixExponent c - (d + P.layout.layerSize 2) * P.layout.layerSize 3
  let jointCost := simsCommonFirstJointKeyExponent (P.layout.layerSize 1) (P.layout.layerSize 2) (P.layout.layerSize 3)
  let tailCost := P.sites.higherLeadingCost P.radixExponent +
    ∑ j ∈ Finset.range (c - 2), P.sites.positiveExcessCost V.chart.actual (j + 1)
  let first (k : CommonFirstJointKey P) : SimsFirstBinaryTable P.layout := fun t p => k.2.val p t
  let mixed (k : CommonFirstJointKey P) (i : P.sites.Mixed) (t : Fin (P.layout.layerSize 3)) :=
    (k.1.1 (Pi.basisFun 𝔽₂ _ (P.sites.core (P.sites.mixedSite i).2)) *
      k.1.2.1.val (Pi.basisFun 𝔽₂ _ (P.sites.mixedSite i).1) t).val
  let target (k : CommonFirstJointKey P) (p : Fin (P.layout.layerSize 1)) : SimsBinaryLayer P 3 :=
    if k.1.1 (Pi.basisFun 𝔽₂ _ p) = 0 then k.1.2.2 (Pi.basisFun 𝔽₂ _ p) else 0
  let Key := Σ k : CommonFirstJointKey P, SimsCommonFirstPowerArray P k.1.2.1.val (target k)
  let : Fintype (CommonFirstJointKey P) := Fintype.ofFinite _
  have hkeys : Nat.card Key ≤ 2^jointCost * 2^powCost := by
    change Nat.card (Σ k : CommonFirstJointKey P, SimsCommonFirstPowerArray P k.1.2.1.val (target k)) ≤ _
    rw [Nat.card_sigma]
    calc
      _ ≤ ∑ _k : CommonFirstJointKey P, 2^powCost := Finset.sum_le_sum fun k _ =>
        card_simsCommonFirstPowerArray_le P h₂ h₃ _ k.1.2.1.property _
      _ = Nat.card (CommonFirstJointKey P) * 2^powCost := by simp [Nat.card_eq_fintype_card]
      _ ≤ _ := Nat.mul_le_mul_right _ (card_commonFirstJointKey_le P)
  let family (k : Key) (G : FiniteGrp.{0}) :=
    ∃ W : P.Witness G, W.chart.power = k.2.val.val ∧ W.chart.firstBinaryTable = first k.1 ∧
      W.chart.selectedMixedTable P.sites = mixed k.1
  let I := {k : Key // ∃ G : FiniteGrp.{0}, Nat.card G = 2^m ∧ family k G}
  let : Fintype I := Fintype.ofFinite _
  have hcover (G : FiniteGrp.{0}) (hG : Nat.card G = 2^m)
      (h : ∃ W : P.Witness G, W.HasCommonFirstFactor) : ∃ k : I, family k.val G := by
    obtain ⟨W, D, J, α, B, hα, hB, hf⟩ := h
    let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
    obtain ⟨L, hL⟩ := SimsOuterProfile.Witness.commonFirst_projection_of_jacobi J α B hα hf
    obtain ⟨u, hu⟩ := exists_binary_evaluation_one α hα
    let k : CommonFirstProjectionData P := (α, ⟨B, hB⟩, L)
    let A (p : SimsLeadingPair (P.layout.layerSize 1)) :=
      D.pairing (Pi.basisFun 𝔽₂ _ p.val.1) (Pi.basisFun 𝔽₂ _ p.val.2)
    let key : CommonFirstJointKey P := ⟨k, A, (fun j => D.pivot j), (fun p => hL _ _)⟩
    obtain ⟨a, ha⟩ := W.exists_commonFirstPowerArray P D J α B hf u hu h₁ h₂ h₃
    have htarget (p : Fin (P.layout.layerSize 1)) :
        B (simsBinaryPowerArrayBlock P a.val 1 p) = target key p := by
      rw [a.property.1 p]
      change _ = if α (Pi.basisFun 𝔽₂ _ p) = 0 then L (Pi.basisFun 𝔽₂ _ p) else 0
      dsimp only
      split_ifs with hx
      · rw [hL, hu, hx, one_smul, zero_smul, add_zero]
      · rfl
    let full : Key := ⟨key, a.val, htarget, a.property.2⟩
    have hfull : family full G := by
      refine ⟨W, ha, ?_, ?_⟩
      · rw [D.firstBinaryTable_eq]
        funext t p
        change (Pi.basisFun 𝔽₂ _).coord t (A p) = A p t
        simp only [Module.Basis.coord_apply, Pi.basisFun_repr]
      · funext i t
        exact ((J t).entry (P.sites.mixedSite i).1 (P.sites.core (P.sites.mixedSite i).2)).symm.trans
          (congrArg ZMod.val (hf t _ _))
    exact ⟨⟨full, G, hG, hfull⟩, hfull⟩
  have hfixed (a : I) : gWith (family a.val) (2^m) ≤ 2^tailCost := by
    obtain ⟨G, hG, W, hp, _, _⟩ := a.property
    let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
    have he : (∑ j ∈ Finset.range (c - 2), P.sites.positiveExcessCost W.chart.actual (j + 1)) =
        ∑ j ∈ Finset.range (c - 2), P.sites.positiveExcessCost V.chart.actual (j + 1) := by
      apply Finset.sum_congr rfl
      intro j _
      have hj : 0 < 2 + (j + 1) := by omega
      simp only [SimsCurrentSites.positiveExcessCost, W.radix, V.radix, W.breadth _ hj, V.breadth _ hj]
    have h := gWith_simsLeadingKeyProfilePower_le W (fun _ : Unit => first a.val.1)
      (fun _ : Unit => mixed a.val.1) h₂
    apply (gWith_le_of_order_cover (Q := fun H => ∃ Y : P.Witness H, Y.chart.power = W.chart.power ∧
      ∃ _ : Unit, Y.chart.firstBinaryTable = first a.val.1 ∧ Y.chart.selectedMixedTable P.sites = mixed a.val.1) ?_).trans
    · simpa only [Nat.card_unique, one_mul, he, tailCost] using h
    · rintro H _ ⟨Y, hy, hf, hm⟩
      exact ⟨Y, hy.trans hp.symm, (), hf, hm⟩
  calc
    _ ≤ ∑ a : I, gWith (family a.val) (2^m) := gWith_le_sum_of_order_cover _ hcover
    _ ≤ ∑ _a : I, 2^tailCost := Finset.sum_le_sum fun a _ => hfixed a
    _ = Nat.card I * 2^tailCost := by simp [Nat.card_eq_fintype_card]
    _ ≤ (2^jointCost * 2^powCost) * 2^tailCost :=
      Nat.mul_le_mul_right _ ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans hkeys)
    _ = _ := by change _ = 2^(powCost + (jointCost + tailCost)); rw [pow_add 2 powCost, pow_add 2 jointCost tailCost]; ac_rfl

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.gWith_simsCommonFirstStoredPowerOuterProfile_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_simsCommonFirstStoredPowerOuterProfile_le
