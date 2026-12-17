module

public import Erdos1160.HigmanSimsBinarySquareRelation
import all Erdos1160.HigmanSimsBinarySquareRelation
import all Erdos1160.HigmanSimsReferenceRowValue
import Erdos1160.HigmanSimsOrdinaryRowRead
import Erdos1160.HigmanSimsTransportedLeadingBrackets
import Mathlib.Tactic.Group

/-!
# Squares read from the first two stored power blocks
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup
open scoped commutatorElement BigOperators

attribute [local instance] simsReadLayerCommGroup

local notation "𝔽₂" => ZMod 2
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {G : Type*} [Group G]

private theorem squareLift_congr (h₁ : ∀ x : SimsReadAddLayer G 1, (2 : ℕ) • x = 0)
    (h₂ : ∀ x : SimsReadAddLayer G 2, (2 : ℕ) • x = 0)
    (u v : simsWeightSubgroup G 1) (h : readLayer u = readLayer v) :
    readLayer (squareNext h₁ u) = readLayer (squareNext h₁ v) := by
  let k := u / v
  have hk : (k : G) ∈ simsWeightSubgroup G 2 := by
    have hker : k ∈ (simsWeightStripMap G 1 2).ker := by
      change simsWeightStripMap G 1 2 (u / v) = 1
      rw [map_div, div_eq_one]
      exact congrArg Additive.toMul h
    rw [simsWeightStripMap_ker] at hker
    exact hker
  let k₂ : simsWeightSubgroup G 2 := ⟨k, hk⟩
  let Q := simsWeightProjection G 3
  have hcomm : Commute (Q (k : G)) (Q (v : G)) := by
    apply commutatorElement_eq_one_iff_commute.mp
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr
      (simsWeightCommutator_mem (i := 2) (j := 1) (by decide) (by decide) le_rfl hk v.property)
  have hsq : Q (k : G) ^ 2 = 1 :=
    congrArg (fun x : SimsReadAddLayer G 2 => x.toMul.val) (h₂ (readLayer k₂))
  have huv : (u : G) = (k : G) * v := (div_mul_cancel (u : G) (v : G)).symm
  apply Additive.toMul.injective
  apply Subtype.ext
  change Q ((u : G) ^ 2) = Q ((v : G) ^ 2)
  rw [huv, map_pow, map_mul, hcomm.mul_pow, hsq, one_mul, map_pow]

private theorem squareLift_relation
    (h₁ : ∀ x : SimsReadAddLayer G 1, (2 : ℕ) • x = 0)
    (h₂ : ∀ x : SimsReadAddLayer G 2, (2 : ℕ) • x = 0)
    (ρ : SimsReadAddLayer G 2 →+ SimsReadAddLayer G 3)
    (hρ : ∀ u : simsWeightSubgroup G 2, ρ (readLayer u) = readLayer (squareNext h₂ u))
    (u v : simsWeightSubgroup G 1) :
    ρ (simsRightHomogeneousBracket G 1 1 (readLayer u) (readLayer v)) =
      simsRightHomogeneousBracket G 2 1 (readLayer (squareNext h₁ u)) (readLayer v) +
      simsRightHomogeneousBracket G 2 1
        (simsRightHomogeneousBracket G 1 1 (readLayer u) (readLayer v)) (readLayer u) := by
  rw [simsRightHomogeneousBracket_actual (by decide : 0 < 1) (by decide : 0 < 1), hρ,
    simsRightHomogeneousBracket_actual (by decide : 0 < 2) (by decide : 0 < 1),
    simsRightHomogeneousBracket_actual (by decide : 0 < 2) (by decide : 0 < 1)]
  rw [add_comm (Additive.ofMul _) (Additive.ofMul _)]
  apply congrArg Additive.ofMul
  change simsWeightStripMap G 3 4 _ = simsWeightStripMap G 3 4 _ * simsWeightStripMap G 3 4 _
  rw [← map_mul]
  apply congrArg (simsWeightStripMap G 3 4)
  apply Subtype.ext
  change ⁅(u : G), (v : G)⁆ ^ 2 = ⁅⁅(u : G), (v : G)⁆, (u : G)⁆ * ⁅(u : G) ^ 2, (v : G)⁆
  simp only [commutatorElement_def, pow_two]
  group

variable {m d c : ℕ} {P : SimsOuterProfile m d c} [Finite G] [Group.IsNilpotent G]

namespace SimsOuterProfile.Witness

variable (W : P.Witness G)

/-- The digits of one power row at the next ordinary weight. -/
def binaryPowerBlock (i : ℕ) (p : Fin (P.layout.layerSize i)) : SimsBinaryLayer P (i + 1) :=
  fun q => (W.chart.power (P.layout.locate i p) (P.layout.locate (i + 1) q) : 𝔽₂)

private def actualMark (i : ℕ) (p : Fin (P.layout.layerSize i)) : simsWeightSubgroup G i :=
  ⟨W.chart.actual.mark (P.layout.locate i p),
    simsWeightSubgroup_antitone (P.layout.locate_weight i p).ge (W.chart.actual.mark_weight _)⟩

/-- The square of a mark reads the next weight of its stored power row. -/
private theorem actualMark_square {i : ℕ} (hi : 0 < i) (hb : ∀ j, P.radixExponent i j = 1)
    (htwo : ∀ x : SimsReadAddLayer G i, (2 : ℕ) • x = 0)
    (E : SimsReadAddLayer G (i + 1) ≃+ SimsBinaryLayer P (i + 1))
    (hE : ∀ j, E (W.layerMark (i + 1) j) = Pi.basisFun 𝔽₂ _ j) (p : Fin (P.layout.layerSize i)) :
    E (readLayer (squareNext htwo (W.actualMark i p))) = W.binaryPowerBlock i p := by
  let X := W.chart
  let L := P.layout
  let l := List.finRange P.size
  let r := X.power (L.locate i p)
  let Q := simsWeightProjection G (i + 2)
  let M := (simsWeightStrip G (i + 1) (i + 2)).subtype
  have hrad (q : Fin (L.layerSize i)) : X.actual.rawRadix (L.locate i q) = 2 := by
    rw [X.actual.rawRadix_locate i hi, W.radix, hb, pow_one]
  have hh : (X.actual.mark (L.locate i p) : G) ^ 2 =
      (l.map fun a => (X.actual.mark a : G) ^ r a).prod := by
    have h := (X.power_realized (L.locate i p)).trans (simsBracketStored_prod X.actual.mark l r)
    have he := congrArg (simsWeightSubgroup G 1).subtype h
    simpa only [hrad, map_pow, map_list_prod, List.map_map, Function.comp_def, Subgroup.subtype_apply] using he
  have same (q : Fin (L.layerSize i)) : r (L.locate i q) = 0 := by
    have he : Even (W.chart.power (L.locate i p) (L.locate i q)) := by
      cases i with
      | zero => omega
      | succ k => exact W.even k p q
    have hbound := W.boundedPower (L.locate i p) (L.locate i q)
    rw [hrad] at hbound
    obtain ⟨k, hk⟩ := he
    change W.chart.power (L.locate i p) (L.locate i q) = 0
    omega
  have below (a : Fin P.size) (ha : ¬ i + 1 ≤ L.weight a) : r a = 0 := by
    by_contra hn
    have hlow := L.antitone_weight (X.power_support _ a hn).le
    rw [L.locate_weight] at hlow
    have hw : L.weight a = i := by omega
    have hex : ∃ q : Fin (L.layerSize i), L.locate i q = a := by
      rw [← hw]
      exact L.locate_cover a
    obtain ⟨q, hq⟩ := hex
    exact hn (hq ▸ same q)
  have ht (a : Fin P.size) :
      M (r a • X.actual.sliceMark (i + 1) a).toMul = Q (X.actual.mark a : G) ^ r a := by
    rw [toMul_nsmul, map_pow M]
    by_cases ha : i + 1 ≤ L.weight a
    · have he : X.actual.sliceMark (i + 1) a = X.actual.homogeneousMark (i + 1) a ha :=
        dite_eq_left ha
      exact congrArg (fun t : SimsReadAddLayer G (i + 1) => M t.toMul ^ r a) he
    · simp only [below a ha, pow_zero]
  have hread : readLayer (squareNext htwo (W.actualMark i p)) = X.actual.sliceValue (i + 1) l r := by
    apply Additive.toMul.injective
    apply Subtype.ext
    change Q ((X.actual.mark (L.locate i p) : G) ^ 2) = M (X.actual.sliceValue (i+1) l r).toMul
    rw [hh, SimsActualWeightChart.sliceValue]
    simp only [map_list_prod, map_pow, toMul_list_sum, List.map_map, Function.comp_def]
    exact congrArg (fun f : Fin P.size → G ⧸ simsWeightSubgroup G (i+2) => (l.map f).prod)
      (funext fun a => (ht a).symm)
  rw [hread, X.actual.sliceValue_finRange, map_sum]
  change (∑ j, E (r (L.locate (i + 1) j) • W.layerMark (i + 1) j)) = W.binaryPowerBlock i p
  simp only [map_nsmul, hE]
  funext q
  simp [Finset.sum_apply, Pi.basisFun_apply, Pi.single_apply, binaryPowerBlock, r, X, L]

omit [Group.IsNilpotent G] in
private theorem scalar_action_actual (D : W.BinaryLeadingData)
    (J : ∀ t, W.BinaryScalarJacobiData D t)
    (E : SimsReadAddLayer G 3 ≃+ SimsBinaryLayer P 3)
    (hE : ∀ j, E (W.layerMark 3 j) = Pi.basisFun 𝔽₂ _ j) (t : Fin (P.layout.layerSize 3))
    (u : SimsReadAddLayer G 2) (v : SimsReadAddLayer G 1) :
    (J t).action (D.first v) (D.second u) = E (simsRightHomogeneousBracket G 2 1 u v) t := by
  let op := simsTransportBracket D.second D.first E (simsRightHomogeneousBracket G 2 1)
  let μ := (((AddMonoidHom.toZModLinearMapEquiv 2).toAddMonoidHom).comp op).toZModLinearMap 2
  let K := μ.flip.compr₂ (LinearMap.proj t)
  have hactual (x : SimsReadAddLayer G 2) (y : SimsReadAddLayer G 1) :
      K (D.first y) (D.second x) = E (simsRightHomogeneousBracket G 2 1 x y) t := by
    change E (simsRightHomogeneousBracket G 2 1 (D.second.symm (D.second x)) (D.first.symm (D.first y))) t = _
    rw [D.second.symm_apply_apply, D.first.symm_apply_apply]
  have he : (J t).action = K := by
    apply (Pi.basisFun 𝔽₂ _).ext
    intro q
    apply (Pi.basisFun 𝔽₂ _).ext
    intro p
    have hord : P.layout.locate 2 p < P.layout.locate 1 q := by
      apply lt_of_not_ge
      intro h
      have hw := P.layout.antitone_weight h
      rw [P.layout.locate_weight, P.layout.locate_weight] at hw
      omega
    have hrow := W.chart.homogeneousBracket_eq_sliceValue _ _ hord
      (P.layout.locate_weight 2 p) (P.layout.locate_weight 1 q)
    rw [W.chart.actual.sliceValue_finRange] at hrow
    have hrs : K (Pi.basisFun 𝔽₂ _ q) (Pi.basisFun 𝔽₂ _ p) =
        (W.chart.bracket (P.layout.locate 2 p) (P.layout.locate 1 q) (P.layout.locate 3 t) : 𝔽₂) := by
      rw [← D.first_mark q, ← D.second_mark p, hactual, hrow, map_sum]
      change (∑ j, E (W.chart.bracket _ _ (P.layout.locate 3 j) • W.layerMark 3 j)) t = _
      simp only [map_nsmul, hE]
      simp [Finset.sum_apply, Pi.basisFun_apply, Pi.single_apply]
    rw [hrs, ← (J t).entry p q]
    simp
  rw [he, hactual]

/-- The mixed square relation holds for square maps that also read the actual
successor power digits of every first- and second-layer mark. -/
theorem exists_storedBinarySquareRelation (D : W.BinaryLeadingData) (J : ∀ t, W.BinaryScalarJacobiData D t)
    (h₁ : ∀ j, P.radixExponent 1 j = 1) (h₂ : ∀ j, P.radixExponent 2 j = 1)
    (h₃ : ∀ j, P.radixExponent 3 j = 1) :
    ∃ (S : SimsBinaryLayer P 1 → SimsBinaryLayer P 2) (ρ : SimsBinaryLayer P 2 →ₗ[𝔽₂] SimsBinaryLayer P 3),
      (∀ x y t, ρ (D.pairing x y) t = (J t).action y (S x) + (J t).action x (D.pairing x y)) ∧
      (∀ p, S (Pi.basisFun 𝔽₂ _ p) = W.binaryPowerBlock 1 p) ∧
      ∀ q, ρ (Pi.basisFun 𝔽₂ _ q) = W.binaryPowerBlock 2 q := by
  classical
  obtain ⟨E, hE⟩ := W.exists_binaryLayerCoordinates 2 h₃
  let b₁ := layer_binary D.first
  let b₂ := layer_binary D.second
  obtain ⟨ρ, hρ⟩ := exists_second_square b₂ (layer_binary E)
  choose lift hlift using fun x : SimsReadAddLayer G 1 => simsWeightStripMap_surjective G 1 2 x.toMul
  have hr (x : SimsReadAddLayer G 1) : readLayer (lift x) = x := congrArg Additive.ofMul (hlift x)
  let S (x : SimsBinaryLayer P 1) := D.second (readLayer (squareNext b₁ (lift (D.first.symm x))))
  let sq := (E.toAddMonoidHom.comp (ρ.comp D.second.symm.toAddMonoidHom)).toZModLinearMap 2
  refine ⟨S, sq, ?_, ?_, ?_⟩
  · intro x y t
    obtain ⟨x, rfl⟩ := D.first.surjective x
    obtain ⟨y, rfl⟩ := D.first.surjective y
    have hs : S (D.first x) = D.second (readLayer (squareNext b₁ (lift x))) := by
      simp only [S, D.first.symm_apply_apply]
    rw [hs, D.actual, W.scalar_action_actual D J E hE, W.scalar_action_actual D J E hE]
    change E (ρ (D.second.symm (D.second (simsRightHomogeneousBracket G 1 1 x y)))) t = _
    rw [D.second.symm_apply_apply]
    have h := congrArg (fun z => E z t) (squareLift_relation b₁ b₂ ρ hρ (lift x) (lift y))
    simpa only [hr, map_add, Pi.add_apply] using h
  · intro p
    have hs : S (Pi.basisFun 𝔽₂ _ p) = D.second (readLayer (squareNext b₁ (W.actualMark 1 p))) := by
      change D.second (readLayer (squareNext b₁ (lift (D.first.symm (Pi.basisFun 𝔽₂ _ p))))) = _
      apply congrArg D.second
      apply squareLift_congr b₁ b₂
      rw [hr, ← D.first_mark, D.first.symm_apply_apply]
      rfl
    exact hs.trans (W.actualMark_square (by decide) h₁ b₁ D.second D.second_mark p)
  · intro q
    rw [← D.second_mark]
    change E (ρ (D.second.symm (D.second (W.layerMark 2 q)))) = _
    rw [D.second.symm_apply_apply]
    change E (ρ (readLayer (W.actualMark 2 q))) = _
    rw [hρ]
    exact W.actualMark_square (by decide) h₂ b₂ E hE q

end SimsOuterProfile.Witness
end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.SimsOuterProfile.Witness.exists_storedBinarySquareRelation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsOuterProfile.Witness.exists_storedBinarySquareRelation
