module

public import Erdos1160.HigmanSimsOuterProfileWitness
public import Erdos1160.HigmanSimsOrdinaryJacobi
import Erdos1160.HigmanSimsOrdinaryRowRead
import Erdos1160.HigmanSimsTransportedLeadingBrackets
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

meta import Lean.Elab.Tactic.Omega

/-!
# Binary coordinates of the actual leading commutator table
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Module
open scoped BigOperators
attribute [local instance] simsReadLayerCommGroup

variable {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]
variable {m d c : ℕ} {P : SimsOuterProfile m d c}

abbrev SimsBinaryLayer (P : SimsOuterProfile m d c) (i : ℕ) := Fin (P.layout.layerSize i) → ZMod 2

namespace SimsOuterProfile.Witness

variable (W : P.Witness G)

abbrev layerMark (i : ℕ) (j : Fin (P.layout.layerSize i)) : SimsReadAddLayer G i :=
  W.chart.actual.homogeneousMark i (P.layout.locate i j) (P.layout.locate_weight i j).ge

/-- Unit exponents give a binary layer because the bounded even digits in its
power rows all vanish. The original ordered marks give its coordinate basis. -/
theorem exists_binaryLayerCoordinates (i : ℕ) (hr : ∀ j, P.radixExponent (i + 1) j = 1) :
    ∃ e : SimsReadAddLayer G (i + 1) ≃+ SimsBinaryLayer P (i + 1),
      ∀ j, e (W.layerMark (i + 1) j) = Pi.basisFun (ZMod 2) _ j := by
  classical
  let A := SimsReadAddLayer G (i + 1)
  let u := W.layerMark (i + 1)
  have hx (p : Fin (P.layout.layerSize (i + 1))) : W.chart.actual.rawRadix (P.layout.locate (i + 1) p) = 2 := by
    rw [W.chart.actual.rawRadix_locate _ (Nat.succ_pos i), W.radix, hr, pow_one]
  have hzero (p q : Fin (P.layout.layerSize (i + 1))) :
      W.chart.power (P.layout.locate (i + 1) p) (P.layout.locate (i + 1) q) = 0 := by
    have h := W.boundedPower (P.layout.locate (i + 1) p) (P.layout.locate (i + 1) q)
    rw [hx] at h
    obtain ⟨k, hk⟩ := W.even i p q
    omega
  have hu (p : Fin (P.layout.layerSize (i + 1))) : (2 : ℕ) • u p = 0 := by
    have h := W.chart.power_eq_sliceValue _ (P.layout.locate_weight (i + 1) p)
    rw [hx, W.chart.actual.sliceValue_finRange] at h
    simpa only [hzero, zero_nsmul, Finset.sum_const_zero] using h
  have hgen := W.chart.actual.homogeneousMarks_generate (i + 1) (Nat.succ_pos i)
  have htwo : (2 : ℕ) • AddMonoidHom.id A = 0 := by
    apply AddMonoidHom.eq_of_eqOn_dense hgen
    rintro _ ⟨p, rfl⟩
    exact hu p
  let : Module (ZMod 2) A := AddCommGroup.zmodModule fun x => DFunLike.congr_fun htwo x
  have hs : ⊤ ≤ Submodule.span (ZMod 2) (Set.range u) := by
    let T := Submodule.span (ZMod 2) (Set.range u)
    have h : AddSubgroup.closure (Set.range u) ≤ T.toAddSubgroup :=
      (AddSubgroup.closure_le _).mpr fun x hx => Submodule.subset_span hx
    rw [show AddSubgroup.closure (Set.range u) = ⊤ from hgen] at h
    exact fun x _ => h (AddSubgroup.mem_top x)
  have ha := W.chart.actual.card_homogeneousLayer_eq_two_pow (j := i + 1) (Nat.succ_pos i)
  change Nat.card A = _ at ha
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, W.radix] at ha
  simp only [hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at ha
  have hd : Fintype.card (Fin (P.layout.layerSize (i + 1))) = finrank (ZMod 2) A := by
    rw [Fintype.card_fin]
    exact (Nat.pow_right_injective Nat.prime_two.one_lt ha).symm
  let B := basisOfTopLeSpanOfCardEqFinrank u hs hd
  have hB (j) : B j = u j := congrFun (coe_basisOfTopLeSpanOfCardEqFinrank u hs hd) j
  refine ⟨B.equivFun.toAddEquiv, fun j => ?_⟩
  change B.equivFun (u j) = _
  rw [← hB]
  funext k
  simp [Basis.equivFun_self, Pi.basisFun_apply, Pi.single_apply, eq_comm]

/-- The ordinary bracket in ordered binary coordinates, with its stored
strict-pair digits and the span of its values. -/
structure BinaryLeadingData (W : P.Witness G) where
  first : SimsReadAddLayer G 1 ≃+ SimsBinaryLayer P 1
  second : SimsReadAddLayer G 2 ≃+ SimsBinaryLayer P 2
  first_mark : ∀ j, first (W.layerMark 1 j) = Pi.basisFun (ZMod 2) _ j
  second_mark : ∀ j, second (W.layerMark 2 j) = Pi.basisFun (ZMod 2) _ j
  pairing : SimsBinaryLayer P 1 →ₗ[ZMod 2] SimsBinaryLayer P 1 →ₗ[ZMod 2] SimsBinaryLayer P 2
  actual : ∀ x y, pairing (first x) (first y) = second (simsRightHomogeneousBracket G 1 1 x y)
  alternating : ∀ x, pairing x x = 0
  entry : ∀ p q, p < q → ∀ t, (pairing (Pi.basisFun (ZMod 2) _ p) (Pi.basisFun (ZMod 2) _ q) t).val =
    W.chart.bracket (P.layout.locate 1 p) (P.layout.locate 1 q) (P.layout.locate 2 t)
  row_sum : ∀ p q, p < q → pairing (Pi.basisFun (ZMod 2) _ p) (Pi.basisFun (ZMod 2) _ q) =
    ∑ t, W.chart.bracket (P.layout.locate 1 p) (P.layout.locate 1 q) (P.layout.locate 2 t) •
      Pi.basisFun (ZMod 2) _ t
  pivot : ∀ j, pairing (Pi.basisFun (ZMod 2) _ (P.sites.core (P.sites.a j)))
    (Pi.basisFun (ZMod 2) _ (P.sites.core (P.sites.b j))) = Pi.basisFun (ZMod 2) _ j
  spans : Submodule.map₂ pairing ⊤ ⊤ = ⊤

/-- When the first two layers have binary radices, the actual leading bracket is
a spanning alternating bilinear map whose coordinates are the stored bits. -/
theorem nonempty_binaryLeadingData (h₁ : ∀ j, P.radixExponent 1 j = 1) (h₂ : ∀ j, P.radixExponent 2 j = 1) :
    Nonempty (BinaryLeadingData W) := by
  classical
  obtain ⟨E, hE⟩ := W.exists_binaryLayerCoordinates 0 h₁
  obtain ⟨F, hF⟩ := W.exists_binaryLayerCoordinates 1 h₂
  let b₁ := Pi.basisFun (ZMod 2) (Fin (P.layout.layerSize 1))
  let b₂ := Pi.basisFun (ZMod 2) (Fin (P.layout.layerSize 2))
  let op := simsTransportBracket E E F (simsRightHomogeneousBracket G 1 1)
  let β := (((AddMonoidHom.toZModLinearMapEquiv 2).toAddMonoidHom).comp op).toZModLinearMap 2
  have hβ (x y : SimsReadAddLayer G 1) : β (E x) (E y) = F (simsRightHomogeneousBracket G 1 1 x y) := by
    change F (simsRightHomogeneousBracket G 1 1 (E.symm (E x)) (E.symm (E y))) = _
    rw [E.symm_apply_apply, E.symm_apply_apply]
  have hsum (p q : Fin (P.layout.layerSize 1)) (hpq : p < q) :
      β (b₁ p) (b₁ q) = ∑ t, W.chart.bracket (P.layout.locate 1 p) (P.layout.locate 1 q)
        (P.layout.locate 2 t) • b₂ t := by
    change β (Pi.basisFun (ZMod 2) _ p) (Pi.basisFun (ZMod 2) _ q) = _
    rw [← hE p, ← hE q, hβ]
    have hr := W.chart.homogeneousBracket_eq_sliceValue _ _ ((P.layout.locate 1).strictMono hpq)
      (P.layout.locate_weight 1 p) (P.layout.locate_weight 1 q)
    rw [W.chart.actual.sliceValue_finRange] at hr
    rw [show simsRightHomogeneousBracket G 1 1 (W.layerMark 1 p) (W.layerMark 1 q) = _ from hr, map_sum]
    exact Finset.sum_congr rfl fun j _ => (map_nsmul F _ _).trans (congrArg (_ • ·) (hF j))
  have hentry (p q : Fin (P.layout.layerSize 1)) (hpq : p < q) (t : Fin (P.layout.layerSize 2)) :
      β (b₁ p) (b₁ q) t =
        (W.chart.bracket (P.layout.locate 1 p) (P.layout.locate 1 q) (P.layout.locate 2 t) : ZMod 2) := by
    rw [hsum p q hpq, Finset.sum_apply]
    simp [b₂, Pi.basisFun_apply, Pi.single_apply, Pi.smul_apply]
  have hpivot (j) : β (b₁ (P.sites.core (P.sites.a j))) (b₁ (P.sites.core (P.sites.b j))) = b₂ j := by
    rw [hsum _ _ (P.sites.core.strictMono (P.sites.lt j))]
    have he := W.second j
    change W.chart.bracket (P.layout.locate 1 (P.sites.core (P.sites.a j)))
      (P.layout.locate 1 (P.sites.core (P.sites.b j))) = _ at he
    simp only [he, (P.layout.locate 2).injective.eq_iff]
    simp
  refine ⟨⟨E, F, hE, hF, β, hβ, ?_, ?_, hsum, hpivot, ?_⟩⟩
  · intro x
    obtain ⟨u, rfl⟩ := E.surjective x
    rw [hβ, simsRightHomogeneousBracket_one_self, map_zero]
  · intro p q hpq t
    change (β (b₁ p) (b₁ q) t).val = _
    rw [hentry p q hpq t, ZMod.val_natCast_of_lt]
    have h := W.boundedBracket (P.layout.locate 1 p) (P.layout.locate 1 q) (P.layout.locate 2 t)
    rwa [W.chart.actual.rawRadix_locate 2 (by decide), W.radix, h₂, pow_one] at h
  · apply top_unique
    rw [← b₂.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    rw [← hpivot j]
    exact Submodule.apply_mem_map₂ β Submodule.mem_top Submodule.mem_top

namespace BinaryLeadingData

omit [Group.IsNilpotent G]

variable {W : P.Witness G} (D : BinaryLeadingData W)

/-- Projecting a stored row to any binary covector reads the same strict-pair
entry of the projected alternating form. -/
theorem scalar_entry (ℓ : SimsBinaryLayer P 2 →ₗ[ZMod 2] ZMod 2)
    (p q : Fin (P.layout.layerSize 1)) (hpq : p < q) :
    D.pairing.compr₂ ℓ (Pi.basisFun (ZMod 2) _ p) (Pi.basisFun (ZMod 2) _ q) =
      ∑ t, (W.chart.bracket (P.layout.locate 1 p) (P.layout.locate 1 q)
        (P.layout.locate 2 t) : ZMod 2) * ℓ (Pi.basisFun (ZMod 2) _ t) := by
  rw [LinearMap.compr₂_apply, D.row_sum p q hpq, map_sum]
  exact Finset.sum_congr rfl fun t _ => by rw [map_nsmul, nsmul_eq_mul]

/-- Distinct target covectors give distinct scalar leading forms. -/
theorem scalar_injective : Function.Injective (fun ℓ : SimsBinaryLayer P 2 →ₗ[ZMod 2] ZMod 2 =>
    D.pairing.compr₂ ℓ) := by
  intro ℓ k he
  apply (Pi.basisFun (ZMod 2) _).ext
  intro j
  rw [← D.pivot j]
  exact congrArg (fun f : SimsBinaryLayer P 1 →ₗ[ZMod 2] SimsBinaryLayer P 1 →ₗ[ZMod 2] ZMod 2 =>
    f (Pi.basisFun (ZMod 2) _ (P.sites.core (P.sites.a j))) (Pi.basisFun (ZMod 2) _ (P.sites.core (P.sites.b j)))) he

end BinaryLeadingData

end SimsOuterProfile.Witness

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.SimsOuterProfile.Witness.nonempty_binaryLeadingData' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsOuterProfile.Witness.nonempty_binaryLeadingData
