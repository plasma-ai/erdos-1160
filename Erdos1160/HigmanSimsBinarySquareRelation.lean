module

public import Erdos1160.HigmanSimsBinaryScalarJacobi
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group

/-!
# Squares and the mixed bracket in three binary ordinary layers
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup
open scoped commutatorElement

attribute [local instance] simsReadLayerCommGroup

local notation "𝔽₂" => ZMod 2

variable {G : Type*} [Group G]

private abbrev readLayer {i : ℕ} (x : simsWeightSubgroup G i) : SimsReadAddLayer G i :=
  Additive.ofMul (simsWeightStripMap G i (i + 1) x)

private def squareNext {i : ℕ} (h : ∀ x : SimsReadAddLayer G i, (2 : ℕ) • x = 0)
    (x : simsWeightSubgroup G i) : simsWeightSubgroup G (i + 1) := by
  refine ⟨(x : G) ^ 2, ?_⟩
  have hx : simsWeightStripMap G i (i + 1) (x ^ 2) = 1 := by
    rw [map_pow]
    exact congrArg Additive.toMul (h (readLayer x))
  have hk := MonoidHom.mem_ker.mpr hx
  rw [simsWeightStripMap_ker] at hk
  exact hk

private theorem commutes_mod_four (u v : simsWeightSubgroup G 2) :
    Commute (simsWeightProjection G 4 (u : G)) (simsWeightProjection G 4 (v : G)) := by
  apply commutatorElement_eq_one_iff_commute.mp
  rw [← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).mpr
    (simsWeightCommutator_mem (i := 2) (j := 2) (by decide) (by decide) le_rfl u.property v.property)

/-- Squaring on the second homogeneous factor takes values in the third factor.
Its value agrees with the square of every lift. -/
private theorem exists_second_square
    (h₂ : ∀ x : SimsReadAddLayer G 2, (2 : ℕ) • x = 0)
    (h₃ : ∀ x : SimsReadAddLayer G 3, (2 : ℕ) • x = 0) :
    ∃ f : SimsReadAddLayer G 2 →+ SimsReadAddLayer G 3,
      ∀ u : simsWeightSubgroup G 2, f (readLayer u) = readLayer (squareNext h₂ u) := by
  let φ := simsWeightStripMap G 2 3
  let F : simsWeightSubgroup G 2 →* simsWeightStrip G 3 4 :=
    { toFun := fun u => (readLayer (squareNext h₂ u)).toMul
      map_one' := by apply Subtype.ext; change simsWeightProjection G 4 ((1 : G) ^ 2) = 1; rw [one_pow, map_one]
      map_mul' := by
        intro u v
        apply Subtype.ext
        change simsWeightProjection G 4 (((u : G) * v) ^ 2) =
          simsWeightProjection G 4 ((u : G) ^ 2) * simsWeightProjection G 4 ((v : G) ^ 2)
        simp only [map_pow, map_mul]
        exact (commutes_mod_four u v).mul_pow 2 }
  have hk : φ.ker ≤ F.ker := by
    intro u hu
    change u ∈ (simsWeightStripMap G 2 3).ker at hu
    rw [simsWeightStripMap_ker] at hu
    let v : simsWeightSubgroup G 3 := ⟨(u : G), hu⟩
    change F u = 1
    have hv := congrArg Additive.toMul (h₃ (readLayer v))
    apply Subtype.ext
    change simsWeightProjection G 4 ((u : G) ^ 2) = 1
    rw [map_pow]
    exact congrArg Subtype.val hv
  let e := QuotientGroup.quotientKerEquivOfSurjective φ (simsWeightStripMap_surjective G 2 3)
  let L := QuotientGroup.lift φ.ker F hk
  refine ⟨(L.comp e.symm.toMonoidHom).toAdditive, ?_⟩
  intro u
  have he : e.symm (φ u) = QuotientGroup.mk u := e.symm_apply_eq.mpr rfl
  change L (e.symm (φ u)) = F u
  rw [he]
  rfl

private theorem layer_binary {i : ℕ} {ι : Type*}
    (E : SimsReadAddLayer G i ≃+ (ι → 𝔽₂)) (x : SimsReadAddLayer G i) : (2 : ℕ) • x = 0 := by
  apply E.injective
  rw [map_nsmul, map_zero]
  funext j
  simp [Pi.smul_apply, nsmul_eq_mul, show (2 : 𝔽₂) = 0 by decide]

/-- The square of a first-layer lift and the square map on the second layer
satisfy the collected group relation in the third ordinary factor. -/
private theorem exists_layer_square_relation
    (h₁ : ∀ x : SimsReadAddLayer G 1, (2 : ℕ) • x = 0)
    (h₂ : ∀ x : SimsReadAddLayer G 2, (2 : ℕ) • x = 0)
    (h₃ : ∀ x : SimsReadAddLayer G 3, (2 : ℕ) • x = 0) :
    ∃ (S : SimsReadAddLayer G 1 → SimsReadAddLayer G 2)
      (ρ : SimsReadAddLayer G 2 →+ SimsReadAddLayer G 3),
      (∀ x y, ρ (simsRightHomogeneousBracket G 1 1 x y) =
        simsRightHomogeneousBracket G 2 1 (S x) y +
        simsRightHomogeneousBracket G 2 1 (simsRightHomogeneousBracket G 1 1 x y) x) ∧
      ∀ x, simsRightHomogeneousBracket G 2 1 (S x) x = 0 := by
  classical
  obtain ⟨ρ, hρ⟩ := exists_second_square h₂ h₃
  choose lift hlift using fun x : SimsReadAddLayer G 1 =>
    simsWeightStripMap_surjective G 1 2 x.toMul
  have hr (x : SimsReadAddLayer G 1) : readLayer (lift x) = x := congrArg Additive.ofMul (hlift x)
  refine ⟨fun x => readLayer (squareNext h₁ (lift x)), ρ, ?_, ?_⟩
  · intro x y
    let u := lift x
    let v := lift y
    let w : simsWeightSubgroup G 2 := ⟨⁅(u : G), (v : G)⁆,
      simsWeightCommutator_mem (i := 1) (j := 1) (by decide) (by decide) le_rfl u.property v.property⟩
    have hw : simsRightHomogeneousBracket G 1 1 x y = readLayer w := by
      rw [← hr x, ← hr y]
      exact simsRightHomogeneousBracket_actual (by decide : 0 < 1) (by decide : 0 < 1) u v
    rw [hw, hρ]
    change _ = simsRightHomogeneousBracket G 2 1 (readLayer (squareNext h₁ u)) y +
      simsRightHomogeneousBracket G 2 1 (readLayer w) x
    conv_rhs => arg 1; arg 2; rw [← hr y]
    conv_rhs => arg 2; arg 2; rw [← hr x]
    rw [simsRightHomogeneousBracket_actual (by decide : 0 < 2) (by decide : 0 < 1),
      simsRightHomogeneousBracket_actual (by decide : 0 < 2) (by decide : 0 < 1)]
    rw [add_comm (Additive.ofMul _) (Additive.ofMul _)]
    apply congrArg Additive.ofMul
    change simsWeightStripMap G 3 4 _ = simsWeightStripMap G 3 4 _ * simsWeightStripMap G 3 4 _
    rw [← map_mul]
    apply congrArg (simsWeightStripMap G 3 4)
    apply Subtype.ext
    change ⁅(u : G), (v : G)⁆ ^ 2 =
      ⁅⁅(u : G), (v : G)⁆, (u : G)⁆ * ⁅(u : G) ^ 2, (v : G)⁆
    simp only [commutatorElement_def, pow_two]
    group
  · intro x
    let u := lift x
    change simsRightHomogeneousBracket G 2 1 (readLayer (squareNext h₁ u)) x = 0
    conv_lhs => arg 2; rw [← hr x]
    rw [simsRightHomogeneousBracket_actual (by decide : 0 < 2) (by decide : 0 < 1)]
    have he : (⟨⁅((squareNext h₁ u : simsWeightSubgroup G 2) : G), (u : G)⁆,
        simsWeightCommutator_mem (i := 2) (j := 1) (by decide) (by decide) le_rfl
          (squareNext h₁ u).property u.property⟩ : simsWeightSubgroup G 3) = 1 := by
      apply Subtype.ext
      exact ((Commute.refl (u : G)).pow_left 2).commutator_eq
    rw [he, map_one]
    rfl

namespace SimsOuterProfile.Witness

variable {m d c : ℕ} {P : SimsOuterProfile m d c} [Finite G] [Group.IsNilpotent G]

/-- In the filed binary coordinates, squares of first-layer lifts and the
additive square map on the second layer obey the mixed square relation. -/
theorem exists_binarySquareRelation (W : P.Witness G) (D : W.BinaryLeadingData)
    (J : ∀ t, W.BinaryScalarJacobiData D t) (h₃ : ∀ j, P.radixExponent 3 j = 1) :
    ∃ (S : SimsBinaryLayer P 1 → SimsBinaryLayer P 2)
      (ρ : SimsBinaryLayer P 2 →ₗ[𝔽₂] SimsBinaryLayer P 3),
      (∀ x y t, ρ (D.pairing x y) t =
        (J t).action y (S x) + (J t).action x (D.pairing x y)) ∧
      ∀ x t, (J t).action x (S x) = 0 := by
  classical
  choose J' E hE using W.exists_actualBinaryScalarJacobiData D h₃
  have hJ (t) : (J t).action = (J' t).action := by
    apply (Pi.basisFun 𝔽₂ _).ext
    intro p
    apply (Pi.basisFun 𝔽₂ _).ext
    intro q
    exact ZMod.val_injective 2 (((J t).entry q p).trans ((J' t).entry q p).symm)
  obtain ⟨e₃, _⟩ := W.exists_binaryLayerCoordinates 2 h₃
  obtain ⟨S, ρ, hS, hdiag⟩ := exists_layer_square_relation
    (layer_binary D.first) (layer_binary D.second) (layer_binary e₃)
  let proj : SimsReadAddLayer G 3 →+ SimsBinaryLayer P 3 :=
    { toFun := fun z t => E t z t
      map_zero' := by ext t; change E t 0 t = 0; rw [map_zero]; rfl
      map_add' := by intro u v; ext t; change E t (u + v) t = E t u t + E t v t; rw [map_add]; rfl }
  let sq := (proj.comp (ρ.comp D.second.symm.toAddMonoidHom)).toZModLinearMap 2
  refine ⟨fun x => D.second (S (D.first.symm x)), sq, ?_, ?_⟩
  · intro x y t
    obtain ⟨x, rfl⟩ := D.first.surjective x
    obtain ⟨y, rfl⟩ := D.first.surjective y
    dsimp only
    rw [D.first.symm_apply_apply, D.actual, hJ t, hE t, hE t]
    change E t (ρ (D.second.symm (D.second (simsRightHomogeneousBracket G 1 1 x y)))) t = _
    rw [D.second.symm_apply_apply, hS, map_add]
    rfl
  · intro x t
    obtain ⟨x, rfl⟩ := D.first.surjective x
    dsimp only
    rw [D.first.symm_apply_apply, hJ t, hE t, hdiag, map_zero]
    rfl

end SimsOuterProfile.Witness

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.SimsOuterProfile.Witness.exists_binarySquareRelation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsOuterProfile.Witness.exists_binarySquareRelation
