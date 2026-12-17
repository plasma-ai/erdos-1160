module

public import Erdos1160.CentralLiftRelationCommute
public import Erdos1160.CentralRelationGeneratorIdentities
public import Erdos1160.CentralTwoForwardCover
public import Erdos1160.CentralTwoGeneratorColumns
public import Erdos1160.FrattiniQuotientStructure
import all Erdos1160.CentralRelationGeneratorIdentities

/-!
# Relative relation dimensions for marked binary factor sets

Cocycle values on squares and commutator pairs detect vanishing
generators in the relative relation layer.
-/

@[expose] public section

open Finset Subgroup
open scoped commutatorElement

namespace Erdos1160

set_option backward.isDefEq.respectTransparency false

variable {Q : Type} [Group Q] [Finite Q]

/-- A central quotient involution has a lift squaring to the kernel generator. -/
def HasCentralLineSquareRoot (c : Q → Q → ZMod 2) : Prop :=
  ∃ a ∈ center Q, a ^ 2 = 1 ∧ c a a = 1

/-- A central marked lift or a marked square root removes a relative commutator. -/
def MarkedRelativeCommutatorVanishes (g : Fin 4 → Q) (c : Q → Q → ZMod 2) (i : Fin 4) : Prop :=
  (g i ^ 2 = 1 ∧ c (g i) (g i) = 1) ∨
    ∀ j, Commute (g i) (g j) ∧ c (g i) (g j) = c (g j) (g i)

/-- A Frattini involution has a lift whose commutator is the kernel generator. -/
def MarkedRelativeSquareVanishes (g : Fin 4 → Q) (c : Q → Q → ZMod 2) : Prop :=
  ∃ a ∈ frattini Q, a ^ 2 = 1 ∧ c a a = 0 ∧
    ∃ i, Commute a (g i) ∧ c a (g i) + c (g i) a = 1

/-- Lift each free generator with binary coordinate zero. -/
def markedCentralTwoLift (g : Fin 4 → Q) (c : Q → Q → ZMod 2)
    (hc : IsCentralTwoCocycle c) : FreeGroup (Fin 4) →* centralTwoModel c hc :=
  FreeGroup.lift fun i => (g i, (0 : ZMod 2))

private def markedCentralTwoProjection (c : Q → Q → ZMod 2)
    (hc : IsCentralTwoCocycle c) : centralTwoModel c hc →* Q :=
  MonoidHom.mk' Prod.fst (fun _ _ => rfl)

private theorem markedCentralTwoLift_projection (g : Fin 4 → Q)
    (c : Q → Q → ZMod 2) (hc : IsCentralTwoCocycle c) :
    (markedCentralTwoProjection c hc).comp (markedCentralTwoLift g c hc) = FreeGroup.lift g :=
  FreeGroup.ext_hom _ _ fun i => by
    rw [MonoidHom.comp_apply, markedCentralTwoLift, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    rfl

private theorem marked_central_two_square (c : Q → Q → ZMod 2)
    (hc : IsCentralTwoCocycle c) (x : centralTwoModel c hc) :
    x ^ 2 = ((x.1 ^ 2, c x.1 x.1) : centralTwoModel c hc) := by
  rw [pow_two]
  have he : x * x = (x.1 * x.1, x.2 + x.2 + c x.1 x.1) := rfl
  rw [he, CharTwo.add_self_eq_zero, zero_add, pow_two]

private theorem marked_central_two_commutator (c : Q → Q → ZMod 2)
    (hc : IsCentralTwoCocycle c) (a b : Q) (ha : Commute a b) (d e : ZMod 2) :
    let x : centralTwoModel c hc := (a, d)
    let y : centralTwoModel c hc := (b, e)
    ⁅x, y⁆ = ((1, c a b + c b a) : centralTwoModel c hc) := by
  let x : centralTwoModel c hc := (a, d)
  let y : centralTwoModel c hc := (b, e)
  let t : centralTwoModel c hc := (1, c a b + c b a)
  have hxy : x * y = t * (y * x) := by
    apply Prod.ext
    · change a * b = 1 * (b * a)
      rw [one_mul, ha.eq]
    · change d + e + c a b = c a b + c b a + (e + d + c b a) + c 1 (b * a)
      rw [hc.2.1, add_zero]
      calc
        _ = d + e + c a b + (c b a + c b a) := by rw [CharTwo.add_self_eq_zero, add_zero]
        _ = _ := by ac_rfl
  change ⁅x, y⁆ = t
  rw [commutatorElement_def, hxy, mul_assoc t, mul_inv_cancel_right, mul_inv_cancel_right]

private theorem free_marked_lift_commutator_vanishes
    (g : Fin 4 → Q) (c : Q → Q → ZMod 2) (hc : IsCentralTwoCocycle c)
    (z : FreeGroup (Fin 4)) (hz : markedCentralTwoLift g c hc z = (1, 1))
    (hPhi : z ∈ exponentTwoLayer (⊤ : Subgroup (FreeGroup (Fin 4))))
    (i : Fin 4) (hi : MarkedRelativeCommutatorVanishes g c i) :
    ⁅z, FreeGroup.of i⁆ ∈ exponentTwoLayer (markedCentralTwoLift g c hc).ker := by
  let f := markedCentralTwoLift g c hc
  have hfi (j : Fin 4) : f (FreeGroup.of j) = (g j, 0) := FreeGroup.lift_apply_of
  rcases hi with ⟨hsquare, hbit⟩ | hcentral
  · have himage : f ((FreeGroup.of i) ^ 2) = f z := by
      rw [map_pow, marked_central_two_square]
      change ((f (FreeGroup.of i)).1 ^ 2, c (f (FreeGroup.of i)).1 (f (FreeGroup.of i)).1) = f z
      rw [hfi]
      change (g i ^ 2, c (g i) (g i)) = f z
      rw [hsquare, hbit]
      exact hz.symm
    have hk : (FreeGroup.of i) ^ 2 * z⁻¹ ∈ f.ker := by
      change f ((FreeGroup.of i) ^ 2 * z⁻¹) = 1
      rw [map_mul, map_inv, himage, mul_inv_cancel]
    exact commutator_mem_layer_of_square_lift z (FreeGroup.of i) hk
  · have hgen (j : Fin 4) : Commute (f (FreeGroup.of i)) (f (FreeGroup.of j)) := by
      rw [hfi, hfi]
      apply commutatorElement_eq_one_iff_commute.mp
      rw [marked_central_two_commutator c hc _ _ (hcentral j).1, (hcentral j).2, CharTwo.add_self_eq_zero]
      rfl
    have hall (x : FreeGroup (Fin 4)) : Commute (f (FreeGroup.of i)) (f x) := by
      induction x using FreeGroup.induction_on with
      | one =>
        rw [map_one]
        exact Commute.one_right _
      | of j => exact hgen j
      | inv_of j _ =>
        rw [map_inv]
        exact (hgen j).inv_right
      | mul a b ha hb =>
        rw [map_mul]
        exact ha.mul_right hb
    apply commutator_mem_exponentTwoLayer_of_central_mod f.ker z (FreeGroup.of i) hPhi
    intro u
    change f ⁅FreeGroup.of i, u⁆ = 1
    rw [map_commutatorElement, (hall u).commutator_eq]

private theorem free_marked_lift_square_vanishes
    (g : Fin 4 → Q) (c : Q → Q → ZMod 2) (hc : IsCentralTwoCocycle c)
    (hQ : IsPGroup 2 Q) (hq : Function.Surjective (FreeGroup.lift g))
    (z : FreeGroup (Fin 4)) (hz : markedCentralTwoLift g c hc z = (1, 1))
    (hzR : z ∈ (FreeGroup.lift g).ker)
    (hNR : (markedCentralTwoLift g c hc).ker ≤ (FreeGroup.lift g).ker)
    (hRN : exponentTwoLayer (FreeGroup.lift g).ker ≤ (markedCentralTwoLift g c hc).ker)
    (hzero : MarkedRelativeSquareVanishes g c) :
    z ^ 2 ∈ exponentTwoLayer (markedCentralTwoLift g c hc).ker := by
  let f := markedCentralTwoLift g c hc
  let q := FreeGroup.lift g
  obtain ⟨a, haΦ, hasq, hab, i, hac, hi⟩ := hzero
  have himage : (exponentTwoLayer (⊤ : Subgroup (FreeGroup (Fin 4)))).map q = frattini Q := by
    rw [exponentTwoLayer_map _ _ hq, map_top_of_surjective q hq, exponentTwoLayer_top_eq_frattini hQ]
  obtain ⟨u, huΦ, huq⟩ := (show a ∈ (exponentTwoLayer (⊤ : Subgroup (FreeGroup (Fin 4)))).map q
    from himage.symm ▸ haΦ)
  have huf : (f u).1 = a := by
    change ((markedCentralTwoProjection c hc).comp f) u = a
    rw [markedCentralTwoLift_projection]
    exact huq
  have huf' : f u = ((a, (f u).2) : centralTwoModel c hc) := Prod.ext huf rfl
  have hu₂ : u ^ 2 ∈ f.ker := by
    change f (u ^ 2) = 1
    rw [map_pow, marked_central_two_square]
    change ((f u).1 ^ 2, c (f u).1 (f u).1) = (1, 0)
    rw [huf, hasq, hab]
  have hw : ⁅u, FreeGroup.of i⁆ * z⁻¹ ∈ f.ker := by
    change f (⁅u, FreeGroup.of i⁆ * z⁻¹) = 1
    have hfi : f (FreeGroup.of i) = (g i, 0) := FreeGroup.lift_apply_of
    rw [map_mul, map_inv, map_commutatorElement]
    conv_lhs => arg 1; arg 1; rw [huf']
    rw [hfi, marked_central_two_commutator c hc _ _ hac, hi, hz, mul_inv_cancel]
  exact square_mem_layer_of_frattini_involution_commutator hNR hRN u (FreeGroup.of i) z hzR huΦ hu₂ hw

/-- A marked factor set with a square root of the central kernel line has
no relative dimension growth when the root is central modulo that line. -/
theorem marked_central_two_growth_le_zero_of_central_line_square
    (g : Fin 4 → Q) (c : Q → Q → ZMod 2) (hc : IsCentralTwoCocycle c)
    (hf : Function.Surjective (markedCentralTwoLift g c hc))
    (hNR : (markedCentralTwoLift g c hc).ker ≤ (FreeGroup.lift g).ker)
    (hRN : exponentTwoLayer (FreeGroup.lift g).ker ≤ (markedCentralTwoLift g c hc).ker)
    (hPhi : (FreeGroup.lift g).ker ≤ exponentTwoLayer ⊤)
    (hindex : (markedCentralTwoLift g c hc).ker.relIndex (FreeGroup.lift g).ker = 2)
    (hroot : HasCentralLineSquareRoot c) :
    Module.finrank (ZMod 2) (ExponentTwoLayerSpace (markedCentralTwoLift g c hc).ker) ≤
      Module.finrank (ZMod 2) (ExponentTwoLayerSpace (FreeGroup.lift g).ker) := by
  let f := markedCentralTwoLift g c hc
  obtain ⟨a, haZ, hasq, hab⟩ := hroot
  obtain ⟨u, hu⟩ := hf ((a, 0) : centralTwoModel c hc)
  obtain ⟨z, hz⟩ := hf ((1, 1) : centralTwoModel c hc)
  have hzR : z ∈ (FreeGroup.lift g).ker := by
    change (FreeGroup.lift g) z = 1
    rw [← markedCentralTwoLift_projection g c hc]
    change (markedCentralTwoProjection c hc) (f z) = 1
    rw [hz]
    rfl
  have hzN : z ∉ f.ker := by
    intro h
    have hz0 : f z = 1 := h
    rw [hz] at hz0
    exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg Prod.snd hz0)
  have hzsq : u ^ 2 * z⁻¹ ∈ f.ker := by
    change f (u ^ 2 * z⁻¹) = 1
    have husq : f u ^ 2 = f z := by
      rw [marked_central_two_square]
      change ((f u).1 ^ 2, c (f u).1 (f u).1) = f z
      rw [hu]
      change (a ^ 2, c a a) = f z
      rw [hasq, hab]
      exact hz.symm
    rw [map_mul, map_pow, map_inv, husq, mul_inv_cancel]
  have hline (i : Fin 4) : ⁅u, FreeGroup.of i⁆ ∈ f.ker ∨
      ⁅u, FreeGroup.of i⁆ * z⁻¹ ∈ f.ker := by
    change f ⁅u, FreeGroup.of i⁆ = 1 ∨ f (⁅u, FreeGroup.of i⁆ * z⁻¹) = 1
    have hfi : f (FreeGroup.of i) = (g i, 0) := FreeGroup.lift_apply_of
    have hac : Commute a (g i) := (mem_center_iff.mp haZ (g i)).symm
    rw [map_mul, map_inv, map_commutatorElement, hu, hfi,
      marked_central_two_commutator c hc _ _ hac, hz]
    generalize c a (g i) + c (g i) a = b
    fin_cases b
    · exact Or.inl rfl
    · exact Or.inr (mul_inv_cancel _)
  let : f.ker.FiniteIndex := ⟨by
    rw [index_ker, MonoidHom.range_eq_top.mpr hf, Subgroup.card_top]
    exact Nat.card_pos.ne'⟩
  exact exponentTwoLayer_growth_le_zero_of_central_line_square FreeGroup.of
    (FreeGroup.closure_range_of _) hNR hRN hPhi hindex ⟨z, hzR⟩ hzN u hzsq hline

/-- The retained square and commutator coordinates give a relation dimension
bound for the remaining marked factor sets. -/
theorem marked_central_two_growth_le_of_retained_coordinates
    (g : Fin 4 → Q) (c : Q → Q → ZMod 2) (hc : IsCentralTwoCocycle c)
    (hf : Function.Surjective (markedCentralTwoLift g c hc))
    (hQ : IsPGroup 2 Q) (hq : Function.Surjective (FreeGroup.lift g))
    (hNR : (markedCentralTwoLift g c hc).ker ≤ (FreeGroup.lift g).ker)
    (hRN : exponentTwoLayer (FreeGroup.lift g).ker ≤ (markedCentralTwoLift g c hc).ker)
    (hPhi : (FreeGroup.lift g).ker ≤ exponentTwoLayer ⊤)
    (hindex : (markedCentralTwoLift g c hc).ker.relIndex (FreeGroup.lift g).ker = 2)
    (keep : Finset (Option (Fin 4)))
    (hkeep : ∀ j ∉ keep, match j with
      | none => MarkedRelativeSquareVanishes g c
      | some i => MarkedRelativeCommutatorVanishes g c i) :
    Module.finrank (ZMod 2) (ExponentTwoLayerSpace (markedCentralTwoLift g c hc).ker) + 1 ≤
      Module.finrank (ZMod 2) (ExponentTwoLayerSpace (FreeGroup.lift g).ker) + keep.card := by
  let f := markedCentralTwoLift g c hc
  obtain ⟨z, hz⟩ := hf ((1, 1) : centralTwoModel c hc)
  have hzR : z ∈ (FreeGroup.lift g).ker := by
    change (FreeGroup.lift g) z = 1
    rw [← markedCentralTwoLift_projection g c hc]
    change (markedCentralTwoProjection c hc) (f z) = 1
    rw [hz]
    rfl
  have hzN : z ∉ f.ker := by
    intro h
    have hz0 : f z = 1 := h
    rw [hz] at hz0
    exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg Prod.snd hz0)
  let : f.ker.FiniteIndex := ⟨by
    rw [index_ker, MonoidHom.range_eq_top.mpr hf, Subgroup.card_top]
    exact Nat.card_pos.ne'⟩
  apply exponentTwoLayer_finrank_drop_le_of_relative_generator_set FreeGroup.of
    (FreeGroup.closure_range_of _) hNR hRN hPhi hindex ⟨z, hzR⟩ hzN keep
  intro j hj
  cases j with
  | none => exact free_marked_lift_square_vanishes g c hc hQ hq z hz hzR hNR hRN (hkeep none hj)
  | some i => exact free_marked_lift_commutator_vanishes g c hc z hz (hPhi hzR) i (hkeep (some i) hj)

end Erdos1160

/-- info: 'Erdos1160.marked_central_two_growth_le_zero_of_central_line_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.marked_central_two_growth_le_zero_of_central_line_square

/-- info: 'Erdos1160.marked_central_two_growth_le_of_retained_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.marked_central_two_growth_le_of_retained_coordinates
