module

public import Erdos1160.NormalPrime
public import Erdos1160.OrderEightEncoding
import all Erdos1160.OrderEightActionCount
import Erdos1160.DihedralEightCyclicProductActions
import Erdos1160.ElementaryEightBinaryActions
import Erdos1160.OrderEightCyclicProductActionReps
import Erdos1160.OrderFifteenCyclic
import Erdos1160.SylowCore
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Order-120 groups with a normal subgroup of order fifteen

The kernel of order fifteen is cyclic. Its automorphisms are the eight
units modulo fifteen. The action representatives for each group of order
eight give representatives of the split extensions.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- Existence of a normal subgroup of order fifteen. -/
def HasNormalFifteen (G : FiniteGrp.{0}) : Prop :=
  ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 15

private abbrev Fifteen := CyclicPrime 15
private abbrev BinaryPair := Multiplicative (ZMod 2 × ZMod 2)
private abbrev Aut := MulAut Fifteen
private abbrev UnitFifteen := (ZMod 15)ˣ

private theorem card_fifteen : Nat.card Fifteen = 15 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private noncomputable def autFifteenEquiv : Aut ≃* UnitFifteen :=
  cast (congrArg (fun n => Aut ≃* (ZMod n)ˣ) card_fifteen)
    (IsCyclic.mulAutMulEquiv Fifteen)

private local instance (i : Fin 5) : Fintype (OrderEightParent i) :=
  inferInstanceAs (Fintype (Fin 8))

private local instance (i : Fin 5) : DecidableEq (OrderEightParent i) :=
  inferInstanceAs (DecidableEq (Fin 8))

private def cyclicProductUnit (a : OrderEightParent 1) : UnitFifteen :=
  (ZMod.unitOfCoprime 2 (by decide)) ^ ((a : Fin 8).val % 4) *
    (ZMod.unitOfCoprime 14 (by decide)) ^ ((a : Fin 8).val / 4)

private noncomputable def orderEightProductAutFifteen : OrderEightParent 1 ≃* Aut :=
  (show OrderEightParent 1 ≃* UnitFifteen from
    { Equiv.ofBijective cyclicProductUnit (by
        constructor <;> decide +kernel) with
      map_mul' := by decide +kernel }).trans autFifteenEquiv.symm

private def cyclicEightAction (a : OrderEightParent 1) : OrderEightParent 0 →* OrderEightParent 1 where
  toFun x := a ^ (x : Fin 8).val
  map_one' := by change a ^ 0 = 1; exact pow_zero a
  map_mul' := by
    have h : ∀ u : OrderEightParent 1, ∀ x y : OrderEightParent 0,
        u ^ ((x * y : OrderEightParent 0) : Fin 8).val =
          u ^ (x : Fin 8).val * u ^ (y : Fin 8).val := by decide +kernel
    exact h a

private def cyclicEightInversion : OrderEightParent 0 ≃* OrderEightParent 0 where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' := by decide +kernel

private def cyclicEightActionRepresentatives (r : Fin 6) : OrderEightParent 0 →* OrderEightParent 1 :=
  cyclicEightAction ((![0, 1, 2, 4, 5, 6] : Fin 6 → Fin 8) r)

private def cyclicEightActionTransport (b : Bool) : OrderEightParent 0 ≃* OrderEightParent 0 :=
  if b then cyclicEightInversion else MulEquiv.refl _

private theorem exists_cyclic_eight_fifteen_action_reps :
    ∃ rep : Fin 6 → (OrderEightParent 0 →* OrderEightParent 1),
      ∀ φ, ∃ (r : Fin 6) (u : OrderEightParent 0 ≃* OrderEightParent 0),
        φ = (rep r).comp u.toMonoidHom := by
  have h : ∀ a : OrderEightParent 1, ∃ (i : Fin 6) (b : Bool),
      a = cyclicEightActionRepresentatives i (cyclicEightActionTransport b (orderEightGen 0 0)) := by
    decide +kernel
  refine ⟨cyclicEightActionRepresentatives, fun φ => ?_⟩
  obtain ⟨i, b, hi⟩ := h (φ (orderEightGen 0 0))
  refine ⟨i, cyclicEightActionTransport b, order_eight_hom_ext ?_⟩
  intro j
  fin_cases j
  · exact hi
  · change φ (orderEightGen 0 1) = ((cyclicEightActionRepresentatives i).comp _) (orderEightGen 0 1)
    rw [show orderEightGen 0 1 = 1 by decide +kernel, map_one, map_one]
  · change φ (orderEightGen 0 2) = ((cyclicEightActionRepresentatives i).comp _) (orderEightGen 0 2)
    rw [show orderEightGen 0 2 = 1 by decide +kernel, map_one, map_one]

private theorem order_eight_fifteen_actions_transport {i : Fin 5} {k : ℕ}
    (h : ∃ rep : Fin k → (OrderEightParent i →* OrderEightParent 1),
      ∀ φ, ∃ (r : Fin k) (u : OrderEightParent i ≃* OrderEightParent i),
        φ = (rep r).comp u.toMonoidHom) :
    ∃ rep : Fin k → (OrderEightParent i →* Aut),
      ∀ φ, ∃ (r : Fin k) (u : OrderEightParent i ≃* OrderEightParent i),
        φ = (rep r).comp u.toMonoidHom := by
  let e := orderEightProductAutFifteen
  obtain ⟨rep, hrep⟩ := h
  refine ⟨fun r => e.toMonoidHom.comp (rep r), fun φ => ?_⟩
  obtain ⟨r, u, hu⟩ := hrep (e.symm.toMonoidHom.comp φ)
  refine ⟨r, u, MonoidHom.ext fun x => ?_⟩
  apply e.symm.injective
  simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using
    DFunLike.congr_fun hu x

private def binaryUnit (v : BinaryPair) : UnitFifteen :=
  (if v.toAdd.1 = 0 then 1 else ZMod.unitOfCoprime 4 (by decide)) *
    (if v.toAdd.2 = 0 then 1 else ZMod.unitOfCoprime 11 (by decide))

private def binaryUnitHom : BinaryPair →* UnitFifteen where
  toFun := binaryUnit
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

private theorem binaryUnitHom_injective : Function.Injective binaryUnitHom := by
  decide +kernel

private theorem binaryUnitHom_cover : ∀ a : UnitFifteen, a ^ 2 = 1 →
    ∃ b : BinaryPair, binaryUnitHom b = a := by
  decide +kernel

private noncomputable def binaryAutHom : BinaryPair →* Aut :=
  autFifteenEquiv.symm.toMonoidHom.comp binaryUnitHom

private theorem binaryAutHom_injective : Function.Injective binaryAutHom :=
  autFifteenEquiv.symm.injective.comp binaryUnitHom_injective

private theorem binaryAutHom_cover (a : Aut) (ha : a ^ 2 = 1) :
    ∃ b : BinaryPair, binaryAutHom b = a := by
  obtain ⟨b, hb⟩ := binaryUnitHom_cover (autFifteenEquiv a) (by rw [← map_pow, ha, map_one])
  exact ⟨b, autFifteenEquiv.injective (by simpa only [binaryAutHom, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] using hb)⟩

private def actionCount (i : Fin 5) : ℕ := (![6, 13, 5, 10, 5] : Fin 5 → ℕ) i

private theorem exists_order_eight_fifteen_action_reps (i : Fin 5) :
    ∃ rep : Fin (actionCount i) → (OrderEightParent i →* Aut),
      ∀ φ, ∃ r u, φ = (rep r).comp (u : OrderEightParent i ≃* OrderEightParent i).toMonoidHom := by
  fin_cases i
  · exact order_eight_fifteen_actions_transport exists_cyclic_eight_fifteen_action_reps
  · exact order_eight_fifteen_actions_transport exists_order_eight_cyclic_product_action_reps
  · exact exists_order_eight_elementary_action_reps binaryAutHom binaryAutHom_injective binaryAutHom_cover
  · exact order_eight_fifteen_actions_transport exists_dihedral_eight_cyclic_product_hom_representatives
  · exact order_eight_fifteen_actions_transport exists_order_eight_quaternion_action_reps

/-- The cyclic order-fifteen kernel contributes at most 39 classes. -/
theorem normal_fifteen_one_twenty_classes_le : gWith HasNormalFifteen 120 ≤ 39 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let (i : Fin 5) (φ : OrderEightParent i →* Aut) : Finite (Fifteen ⋊[φ] (OrderEightParent i)) :=
    Finite.of_equiv (Fifteen × OrderEightParent i) SemidirectProduct.equivProd.symm
  choose rep hrep using exists_order_eight_fifteen_action_reps
  let M := Σ i : Fin 5, Fin (actionCount i)
  let model (m : M) := FiniteGrp.of (Fifteen ⋊[rep m.1 m.2] (OrderEightParent m.1))
  have hcover : classesWith HasNormalFifteen 120 ⊆ Set.range (cls ∘ model) := by
    rintro _ ⟨G, ⟨hG, N, hNormal, hN⟩, rfl⟩
    let : N.Normal := hNormal
    let : IsCyclic N := isCyclic_of_card_fifteen hN
    let P : Sylow 2 G := Classical.choice inferInstance
    have hP : Nat.card P = 8 :=
      (sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 15) hG (by decide)).1
    have hc : N.IsComplement' (P : Subgroup G) :=
      Subgroup.isComplement'_of_coprime (by rw [hN, hP, hG]) (by rw [hN, hP]; decide)
    let eN : N ≃* Fifteen := mulEquivOfCyclicCardEq (hN.trans card_fifteen.symm)
    obtain ⟨i, ⟨eP⟩⟩ := order_eight_encoded_models P hP
    let hle : (P : Subgroup G) ≤ Subgroup.normalizer (N : Set G) := N.normalizer_eq_top ▸ le_top
    let action : OrderEightParent i →* Aut :=
      (MulAut.congr eN).toMonoidHom.comp ((N.normalizerMonoidHom.comp
        (Subgroup.inclusion hle)).comp eP.symm.toMonoidHom)
    have hf : G ≃* Fifteen ⋊[action] (OrderEightParent i) :=
      (SemidirectProduct.mulEquivSubgroup hc).symm.trans (SemidirectProduct.congr' eN eP)
    obtain ⟨r, u, hu⟩ := hrep i action
    have he : Fifteen ⋊[action] (OrderEightParent i) ≃* Fifteen ⋊[rep i r] (OrderEightParent i) :=
      SemidirectProduct.congr (MulEquiv.refl _) u (fun x => by ext z; rw [hu]; rfl)
    exact ⟨⟨i, r⟩, (cls_eq_iff _ G).2 ⟨(hf.trans he).symm⟩⟩
  have hcard : Nat.card M = 39 := by
    rw [Nat.card_sigma]
    simp only [Nat.card_fin, Fin.sum_univ_succ, actionCount]
    decide
  calc
    _ ≤ (Set.range (cls ∘ model)).ncard := Set.ncard_le_ncard hcover (Set.finite_range _)
    _ ≤ Nat.card M := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = 39 := hcard

/-- info: 'Erdos1160.normal_fifteen_one_twenty_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normal_fifteen_one_twenty_classes_le

end Erdos1160
