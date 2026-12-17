module

public import Erdos1160.BinaryAlternatingBasis
public import Erdos1160.CentralSquareGroupCount

@[expose] public section

open CategoryTheory Subgroup
open scoped commutatorElement

namespace Erdos1160

/-- The central kernel model for a first exponent-two layer of order `2 ^ t`
with a subgroup of squares of order two. -/
abbrev CentralSquareOneModel (t : ℕ) :=
  Multiplicative (ZMod 4) × Multiplicative (Fin (t - 2) → ZMod 2)

variable {G : Type*} [Group G]

/-- The square as an element of the first exponent-two layer. -/
def exponentTwoSquareInLayer (g : G) : exponentTwoLayer (⊤ : Subgroup G) :=
  ⟨g ^ 2, square_mem_exponentTwoLayer (mem_top _)⟩

/-- The commutator as an element of the first exponent-two layer. -/
def exponentTwoCommutatorInLayer (g h : G) : exponentTwoLayer (⊤ : Subgroup G) :=
  ⟨⁅g, h⁆, mem_sup_left (commutator_mem_commutator (mem_top _) (mem_top _))⟩

/-- Generating lifts whose cyclic-order-four coefficients are normalized. -/
structure CentralSquareOnePresentation (d t : ℕ) (G : FiniteGrp.{0}) where
  isTwoGroup : IsPGroup 2 G
  rank_eq : Group.rank G = d
  layer_central : exponentTwoLayer (⊤ : Subgroup G) ≤ center G
  layer_equiv : exponentTwoLayer (⊤ : Subgroup G) ≃* CentralSquareOneModel t
  generators : Fin d → G
  generates : closure (Set.range generators) = ⊤
  pairRank : Fin (d + 1)
  square_low (i : Fin d) : (layer_equiv (exponentTwoSquareInLayer (generators i))).1.toAdd.val < 2
  commutator_first (i : CentralSquarePair d) :
    (layer_equiv (exponentTwoCommutatorInLayer (generators i.1.1) (generators i.1.2))).1.toAdd =
      ((2 * (binaryAlternatingEntry pairRank.val i.1.1.val i.1.2.val).val : ℕ) : ZMod 4)

private abbrev CentralSquareOneCode (d t : ℕ) :=
  Fin (d + 1) × (Fin d → Fin 2 × Multiplicative (Fin (t - 2) → ZMod 2)) ×
    (CentralSquarePair d → Multiplicative (Fin (t - 2) → ZMod 2))

namespace CentralSquareOnePresentation

variable {d t : ℕ} {G H : FiniteGrp.{0}}

private def lift (p : CentralSquareOnePresentation d t G) : FreeGroup (Fin d) →* G :=
  FreeGroup.lift p.generators

private theorem lift_surjective (p : CentralSquareOnePresentation d t G) : Function.Surjective p.lift :=
  FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr p.generates

private theorem layer_map (p : CentralSquareOnePresentation d t G) :
    (FreeExponentTwoLayer d).map p.lift = exponentTwoLayer ⊤ := by
  change (exponentTwoLayer (⊤ : Subgroup (FreeGroup (Fin d)))).map p.lift = _
  rw [exponentTwoLayer_map _ _ p.lift_surjective,
    map_top_of_surjective p.lift p.lift_surjective]

private theorem kernel_le (p : CentralSquareOnePresentation d t G) :
    p.lift.ker ≤ FreeExponentTwoLayer d := by
  let K := exponentTwoLayer (⊤ : Subgroup G)
  have hKindex : K.index = 2 ^ d :=
    (index_exponentTwoLayer_top_of_isPGroup p.isTwoGroup).trans (congrArg (2 ^ ·) p.rank_eq)
  have hindex : (K.comap p.lift).index = 2 ^ d :=
    (index_comap_of_surjective K p.lift_surjective).trans hKindex
  let _ : (K.comap p.lift).FiniteIndex := ⟨hindex ▸ (Nat.two_pow_pos d).ne'⟩
  have heq : FreeExponentTwoLayer d = K.comap p.lift :=
    eq_of_index_dvd_index (map_le_iff_le_comap.mp p.layer_map.le)
      (by rw [exponentTwoLayer_freeGroup_index d, hindex])
  rw [heq]
  intro a ha
  change p.lift a ∈ K
  rw [MonoidHom.mem_ker.mp ha]
  exact K.one_mem

private def restrict (p : CentralSquareOnePresentation d t G) :
    FreeExponentTwoLayer d →* exponentTwoLayer (⊤ : Subgroup G) :=
  (p.lift.comp (FreeExponentTwoLayer d).subtype).codRestrict _ fun a =>
    p.layer_map ▸ mem_map_of_mem p.lift a.2

private def relMap (p : CentralSquareOnePresentation d t G) :
    FreeExponentTwoLayer d →* CentralSquareOneModel t :=
  p.layer_equiv.toMonoidHom.comp p.restrict

private theorem relMap_square (p : CentralSquareOnePresentation d t G) (i : Fin d) :
    p.relMap (freeExponentTwoSquare i) = p.layer_equiv (exponentTwoSquareInLayer (p.generators i)) := by
  apply congrArg p.layer_equiv
  apply Subtype.ext
  change p.lift ((FreeGroup.of i) ^ 2) = p.generators i ^ 2
  simp [lift]

private theorem relMap_commutator (p : CentralSquareOnePresentation d t G) (i : CentralSquarePair d) :
    p.relMap (freeExponentTwoCommutator i) =
      p.layer_equiv (exponentTwoCommutatorInLayer (p.generators i.1.1) (p.generators i.1.2)) := by
  apply congrArg p.layer_equiv
  apply Subtype.ext
  change p.lift ⁅FreeGroup.of i.1.1, FreeGroup.of i.1.2⁆ = ⁅p.generators i.1.1, p.generators i.1.2⁆
  simp [lift]

private theorem relMap_conj (p : CentralSquareOnePresentation d t G)
    (a : FreeGroup (Fin d)) (r : FreeExponentTwoLayer d) :
    p.relMap ⟨a * r * a⁻¹, (inferInstance : (FreeExponentTwoLayer d).Normal).conj_mem r r.2 a⟩ =
      p.relMap r := by
  apply congrArg p.layer_equiv
  apply Subtype.ext
  change p.lift (a * r * a⁻¹) = p.lift r
  have hc : Commute (p.lift a) (p.lift r) :=
    mem_center_iff.mp (p.layer_central (p.restrict r).property) _
  rw [map_mul, map_mul, map_inv, hc.eq, mul_inv_cancel_right]

private theorem relMap_eq_one_iff (p : CentralSquareOnePresentation d t G)
    (r : FreeExponentTwoLayer d) : p.relMap r = 1 ↔ (r : FreeGroup (Fin d)) ∈ p.lift.ker := by
  change p.layer_equiv (p.restrict r) = 1 ↔ p.lift r = 1
  rw [← map_one p.layer_equiv, p.layer_equiv.injective.eq_iff]
  exact Subtype.ext_iff

private def code (p : CentralSquareOnePresentation d t G) : CentralSquareOneCode d t :=
  ⟨p.pairRank, fun i =>
    let z := p.layer_equiv (exponentTwoSquareInLayer (p.generators i))
    (⟨z.1.toAdd.val, p.square_low i⟩, z.2),
    fun i => (p.layer_equiv (exponentTwoCommutatorInLayer (p.generators i.1.1) (p.generators i.1.2))).2⟩

private theorem mulEquiv_of_code_eq (p : CentralSquareOnePresentation d t G)
    (q : CentralSquareOnePresentation d t H) (h : p.code = q.code) : Nonempty (G ≃* H) := by
  have hr : p.pairRank = q.pairRank := congrArg Prod.fst h
  have hsq (i : Fin d) : p.relMap (freeExponentTwoSquare i) = q.relMap (freeExponentTwoSquare i) := by
    rw [p.relMap_square, q.relMap_square]
    apply Prod.ext
    · exact Multiplicative.toAdd.injective (ZMod.val_injective 4
        (congrArg (fun a : CentralSquareOneCode d t => ((a.2.1 i).1 : ℕ)) h))
    · exact congrArg (fun a : CentralSquareOneCode d t => (a.2.1 i).2) h
  have hcomm (i : CentralSquarePair d) :
      p.relMap (freeExponentTwoCommutator i) = q.relMap (freeExponentTwoCommutator i) := by
    rw [p.relMap_commutator, q.relMap_commutator]
    apply Prod.ext
    · apply Multiplicative.toAdd.injective
      rw [p.commutator_first i, q.commutator_first i, hr]
    · exact congrArg (fun a : CentralSquareOneCode d t => a.2.2 i) h
  have hrel := freeExponentTwoLayer_hom_ext p.relMap_conj q.relMap_conj hsq hcomm
  have hker : p.lift.ker = q.lift.ker := by
    ext x
    constructor
    · intro hx
      let a : FreeExponentTwoLayer d := ⟨x, p.kernel_le hx⟩
      exact (q.relMap_eq_one_iff a).mp
        ((DFunLike.congr_fun hrel a).symm.trans ((p.relMap_eq_one_iff a).mpr hx))
    · intro hx
      let a : FreeExponentTwoLayer d := ⟨x, q.kernel_le hx⟩
      exact (p.relMap_eq_one_iff a).mp
        ((DFunLike.congr_fun hrel a).trans ((q.relMap_eq_one_iff a).mpr hx))
  exact ⟨(QuotientGroup.quotientKerEquivOfSurjective p.lift p.lift_surjective).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hker).trans
      (QuotientGroup.quotientKerEquivOfSurjective q.lift q.lift_surjective))⟩

end CentralSquareOnePresentation

private theorem card_centralSquareOneCode_le (d t : ℕ) :
    Nat.card (CentralSquareOneCode d t) ≤ (d + 1) * 2 ^ (d + (d + 1).choose 2 * (t - 2)) := by
  change Nat.card (Fin (d + 1) × (Fin d → Fin 2 × Multiplicative (Fin (t - 2) → ZMod 2)) ×
      (CentralSquarePair d → Multiplicative (Fin (t - 2) → ZMod 2))) ≤ _
  have hV : Nat.card (Multiplicative (Fin (t - 2) → ZMod 2)) = 2 ^ (t - 2) := by
    change Nat.card (Fin (t - 2) → ZMod 2) = _
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin, hV]
  apply Nat.mul_le_mul_left
  rw [← pow_succ', ← pow_mul, ← pow_mul, ← pow_add, Nat.choose_succ_succ' d 1, Nat.choose_one_right]
  apply Nat.pow_le_pow_right (by decide)
  have H := Nat.mul_le_mul_left (t - 2) (card_centralSquarePair_le d)
  simp only [Nat.add_mul, Nat.one_mul]
  nlinarith only [H]

/-- Normalized C4 coefficients reduce the class count to the remaining binary
coefficients, one bit per generator square and the number of symplectic pairs. -/
theorem rank_centralSquares_thirdLayerTwo_classes_le_of_normalized (d t : ℕ)
    (hp : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ (d + t) → Group.rank G = d →
      HasCentralSquaresOfThirdLayerOrder 1 G → Nonempty (CentralSquareOnePresentation d t G)) :
    gWith (fun G => Group.rank G = d ∧ HasCentralSquaresOfThirdLayerOrder 1 G) (2 ^ (d + t)) ≤
      (d + 1) * 2 ^ (d + (d + 1).choose 2 * (t - 2)) := by
  classical
  let C := classesWith (fun G => Group.rank G = d ∧ HasCentralSquaresOfThirdLayerOrder 1 G) (2 ^ (d + t))
  let group (x : C) := x.property.choose
  have hgroup (x : C) := x.property.choose_spec
  let presentation (x : C) := Classical.choice
    (hp (group x) (hgroup x).1.1 (hgroup x).1.2.1 (hgroup x).1.2.2)
  let code (x : C) := (presentation x).code
  have hi : Function.Injective code := by
    intro x y h
    apply Subtype.ext
    have he := (presentation x).mulEquiv_of_code_eq (presentation y) h
    exact (hgroup x).2.symm.trans (((cls_eq_iff _ _).mpr he).trans (hgroup y).2)
  have hc : Nat.card C ≤ Nat.card (CentralSquareOneCode d t) := Nat.card_le_card_of_injective code hi
  rw [Nat.card_coe_set_eq] at hc
  exact hc.trans (card_centralSquareOneCode_le d t)

end Erdos1160

/-- info: 'Erdos1160.rank_centralSquares_thirdLayerTwo_classes_le_of_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_centralSquares_thirdLayerTwo_classes_le_of_normalized
