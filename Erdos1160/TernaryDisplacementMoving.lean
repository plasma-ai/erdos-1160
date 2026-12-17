module

public import Erdos1160.TernaryDisplacementFrattini
public import Erdos1160.BinaryTernaryInverterBounds
public import Erdos1160.FrattiniAutomorphism
import all Erdos1160.BinaryTernaryInverterSplit

/-! # The Frattini quotient of the displacement subgroup is the moving space -/

@[expose] public section

namespace Erdos1160

open Subgroup

variable {G V : Type*} [Group G] [AddCommGroup V] [Module (ZMod 2) V]

/-- The ambient Frattini quotient identifies the displacement subgroup modulo its
Frattini subgroup with the moving space of the induced binary rotation. -/
theorem displacementSubgroup_quotient_moving [Finite G] (hG : IsPGroup 2 G)
    (a : MulAut G) (ha3 : a ^ 3 = 1) (ha : ∀ x ∈ frattini G, a x = x)
    (e : G ⧸ frattini G ≃* Multiplicative V) :
    Nonempty ((displacementSubgroup a ⧸ frattini (displacementSubgroup a)) ≃*
      Multiplicative (ternaryMoving
        (binaryMulAutLinearEquiv V (MulAut.congr e (frattiniQuotientMulAut G a))))) := by
  let D := displacementSubgroup a
  let β := frattiniQuotientMulAut G a
  let α := binaryMulAutLinearEquiv V (MulAut.congr e β)
  let W := ternaryMoving α
  let q := e.toMonoidHom.comp (QuotientGroup.mk' (frattini G))
  have hβ3 : β ^ 3 = 1 := by
    rw [← map_pow, ha3, map_one]
  have hα3 : α ^ 3 = 1 := by
    dsimp only [α]
    rw [← map_pow, ← map_pow, hβ3, map_one, map_one]
  have hq (x : G) : (q (a x)).toAdd = α (q x).toAdd := by
    change (e (β (QuotientGroup.mk x))).toAdd =
      (e (β (e.symm (e (QuotientGroup.mk x))))).toAdd
    rw [e.symm_apply_apply]
  have hdiff (x : G) : (q (x⁻¹ * a x)).toAdd = α (q x).toAdd - (q x).toAdd := by
    rw [map_mul, map_inv]
    change -(q x).toAdd + (q (a x)).toAdd = _
    rw [hq, sub_eq_add_neg, add_comm]
  let t := (ternaryTrace α).toAddMonoidHom.toMultiplicative.comp q
  have ht : D ≤ t.ker := by
    refine (closure_le _).mpr ?_
    rintro _ ⟨x, rfl⟩
    change ternaryTrace α (q (x⁻¹ * a x)).toAdd = 0
    rw [hdiff, map_sub, ternary_trace_rotation α hα3, sub_self]
  let f : D →* Multiplicative W :=
    { toFun := fun x => Multiplicative.ofAdd ⟨(q x).toAdd, ht x.property⟩
      map_one' := Subtype.ext (congrArg Multiplicative.toAdd (map_one q))
      map_mul' := fun x y => Subtype.ext (congrArg Multiplicative.toAdd (map_mul q (x : G) (y : G))) }
  have hf : Function.Surjective f := by
    intro w
    let v : W := w.toAdd
    have hqsurj : Function.Surjective q :=
      e.surjective.comp (QuotientGroup.mk'_surjective (frattini G))
    obtain ⟨x, hx⟩ := hqsurj (Multiplicative.ofAdd (α v))
    have hv : (v : V) + α v + α (α v) = 0 := v.property
    have hsum : (v : V) + α v = α (α v) :=
      (eq_neg_of_add_eq_zero_left hv).trans (eq_neg_of_add_eq_zero_left (binary_add_self _)).symm
    refine ⟨⟨x⁻¹ * a x, subset_closure ⟨x, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    change (q (x⁻¹ * a x)).toAdd = (v : V)
    rw [hdiff, hx]
    exact sub_eq_iff_eq_add.mpr hsum.symm
  have hk : frattini D = f.ker := by
    rw [← displacementSubgroup_ambient_frattini_eq_frattini hG a ha3 ha]
    ext x
    constructor
    · intro hx
      have he : q x = 1 := by
        change e (QuotientGroup.mk (x : G)) = 1
        exact (congrArg e ((QuotientGroup.eq_one_iff (N := frattini G) (x : G)).mpr hx)).trans
          (map_one e)
      exact Subtype.ext (congrArg Multiplicative.toAdd he)
    · intro hx
      have he : q x = 1 := congrArg (fun v : Multiplicative W =>
        Multiplicative.ofAdd (v.toAdd : V)) (MonoidHom.mem_ker.mp hx)
      exact (QuotientGroup.eq_one_iff (N := frattini G) (x : G)).mp
        (e.injective (he.trans (map_one e).symm))
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hk).trans (QuotientGroup.quotientKerEquivOfSurjective f hf)⟩

/-- The displacement subgroup has generator rank equal to the ambient moving dimension
and order equal to its Frattini order times two to that dimension. -/
theorem displacementSubgroup_rank_card [Finite G] [Finite V] (hG : IsPGroup 2 G)
    (a : MulAut G) (ha3 : a ^ 3 = 1) (ha : ∀ x ∈ frattini G, a x = x)
    (e : G ⧸ frattini G ≃* Multiplicative V) :
    let W := ternaryMoving (binaryMulAutLinearEquiv V (MulAut.congr e (frattiniQuotientMulAut G a)))
    Group.rank (displacementSubgroup a) = Module.finrank (ZMod 2) W ∧
      Nat.card (displacementSubgroup a) =
        Nat.card (frattini (displacementSubgroup a)) * 2 ^ Module.finrank (ZMod 2) W := by
  dsimp only
  obtain ⟨c⟩ := displacementSubgroup_quotient_moving hG a ha3 ha e
  have hcard := Nat.card_congr c.toEquiv
  rw [card_frattini_quotient_two_pow_rank (hG.to_subgroup (displacementSubgroup a))] at hcard
  change _ = Nat.card (ternaryMoving _) at hcard
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod] at hcard
  have hr := Nat.pow_right_injective Nat.prime_two.one_lt hcard
  refine ⟨hr, ?_⟩
  rw [← hr, ← card_frattini_quotient_two_pow_rank (hG.to_subgroup (displacementSubgroup a)),
    ← index_eq_card, card_mul_index]

end Erdos1160

/-- info: 'Erdos1160.displacementSubgroup_quotient_moving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.displacementSubgroup_quotient_moving

/-- info: 'Erdos1160.displacementSubgroup_rank_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.displacementSubgroup_rank_card
