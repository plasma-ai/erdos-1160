module

public import Erdos1160.OddPartThreeSplitCount
import Erdos1160.EightAutomorphismOrder
import Erdos1160.OrderEight
import Erdos1160.OrderOneHundredEightActions
import Erdos1160.OrderTwentySeven
import Erdos1160.TernaryFrattiniRank
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# Order 216 with a normal Sylow two subgroup

The normal subgroup of order eight has a complement of order twenty-seven.
Conjugate its action into a Sylow three subgroup of the automorphism group.
An action is then specified by at most three images in a group of order at most three.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160

private theorem card_hom_le_card_pow_rank {G H : Type*} [Group G] [Finite G] [Group H]
    [Finite H] : Nat.card (G →* H) ≤ Nat.card H ^ Group.rank G := by
  classical
  obtain ⟨s, hs, hgen⟩ := Group.rank_spec G
  let encode (f : G →* H) (x : s) := f x
  have hinj : Function.Injective encode := by
    intro f g h
    exact MonoidHom.eq_of_eqOn_dense hgen (fun x hx => congrFun h ⟨x, hx⟩)
  simpa only [Nat.card_fun, Nat.card_eq_fintype_card (α := ↥s), Fintype.card_coe, hs]
    using Nat.card_le_card_of_injective encode hinj

private theorem rank_order_twenty_seven_le_three {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 27) : Group.rank G ≤ 3 := by
  obtain ⟨e⟩ := frattini_ternary_coordinates_rank (IsPGroup.of_card (n := 3) hG)
  exact (order_twenty_seven_frattini_dimension hG e).1

/-- At most 675 isomorphism classes of groups of order 216 have a normal Sylow two subgroup. -/
theorem g_two_hundred_sixteen_normal_sylow_two_le : gWith HasNormalSylowTwo 216 ≤ 675 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let X := cls '' {G : FiniteGrp.{0} | Nat.card G = 8}
  let Y := cls '' {G : FiniteGrp.{0} | Nat.card G = 27}
  let : Fintype X := (classes_finite 8).fintype
  let : Fintype Y := (classes_finite 27).fintype
  let P (x : X) : FiniteGrp.{0} := x.property.choose
  let Q (y : Y) : FiniteGrp.{0} := y.property.choose
  have hP (x : X) : Nat.card (P x) = 8 := x.property.choose_spec.1
  have hQ (y : Y) : Nat.card (Q y) = 27 := y.property.choose_spec.1
  have hclsP (x : X) : cls (P x) = x.val := x.property.choose_spec.2
  have hclsQ (y : Y) : cls (Q y) = y.val := y.property.choose_spec.2
  let (x : X) : Finite (MulAut (P x)) := Finite.of_injective
    (fun a : MulAut (P x) => (a : P x → P x)) DFunLike.coe_injective
  let S (x : X) : Sylow 3 (MulAut (P x)) := Classical.choice inferInstance
  let A (z : X × Y) := Q z.2 →* S z.1
  let (z : X × Y) : Finite (A z) := Finite.of_injective
    (fun f : A z => (f : Q z.2 → S z.1)) DFunLike.coe_injective
  let (z : X × Y) (φ : Q z.2 →* MulAut (P z.1)) : Finite (P z.1 ⋊[φ] Q z.2) :=
    Finite.of_equiv (P z.1 × Q z.2) SemidirectProduct.equivProd.symm
  let F (s : Σ z : X × Y, A z) :=
    cls (FiniteGrp.of (P s.1.1 ⋊[(S s.1.1).toSubgroup.subtype.comp s.2] Q s.1.2))
  have hcover : classesWith HasNormalSylowTwo 216 ⊆ Set.range F := by
    rintro _ ⟨G, ⟨hG, P₀, hP₀⟩, rfl⟩
    let : (P₀ : Subgroup G).Normal := hP₀
    obtain ⟨hcard, hindex⟩ := sylow_card_index_of_card_eq_prime_pow_mul P₀
      (a := 3) (k := 27) hG (by decide)
    have hcop : Nat.Coprime (Nat.card P₀) P₀.index := by rw [hcard, hindex]; decide
    obtain ⟨Q₀, hQ₀⟩ := Subgroup.exists_right_complement'_of_coprime hcop
    have hcQ₀ : Nat.card Q₀ = 27 := hQ₀.symm.index_eq_card.symm.trans hindex
    let P' := FiniteGrp.of P₀
    let Q' := FiniteGrp.of Q₀
    let x : X := ⟨cls P', P', hcard, rfl⟩
    let y : Y := ⟨cls Q', Q', hcQ₀, rfl⟩
    obtain ⟨u⟩ := (cls_eq_iff P' (P x)).mp (hclsP x).symm
    obtain ⟨v⟩ := (cls_eq_iff Q' (Q y)).mp (hclsQ y).symm
    let K : Subgroup G := P₀
    let : K.Normal := hP₀
    let φ₀ : Q₀ →* MulAut K :=
      K.normalizerMonoidHom.comp (Subgroup.inclusion (K.normalizer_eq_top ▸ le_top))
    let φ := (MulAut.congr u).toMonoidHom.comp (φ₀.comp v.symm.toMonoidHom)
    let e := (SemidirectProduct.mulEquivSubgroup hQ₀).symm.trans
      (SemidirectProduct.congr' (φ₁ := φ₀) u v)
    obtain ⟨ψ, ⟨t⟩⟩ := semidirect_has_sylow_action
      (IsPGroup.of_card (n := 3) (hQ y)) (S x) φ
    exact ⟨⟨(x, y), ψ⟩, (cls_eq_iff _ _).2 ⟨(e.trans t).symm⟩⟩
  have hx : Fintype.card X = g 8 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    rfl
  have hy : Fintype.card Y = g 27 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    rfl
  have hA (z : X × Y) : Nat.card (A z) ≤ 27 := by
    have hS := card_three_automorphism_group_order_eight (A := S z.1) (S z.1).isPGroup' (hP z.1)
    have hr := rank_order_twenty_seven_le_three (hQ z.2)
    exact card_hom_le_card_pow_rank.trans ((Nat.pow_le_pow_left hS _).trans
      (Nat.pow_le_pow_right (by decide : 0 < 3) hr))
  calc
    _ ≤ (Set.range F).ncard := Set.ncard_le_ncard hcover (Set.finite_range F)
    _ ≤ Nat.card (Σ z : X × Y, A z) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = ∑ z : X × Y, Nat.card (A z) := Nat.card_sigma
    _ ≤ ∑ _ : X × Y, 27 := Finset.sum_le_sum fun z _ => hA z
    _ = g 8 * g 27 * 27 := by simp [hx, hy, Nat.mul_comm]
    _ ≤ 675 := Nat.mul_le_mul_right 27 (Nat.mul_le_mul g_eight_le_five g_twenty_seven_le_five)

/-- info: 'Erdos1160.g_two_hundred_sixteen_normal_sylow_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_two_hundred_sixteen_normal_sylow_two_le

end Erdos1160
