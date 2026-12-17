module

public import Erdos1160.FixedFreeCubeOrderSixteen
public import Erdos1160.FrattiniCoordinates
public import Erdos1160.HigmanClassTwo
public import Erdos1160.OrderFourFixedFree

import all Erdos1160.FrattiniCoordinates

/-!
# The rank-six Frattini subgroup under a fixed-point-free rotation

The Frattini subgroup has order four. Its intersection with the center is
nontrivial by nilpotence and has cardinality one modulo three by rotation
invariance. This makes the Frattini subgroup central.
-/

@[expose] public section

open Subgroup

namespace Erdos1160

/-- A normal invariant subgroup of order four in a finite nilpotent group
with a fixed-point-free cubic automorphism is central. -/
theorem le_center_of_card_four_fixed_free_cube {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] (N : Subgroup G) [N.Normal] (hN : Nat.card N = 4)
    (a : MulAut G) (ha : a ^ 3 = 1) (hfree : ∀ x : G, a x = x → x = 1)
    (hstable : ∀ x ∈ N, a x ∈ N) : N ≤ center G := by
  let C := N ⊓ center G
  have hNne : N ≠ ⊥ := by
    intro h
    have := N.eq_bot_iff_card.mp h
    omega
  have hCne : C ≠ ⊥ := Group.IsNilpotent.inf_center_ne_bot_of_normal hNne
  have hCstable (x : G) (hx : x ∈ C) : a x ∈ C :=
    ⟨hstable x hx.1,
      (characteristic_iff_le_comap.mp (inferInstance : (center G).Characteristic) a) hx.2⟩
  have hmod := card_modEq_one_of_fixed_free_cube_of_stable a ha hfree C hCstable
  have hlow := C.one_lt_card_iff_ne_bot.mpr hCne
  have hhi := Nat.card_le_card_of_injective (inclusion (show C ≤ N from inf_le_left))
    (inclusion_injective _)
  change Nat.card C % 3 = 1 at hmod
  have hCN : C = N := eq_of_le_of_card_ge inf_le_left (by omega)
  exact hCN ▸ (show C ≤ center G from inf_le_right)

/-- A rank-six group of order 256 has Frattini subgroup of order four. -/
theorem card_frattini_order256_rank_six {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 256) (hr : Group.rank G = 6) :
    Nat.card (frattini G) = 4 := by
  have hp := IsPGroup.of_card (p := 2) (n := 8) hG
  have h := (frattini G).card_eq_card_quotient_mul_card_subgroup
  rw [hG, card_frattini_quotient_two_pow_rank hp, hr] at h
  omega

/-- The Frattini subgroup of a rank-six kernel with fixed-point-free
rotation is central and isomorphic to the Klein four group. -/
theorem order256_rank_six_fixed_free_frattini {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 256) (hr : Group.rank G = 6)
    (a : MulAut G) (ha : a ^ 3 = 1) (hfree : ∀ x : G, a x = x → x = 1) :
    frattini G ≤ center G ∧ Nonempty (frattini G ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Group.IsNilpotent G := (IsPGroup.of_card (p := 2) (n := 8) hG).isNilpotent
  let F := frattini G
  let hc : F.Characteristic := inferInstance
  have hF := card_frattini_order256_rank_six hG hr
  have hmap : F.map a.toMonoidHom = F := characteristic_iff_map_eq.mp hc a
  let b : MulAut F := (a.subgroupMap F).trans (MulEquiv.subgroupCongr hmap)
  have hb (x : F) (hx : b x = x) : x = 1 :=
    Subtype.ext (hfree x (congrArg Subtype.val hx))
  exact ⟨le_center_of_card_four_fixed_free_cube F hF a ha hfree
    (fun _ hx => characteristic_iff_le_comap.mp hc a hx),
    nonempty_klein_four_of_fixed_free_mulAut hF b hb⟩

/-- The rank-six fixed-point-free kernels belong to the central-elementary
square family counted by the bounded-rank Higman estimate. -/
theorem order256_rank_six_fixed_free_hasCentralElementarySquares {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 256) (hr : Group.rank G = 6)
    (a : MulAut G) (ha : a ^ 3 = 1) (hfree : ∀ x : G, a x = x → x = 1) :
    Higman.HasCentralElementarySquares G := by
  obtain ⟨hC, ⟨e⟩⟩ := order256_rank_six_fixed_free_frattini hG hr a ha hfree
  have hp := IsPGroup.of_card (p := 2) (n := 8) hG
  have hle : closure (Set.range fun g : G => g ^ 2) ≤ frattini G := by
    apply (closure_le _).mpr
    rintro _ ⟨x, rfl⟩
    exact sq_mem_frattini_of_isPGroup_two hp x
  refine ⟨hle.trans hC, fun x => Subtype.ext ?_⟩
  let y : frattini G := ⟨x, hle x.property⟩
  have hy : y ^ 2 = 1 := by
    apply e.injective
    rw [map_pow, map_one, pow_two]
    apply Multiplicative.toAdd.injective
    exact (by decide +kernel : ∀ z : ZMod 2 × ZMod 2, z + z = 0) (e y).toAdd
  exact congrArg (fun z : frattini G => (z : G)) hy

end Erdos1160

/-- info: 'Erdos1160.order256_rank_six_fixed_free_hasCentralElementarySquares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order256_rank_six_fixed_free_hasCentralElementarySquares
