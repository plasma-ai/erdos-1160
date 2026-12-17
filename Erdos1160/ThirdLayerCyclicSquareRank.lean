module

public import Erdos1160.ThirdLayerCyclicSquareFibers
public import Erdos1160.RankTwoGroup

@[expose] public section

set_option autoImplicit false

open Subgroup

namespace Erdos1160

variable {G : Type*} [Group G]

local notation "R" => exponentTwoLayer (⊤ : Subgroup G)
local notation "K" => exponentTwoLayer R

/-- In the abelian second layer with central cyclic third layer of order at
least four, its elementary quotient is its quotient by the third layer. -/
theorem secondLayer_exponentTwoLayer_top_eq_cyclic_thirdLayer [Finite G] [IsCyclic K] {s : ℕ}
    (hcent : K ≤ center G) (hs : Nat.card K = 2 ^ s) (hs₂ : 2 ≤ s) :
    exponentTwoLayer (⊤ : Subgroup R) = (K).subgroupOf R := by
  apply le_antisymm
  · rw [← QuotientGroup.ker_mk' ((K).subgroupOf R)]
    let q := QuotientGroup.mk' ((K).subgroupOf R)
    apply exponentTwoLayer_top_le_ker q
    · intro a b
      have h : Commute a b :=
        Subtype.ext (commute_of_central_nextLayer_of_le_exponentTwoLayer hcent le_rfl a b).eq
      exact h.map q
    · intro a
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff (a ^ 2)).mpr (square_mem_exponentTwoLayer a.property)
  · intro u hu
    obtain ⟨v, hv⟩ := centralThirdLayerSquareHom_surjective_of_cyclic hcent hs hs₂ ⟨u, hu⟩
    have he : v ^ 2 = u := Subtype.ext (congrArg (fun a : K => (a : G)) hv)
    rw [← he]
    exact square_mem_exponentTwoLayer (mem_top v)

/-- The second layer needs exactly as many generators as the dimension of
its quotient by the central cyclic third layer. -/
theorem rank_secondLayer_eq_of_cyclic_thirdLayer [Finite G] [IsCyclic K] {k s : ℕ}
    (hcent : K ≤ center G) (hs : Nat.card K = 2 ^ s) (hs₂ : 2 ≤ s)
    (hR : Nat.card R = 2 ^ (k + s)) :
    Group.rank R = k := by
  have hidx := index_exponentTwoLayer_top_of_isPGroup (IsPGroup.of_card hR)
  rw [secondLayer_exponentTwoLayer_top_eq_cyclic_thirdLayer hcent hs hs₂] at hidx
  have hcard : Nat.card ((K).subgroupOf R) = Nat.card K :=
    Nat.card_congr (subgroupOfEquivOfLe (exponentTwoLayer_le R)).toEquiv
  have h := ((K).subgroupOf R).card_mul_index
  rw [hcard, hs, hidx, hR, Nat.add_comm k s, pow_add] at h
  exact (Nat.pow_right_injective (by decide : 1 < (2 : ℕ)))
    (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos s) h)

end Erdos1160

/-- info: 'Erdos1160.rank_secondLayer_eq_of_cyclic_thirdLayer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_secondLayer_eq_of_cyclic_thirdLayer
