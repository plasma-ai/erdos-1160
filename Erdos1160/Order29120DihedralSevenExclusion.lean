module

public import Erdos1160.Order29120DihedralSevenCentralizer
public import Erdos1160.Order29120IndexThirteen

@[expose] public section

open Subgroup

namespace Erdos1160.SeedFifteen

/-- A shared binary subgroup of order 32 cannot have normalizer of order 448
and dihedral quotient of order fourteen in a simple group of order 29120. -/
theorem false_of_order29120_dihedral_seven {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 29120)
    (h7 : ∀ P : Sylow 7 G, Nat.card (centralizer (P : Set G)) = 7 ∨
      Nat.card (centralizer (P : Set G)) = 56)
    (h13 : ∀ P : Sylow 13 G, Nat.card (centralizer (P : Set G)) = 13)
    (R : Subgroup G) (hR : Nat.card R = 32)
    (hH : Nat.card (normalizer (R : Set G)) = 448)
    (hd : Nonempty (((normalizer (R : Set G)) ⧸ (R.subgroupOf (normalizer (R : Set G)))) ≃*
      DihedralGroup 7)) : False := by
  obtain ⟨z,_,hz⟩ := order29120_involution_centralizer_of_dihedral_seven hG h7 h13 R hR hH hd
  let C := centralizer ({z} : Set G)
  have hh := C.card_mul_index
  change Nat.card C = 2240 at hz
  rw [hz,hG] at hh
  exact order29120_index_ne_thirteen hG C (by omega)

end Erdos1160.SeedFifteen

/-- info: 'Erdos1160.SeedFifteen.false_of_order29120_dihedral_seven' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFifteen.false_of_order29120_dihedral_seven
