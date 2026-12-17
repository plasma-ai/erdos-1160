module

public import Erdos1160.Order20160LineOrbit

import Mathlib.GroupTheory.GroupAction.Quotient
import all Erdos1160.Order7200LineFlags
import all Erdos1160.PrimeSquareLineMultiplicity

/-! # Four lines through each Sylow three-subgroup -/

@[expose] public section

open Subgroup MulAction Finset
open Erdos1160.SeedThirteen.Order7200 Erdos1160.PrimeSquareLineGraph

namespace Erdos1160.Order20160

local instance threeLine : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

attribute [local instance] subgroupConj

set_option maxHeartbeats 3600000

theorem no_four_lines {G : Type} [Group G] [Finite G] {L : Subgroup G}
    (hG : ∀ Q : Sylow 3 G, Nat.card Q = 3 ^ 2) (hL : Nat.card L = 3)
    (P : Sylow 3 G) (hLP : L ≤ P.toSubgroup)
    (hd : Nat.card (Lines L) = 70) (hr : Nat.card (Sylow 3 (normalizer (L : Set G))) = 4)
    (ht : Nat.card (Sylow 3 G) = 70) : False := by
  classical
  obtain ⟨k, _, hf, hcover, _⟩ := line_orbit hG hL P hLP hd hr
  rw [ht] at hf
  have hk : k = 4 := by omega
  let : Fintype P := Fintype.ofFinite P
  let : ∀ z : P, Fintype (fixedBy (Sylow 3 G) z) := fun _ => Fintype.ofFinite _
  let := Fintype.ofFinite (orbitRel.Quotient P (Sylow 3 G))
  let A := (univ : Finset P).erase 1
  have hs (z : P) (S : Sylow 3 G) : S ∈ fixedBy (Sylow 3 G) z ↔ (z : G) ∈ S := by
    change (z.val • S = S) ↔ _
    rw [Sylow.smul_eq_iff_mem_normalizer]
    constructor
    · intro h
      have hm : (z : G) ∈ P.toSubgroup ⊓ normalizer (S : Set G) := ⟨z.property, h⟩
      rw [P.isPGroup'.inf_normalizer_sylow S] at hm
      exact hm.2
    · exact fun h => S.le_normalizer h
  let f (z : P) := Fintype.card (fixedBy (Sylow 3 G) z)
  have hfour (z : P) (hz : z ∈ A) : f z = 4 := by
    have hz' : (z : G) ≠ 1 := fun he => (mem_erase.mp hz).1 (Subtype.ext he)
    let x : Lines L := ⟨zpowers (z : G), hcover hk z.val z.property hz'⟩
    have heq (S : Sylow 3 G) : S ∈ fixedBy (Sylow 3 G) z ↔ lineMem L x S :=
      (hs z S).trans zpowers_le.symm
    exact Fintype.card_eq_nat_card.trans ((Nat.card_congr (Equiv.subtypeEquivRight heq)).trans
      (row_card P hLP hG hr x))
  have hone : f 1 = Nat.card (Sylow 3 G) := by
    change Fintype.card (fixedBy (Sylow 3 G) (1 : P)) = Nat.card (Sylow 3 G)
    rw [Fintype.card_eq_nat_card, fixedBy_one_eq_univ, Nat.card_coe_set_eq, Set.ncard_univ]
  have hcardP : Fintype.card P = 9 := Fintype.card_eq_nat_card.trans (hG P)
  have hcardA : A.card = 8 := by
    rw [Finset.card_erase_of_mem (mem_univ (1 : P)), card_univ, Fintype.card_eq_nat_card]
    exact congrArg (· - 1) (hG P)
  have hsum := sum_card_fixedBy_eq_card_orbits_mul_card_group (G := P) (X := Sylow 3 G)
  have heq : (∑ z ∈ A, f z) + f 1 = ∑ z : P, f z := sum_erase_add univ f (mem_univ (1 : P))
  have hnum := heq.trans hsum
  rw [sum_congr rfl hfour, sum_const, smul_eq_mul, hcardA, hone, ht, hcardP] at hnum
  omega

end Erdos1160.Order20160
