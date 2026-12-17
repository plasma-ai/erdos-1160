module

public import Erdos1160.Order20160Mixed
public import Erdos1160.Order20160Roots

/-! # Sylow counts under the small-subgroup hypothesis at order 20160 -/

@[expose] public section

namespace Erdos1160.Order20160

set_option maxHeartbeats 3600000

theorem three_exact (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 20160)
    (h : ∀ H : Subgroup G, H ≠ ⊤ → Nat.card H ≤ 360) :
    Nat.card (Sylow 3 G) = 280 := by
  rcases three_count G hG h with ht | ht
  · exact ht
  exfalso
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fintype G := Fintype.ofFinite G
  let A : Set G := {y | y ^ 17920 ≠ 1}
  let B : Set G := {y | orderOf y = 5}
  let C : Set G := {y | orderOf y = 7}
  have ha : 8960 ≤ A.ncard := three_bound hG ht
  have hb : 8064 ≤ B.ncard := by
    have hp (P : Sylow 5 G) : Nat.card P = 5 := by
      rw [P.card_eq_multiplicity, hG]
      decide +kernel
    have he := sylow_card_mul_pred_le_card_orderOf hp
    rw [many_fives G hG h ht] at he
    exact he
  have hc : 5760 ≤ C.ncard := by
    have hp (P : Sylow 7 G) : Nat.card P = 7 := by
      rw [P.card_eq_multiplicity, hG]
      decide +kernel
    have he := sylow_card_mul_pred_le_card_orderOf hp
    rw [seven_count G hG h] at he
    exact he
  have hab : Disjoint A B := Set.disjoint_left.mpr fun y hy hy' =>
    hy (orderOf_dvd_iff_pow_eq_one.mp (show orderOf y ∣ 17920 by
      rw [show orderOf y = 5 from hy']; decide))
  have habc : Disjoint (A ∪ B) C := by
    apply Set.disjoint_left.mpr
    intro y hy hy'
    change orderOf y = 7 at hy'
    rcases hy with hy | hy
    · exact hy (orderOf_dvd_iff_pow_eq_one.mp (by rw [hy']; decide))
    · change orderOf y = 5 at hy
      omega
  have he := Set.ncard_le_card ((A ∪ B) ∪ C)
  rw [Set.ncard_union_eq habc, Set.ncard_union_eq hab, hG] at he
  omega

theorem sylow_counts (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 20160)
    (h : ∀ H : Subgroup G, H ≠ ⊤ → Nat.card H ≤ 360) :
    (Nat.card (Sylow 2 G) = 105 ∨ Nat.card (Sylow 2 G) = 315) ∧
    Nat.card (Sylow 3 G) = 280 ∧
    (Nat.card (Sylow 5 G) = 336 ∨ Nat.card (Sylow 5 G) = 2016) ∧
    Nat.card (Sylow 7 G) = 960 :=
  ⟨two_count G hG h, three_exact G hG h, five_count G hG h, seven_count G hG h⟩

end Erdos1160.Order20160

/-- info: 'Erdos1160.Order20160.sylow_counts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order20160.sylow_counts
