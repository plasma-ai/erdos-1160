module

public import Erdos1160.OrderSevenHundredFiftySixNormal
import Erdos1160.OrderSevenHundredFiftySixShared
import Erdos1160.OrderSevenHundredFiftySixSharedLines
import Erdos1160.OrderSevenHundredFiftySixSharedOrbit
import Erdos1160.OrderSevenHundredFiftySixTiCount

/-!
# Groups of order seven hundred fifty-six

In the putatively simple case, a shared order-three subgroup would force
at least 63 shared subgroups, each giving a distinct Sylow two subgroup.
There are at most 21 such Sylow subgroups. With trivial intersections,
the Sylow three and Sylow seven subgroups account for too many elements.
-/

@[expose] public section

namespace Erdos1160

/-- There is no simple group of order 756. -/
theorem order756_not_simple {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 756) :
    ¬ IsSimpleGroup G := by
  intro hs
  let : IsSimpleGroup G := hs
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let S := {R : Subgroup G | IsSharedOrderThreeLine756 R}
  have hdata (R : Subgroup G) (hR : IsSharedOrderThreeLine756 R) :
      Nat.card (Subgroup.centralizer (R : Set G)) = 36 ∧
        Nat.card (Sylow 3 (Subgroup.centralizer (R : Set G))) = 4 ∧
        Nat.card {P : Sylow 3 G // R ≤ (P : Subgroup G)} = 4 :=
    order756_shared_line_data hG R hR.1 hR.2
  have h21 : Nat.card S ≤ 21 :=
    order756_shared_three_subgroups_card_le hG
      (fun H hH => (by decide : 8 ≤ 9).trans (order756_simple_index_ge_nine hG H hH))
      S (fun R hR => ⟨hR.1, (hdata R hR).1, (hdata R hR).2.1⟩)
  have hnoshared (R : Subgroup G) (hR : IsSharedOrderThreeLine756 R) : False := by
    have h63 : 63 ≤ Nat.card S :=
      card_shared_order_three_lines_ge_sixty_three756 (order756_card_sylow_three hG)
        (order756_sylow_three_card hG) (order756_three_normalizer_eq hG)
        (order756_sylow_three_inf_card hG) (fun T hT => (hdata T hT).2.2) ⟨R, hR⟩
    omega
  apply order756_false_of_disjoint_sylow_three hG (order756_card_sylow_three hG)
    (order756_card_sylow_seven hG) (order756_sylow_three_card hG) (order756_sylow_seven_card hG)
  intro P Q hPQ
  rcases order756_sylow_three_inf_card hG P Q hPQ with h | h
  · exact h
  · exact (hnoshared ((P : Subgroup G) ⊓ (Q : Subgroup G))
      ⟨h, P, Q, hPQ, inf_le_left, inf_le_right⟩).elim

/-- At most 56,052 isomorphism classes have order 756. -/
theorem g_seven_hundred_fifty_six_le : g 756 ≤ 56052 := by
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 756} ⊆
      classesWith (fun G : FiniteGrp.{0} => ¬ IsSimpleGroup G) 756 := by
    rintro _ ⟨G, hG, rfl⟩
    exact ⟨G, ⟨hG, order756_not_simple hG⟩, rfl⟩
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans gWith_nonsimple_order756_le

end Erdos1160

/-- info: 'Erdos1160.g_seven_hundred_fifty_six_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_seven_hundred_fifty_six_le
