module

public import Erdos1160.Classes
import Erdos1160.OrderOneHundredEightyCentral
import Erdos1160.OrderOneHundredEightyNoFullFive
import Erdos1160.OrderOneHundredEightyPermutationImage
import Erdos1160.OrderOneHundredEightySylowFive
import Erdos1160.OrderSixtyNormalFive
import Erdos1160.OrderThirtySix

/-!
# Groups of order one hundred eighty

A group of this order has a normal subgroup of order five or is the
direct product of a cyclic group of order three and the alternating
group on five letters.
-/

@[expose] public section

namespace Erdos1160

private abbrev ThreeTimesAlternatingFive := CyclicPrime 3 × alternatingGroup (Fin 5)

private theorem order_one_hundred_eighty_models (G : FiniteGrp.{0}) (hG : Nat.card G = 180) :
    HasNormalPrime 5 G ∨ Nonempty (G ≃* ThreeTimesAlternatingFive) := by
  rcases order_one_hundred_eighty_sylow_five_cases hG with h | h | ⟨f, _, hk⟩
  · exact Or.inl h
  · exact (card_sylow_five_ne_thirty_six_of_card_one_hundred_eighty hG h).elim
  · have hprod := Subgroup.card_ker_mul_card_range f
    rw [hG] at hprod
    have horders : Nat.card f.range = 180 ∨ Nat.card f.range = 90 ∨
        Nat.card f.range = 60 ∨ Nat.card f.range = 30 := by
      rcases hk with h | h | h | h <;> rw [h] at hprod <;> omega
    obtain ⟨hrange, ⟨e⟩⟩ := mulEquiv_alternating_five_of_perm_six_image f.range horders
    have hk3 : Nat.card f.ker = 3 := by rw [hrange] at hprod; omega
    let q := (QuotientGroup.quotientKerEquivRange f).trans e
    exact Or.inr (order_one_hundred_eighty_mulEquiv_cyclic_three_prod_alternating_five hG f.ker hk3 q)

private theorem card_order_thirty_six_actions_on_five_le (P : FiniteGrp.{0})
    (hP : Nat.card P = 36) : Nat.card (P →* MulAut (CyclicPrime 5)) ≤ 4 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let Q : Sylow 3 P := Classical.choice inferInstance
  have hQ := sylow_card_index_of_card_eq_prime_pow_mul Q (a := 2) (k := 4) hP (by decide)
  have hc : (Nat.card Q).Coprime (5 - 1) := by rw [hQ.1]; decide
  exact (card_actions_on_prime_le_index_of_coprime 5 (Q : Subgroup P) hc).trans_eq hQ.2

/-- There are at most two hundred and one group classes of order one hundred eighty. -/
theorem g_one_hundred_eighty_le : g 180 ≤ 201 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let A := classesWith (HasNormalPrime 5) 180
  let c := cls (FiniteGrp.of ThreeTimesAlternatingFive)
  have hsub : cls '' {G : FiniteGrp.{0} | Nat.card G = 180} ⊆ A ∪ {c} := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order_one_hundred_eighty_models G hG with h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr ((cls_eq_iff _ _).mpr h)
  have hA : A.ncard ≤ 200 :=
    (normal_prime_classes_le_of_actions_le 5 36 4 (by decide)
      card_order_thirty_six_actions_on_five_le).trans (Nat.mul_le_mul_left 4 g_thirty_six_le_fifty)
  have hfin : (A ∪ {c}).Finite := (classesWith_finite _ 180).union (Set.finite_singleton c)
  calc
    g 180 ≤ (A ∪ {c}).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ A.ncard + 1 := by simpa only [Set.ncard_singleton] using Set.ncard_union_le A {c}
    _ ≤ 201 := by omega

/--
info: 'Erdos1160.g_one_hundred_eighty_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g_one_hundred_eighty_le

end Erdos1160
