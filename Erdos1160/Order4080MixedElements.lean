module

public import Erdos1160.PrimeSingularElements
import Mathlib.GroupTheory.Subgroup.Simple

/-!
# A mixed order-three and order-five element at order 4080
-/

@[expose] public section

namespace Erdos1160

/-- An element with order divisible by a prime of multiplicity one centralizes
a Sylow subgroup for that prime. -/
theorem exists_sylow_centralized_of_prime_dvd_orderOf {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hc : ∀ P : Sylow p G, Nat.card P = p)
    (x : G) (hx : p ∣ orderOf x) : ∃ P : Sylow p G, x ∈ Subgroup.centralizer (P : Set G) := by
  let H := Subgroup.zpowers x
  have hH : Nat.card H = orderOf x := Nat.card_zpowers x
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := H) p (hH.symm ▸ hx)
  let R := Subgroup.zpowers (y : G)
  have hR : Nat.card R = p := (Nat.card_zpowers _).trans ((Subgroup.orderOf_coe y).trans hy)
  let T : Sylow p G := default
  let P : Sylow p G := Sylow.ofCard R (hR.trans ((hc T).symm.trans T.card_eq_multiplicity))
  have hle : R ≤ H := Subgroup.zpowers_le.mpr y.property
  have hHH : H ≤ Subgroup.centralizer (H : Set G) := Subgroup.le_centralizer (H := H)
  exact ⟨P, (hHH.trans (Subgroup.centralizer_le hle)) (Subgroup.mem_zpowers x)⟩

/-- The three-singular and five-singular elements, together with 1920 elements
of order seventeen, require an intersection between the first two sets. -/
theorem exists_mixed_three_five_of_order4080 {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 4080) (h17 : Nat.card (Sylow 17 G) = 120) :
    ∃ x : G, 3 ∣ orderOf x ∧ 5 ∣ orderOf x := by
  classical
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let A : Set G := {x | 3 ∣ orderOf x}
  let B : Set G := {x | 5 ∣ orderOf x}
  let C : Set G := {x | orderOf x = 17}
  have h3 (P : Sylow 3 G) : Nat.card P = 3 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 1360) hG (by decide)).1
  have h5 (P : Sylow 5 G) : Nat.card P = 5 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 816) hG (by decide)).1
  have h17P (P : Sylow 17 G) : Nat.card P = 17 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 240) hG (by decide)).1
  have ha : 4080 ≤ 3 * A.ncard := by
    rw [← Nat.card_coe_set_eq]
    change 4080 ≤ 3 * Nat.card {x : G // 3 ∣ orderOf x}
    simpa only [hG] using card_le_prime_mul_card_prime_singular h3
  have hb : 4080 ≤ 5 * B.ncard := by
    rw [← Nat.card_coe_set_eq]
    change 4080 ≤ 5 * Nat.card {x : G // 5 ∣ orderOf x}
    simpa only [hG] using card_le_prime_mul_card_prime_singular h5
  have hc : 1920 ≤ C.ncard := by
    rw [← Nat.card_coe_set_eq]
    change 1920 ≤ Nat.card {x : G // orderOf x = 17}
    simpa only [h17, Nat.reduceSub, Nat.reduceMul] using sylow_card_mul_pred_le_card_orderOf h17P
  by_contra hh
  have hab : Disjoint A B := Set.disjoint_left.mpr fun {x} hx hy => hh ⟨x, hx, hy⟩
  have hac : Disjoint A C := Set.disjoint_left.mpr fun {x} hx hy =>
    (by decide : ¬ 3 ∣ 17) ((show orderOf x = 17 from hy) ▸ hx)
  have hbc : Disjoint B C := Set.disjoint_left.mpr fun {x} hx hy =>
    (by decide : ¬ 5 ∣ 17) ((show orderOf x = 17 from hy) ▸ hx)
  have hdisj : Disjoint (A ∪ B) C := disjoint_sup_left.mpr ⟨hac, hbc⟩
  have he := Set.ncard_union_eq hdisj
  rw [Set.ncard_union_eq hab] at he
  have hu : (A ∪ B ∪ C).ncard ≤ 4080 := by
    simpa only [Set.ncard_univ, hG] using Set.ncard_le_ncard (Set.subset_univ (A ∪ B ∪ C))
  omega

/-- Among simple-group Sylow-five candidates, the order-eighty normalizer is impossible. -/
theorem order4080_sylow_five_ne_fifty_one {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 4080) (h17 : Nat.card (Sylow 17 G) = 120) :
    Nat.card (Sylow 5 G) ≠ 51 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro h5
  obtain ⟨x, hx3, hx5⟩ := exists_mixed_three_five_of_order4080 hG h17
  obtain ⟨P, hx⟩ := exists_sylow_centralized_of_prime_dvd_orderOf
    (fun P : Sylow 5 G => (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 816) hG (by decide)).1) x hx5
  let N := Subgroup.normalizer (P : Set G)
  have hc := N.card_mul_index
  rw [← P.card_eq_index_normalizer, h5, hG] at hc
  have hN : Nat.card N = 80 := by omega
  exact (by decide : ¬ 3 ∣ 80) (hN ▸ hx3.trans (N.orderOf_dvd_natCard (Subgroup.centralizer_le_normalizer _ hx)))

end Erdos1160
