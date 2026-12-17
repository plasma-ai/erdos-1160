module

public import Erdos1160.SeedFourteenLinkedOrderScreens
import all Erdos1160.Order6864Simple
import all Erdos1160.Order1680Simple

@[expose] public section

open Subgroup

namespace Erdos1160.Order13440

theorem primary_elements (G : FiniteGrp.{0}) [IsSimpleGroup G] (hg : Nat.card G = 13440) (hns : ¬ Group.IsSolvable G) :
    ({x : G | orderOf x ∣ 128} : Set G).ncard ≤ 512 ∧
    (∀ P : Sylow 5 G, Nat.card (centralizer (P : Set G)) = 10) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨_,k5,k7⟩ := SeedFourteen.order13440_sylow_three_five_seven_counts G hg hns
  have n5 (P : Sylow 5 G) : Nat.card (normalizer (P : Set G)) = 40 := by
    have h := (normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer,k5,hg] at h
    omega
  have n7 (P : Sylow 7 G) : Nat.card (normalizer (P : Set G)) = 112 ∨ Nat.card (normalizer (P : Set G)) = 14 := by
    have h := (normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer,hg] at h
    rcases k7 with hs|hs <;> rw [hs] at h <;> omega
  let A (p : ℕ) : Set G := {x | p ∣ orderOf x}
  let E : Set G := {x | orderOf x ∣ 128}
  have f5 (P : Sylow 5 G) : Nat.card P = 5 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 2688) hg (by decide)).1
  have f7 (P : Sylow 7 G) : Nat.card P = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 1920) hg (by decide)).1
  have h3 : 4480 ≤ (A 3).ncard := by
    obtain ⟨a, ha, _, hb⟩ := SeedThirteen.primary_count_of_normalizer_action hns (m := 4480)
      hg (by decide) (default : Sylow 3 G)
    have h := hb.trans (Nat.mul_le_mul_right (A 3).ncard (Nat.le_of_dvd (by decide) ha))
    change 4480 * 2 ≤ 2 * (A 3).ncard at h
    omega
  have h5 : 2688 ≤ (A 5).ncard := by
    obtain ⟨a, ha, _, hb⟩ := SeedThirteen.primary_count_of_normalizer_action hns (m := 2688)
      hg (by decide) (default : Sylow 5 G)
    have h := hb.trans (Nat.mul_le_mul_right (A 5).ncard (Nat.le_of_dvd (by decide) ha))
    change 2688 * 4 ≤ 4 * (A 5).ncard at h
    omega
  have h7 : 5760 ≤ (A 7).ncard := by
    obtain ⟨a, ha, hN, hb⟩ := SeedThirteen.primary_count_of_normalizer_action hns (m := 1920)
      hg (by decide) (default : Sylow 7 G)
    have hle : a ≤ 2 := by
      rcases n7 default with h|h <;> rw [h] at hN <;> exact Nat.le_of_dvd (by decide) (Nat.dvd_gcd ha hN)
    have h := hb.trans (Nat.mul_le_mul_right (A 7).ncard hle)
    change 1920 * 6 ≤ 2 * (A 7).ncard at h
    omega
  have dis {p q k : ℕ} [Fact p.Prime] (hP : ∀ P : Sylow p G, Nat.card P = p)
      (hN : ∀ P : Sylow p G, Nat.card (normalizer (P : Set G)) = k) (hq : ¬ q ∣ k) :
      Disjoint (A q) (A p) := by
    rw [Set.disjoint_left]
    intro x hx hy
    obtain ⟨P, h⟩ := exists_sylow_centralizer_dvd_of_dvd_orderOf hP hy hx
    exact hq (hN P ▸ h.trans (Subgroup.card_dvd_of_le (Subgroup.centralizer_le_normalizer _)))
  have d1 : Disjoint (A 3) (A 5) := dis f5 n5 (by decide)
  have dis7 {q : ℕ} (h1 : ¬ q ∣ 112) (h2 : ¬ q ∣ 14) : Disjoint (A q) (A 7) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨P,h⟩ := exists_sylow_centralizer_dvd_of_dvd_orderOf f7 hy hx
    have hd := h.trans (Subgroup.card_dvd_of_le (Subgroup.centralizer_le_normalizer (P : Set G)))
    rcases n7 P with hh|hh <;> rw [hh] at hd <;> contradiction
  have d2 : Disjoint (A 3 ∪ A 5) (A 7) :=
    disjoint_sup_left.mpr ⟨dis7 (by decide) (by decide),dis7 (by decide) (by decide)⟩
  have de (p : ℕ) (hp : ¬p ∣ 128) : Disjoint (A p) E :=
    Set.disjoint_left.mpr fun x (h : p ∣ orderOf x) (hh : orderOf x ∣ 128) => hp (h.trans hh)
  have d3 : Disjoint (A 3 ∪ A 5 ∪ A 7) E :=
    disjoint_sup_left.mpr ⟨disjoint_sup_left.mpr ⟨de 3 (by decide),de 5 (by decide)⟩,de 7 (by decide)⟩
  have hs := Set.ncard_le_card (A 3 ∪ A 5 ∪ A 7 ∪ E)
  rw [Set.ncard_union_eq d3, Set.ncard_union_eq d2, Set.ncard_union_eq d1, hg] at hs
  refine ⟨by change E.ncard ≤ 512; omega, ?_⟩
  intro P
  obtain ⟨hm, hd, hgt⟩ := order1680_prime_sylow_centralizer_arithmetic hns P (f5 P)
  rw [n5] at hm
  have ha : Nat.card P.toSubgroup.normalizerMonoidHom.range = 2 ∨
      Nat.card P.toSubgroup.normalizerMonoidHom.range = 4 := by
    have hc : ∀ a ∈ (4 : ℕ).divisors, 1 < a → a=2 ∨ a=4 := by decide +kernel
    exact hc _ (Nat.mem_divisors.mpr ⟨hd,by decide⟩) hgt
  rcases ha with h | h <;> rw [h] at hm
  · have hC (Q : Sylow 5 G) : Nat.card (centralizer (Q : Set G)) = 5*4 :=
      (order1680_sylow_centralizer_card_eq Q P).trans (by omega)
    have hh := sylow_card_mul_pred_mul_le_ncard_dvd_orderOf (m := 2688) hg (by decide) hC
    change Nat.card (Sylow 5 G)*4*4 ≤ (A 5).ncard at hh
    rw [k5] at hh
    omega
  · omega

end Erdos1160.Order13440
