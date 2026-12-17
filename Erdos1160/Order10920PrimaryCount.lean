module

public import Erdos1160.Order1680PrimaryCount
import all Erdos1160.Order1680Simple
public import Erdos1160.Order10920SylowConstraints

@[expose] public section

open Subgroup Finset

namespace Erdos1160.SeedFourteen.Order10920

theorem centralizer_test {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {p k : ℕ} [Fact p.Prime] (P : Sylow p G) (hP : Nat.card P = p) (hns : ¬ Group.IsSolvable G)
    (hN : Nat.card (normalizer (P : Set G)) = k) (hk : 0 < k) (hp : 1 < p)
    (A : ℕ → Prop)
    (ht : ∀ c ∈ k.divisors, ∀ e ∈ (p - 1).divisors, 1 < e → c * e = k → A c) :
    A (Nat.card (centralizer (P : Set G))) := by
  obtain ⟨hm, hd, he⟩ := order1680_prime_sylow_centralizer_arithmetic hns P hP
  rw [hN] at hm
  exact ht _ (Nat.mem_divisors.mpr ⟨hm ▸ dvd_mul_right _ _,hk.ne'⟩) _
    (Nat.mem_divisors.mpr ⟨hd,by omega⟩) he hm

theorem false_of_ten (G : FiniteGrp.{0}) (hG : Nat.card G = 10920)
    (h3 : Nat.card (Sylow 3 G) = 910) (h5 : Nat.card (Sylow 5 G) = 546)
    (h7 : Nat.card (Sylow 7 G) = 260) (h13 : Nat.card (Sylow 13 G) = 105)
    (hc3 : ∀ P : Sylow 3 G, Nat.card (centralizer (P : Set G)) = 6)
    (hc5 : ∀ P : Sylow 5 G, Nat.card (centralizer (P : Set G)) = 10)
    (hc13 : ∀ P : Sylow 13 G, Nat.card (centralizer (P : Set G)) = 26 ∨ Nat.card (centralizer (P : Set G)) = 52) :
    False := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let A (p : ℕ) : Set G := {x | p ∣ orderOf x}
  let E : Set G := {x | orderOf x = 7}
  have hp (p a : ℕ) [Fact p.Prime] (he : 10920 = p * a) (hcop : ¬ p ∣ a) (P : Sylow p G) :
      Nat.card P = p := by
    simpa only [pow_one] using (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := a)
      (by simpa only [pow_one] using hG.trans he) hcop).1
  have ha3 : 3640 ≤ (A 3).ncard := by
    have h := sylow_card_mul_pred_mul_le_ncard_dvd_orderOf (p := 3) (m := 3640) (c := 2) hG (by decide) hc3
    rwa [h3] at h
  have ha5 : 4368 ≤ (A 5).ncard := by
    have h := sylow_card_mul_pred_mul_le_ncard_dvd_orderOf (p := 5) (m := 2184) (c := 2) hG (by decide) hc5
    rwa [h5] at h
  have ha13 : 2520 ≤ (A 13).ncard := by
    let P : Sylow 13 G := default
    rcases hc13 P with h | h
    · have hh := sylow_card_mul_pred_mul_le_ncard_dvd_orderOf (p := 13) (m := 840) (c := 2) hG (by decide)
        (fun Q => (order1680_sylow_centralizer_card_eq Q P).trans h)
      rwa [h13] at hh
    · have hh := sylow_card_mul_pred_mul_le_ncard_dvd_orderOf (p := 13) (m := 840) (c := 4) hG (by decide)
        (fun Q => (order1680_sylow_centralizer_card_eq Q P).trans h)
      rw [h13] at hh
      exact (by decide : 2520 ≤ 5040).trans hh
  have ha7 : 1560 ≤ E.ncard := by
    have hh := sylow_card_mul_pred_le_card_orderOf (hp 7 1560 (by decide) (by decide))
    rw [h7] at hh
    exact hh
  have hd35 : Disjoint (A 3) (A 5) := by
    rw [Set.disjoint_left]
    intro x h3x h5x
    obtain ⟨P,hd⟩ := exists_sylow_centralizer_dvd_of_dvd_orderOf (hp 3 3640 (by decide) (by decide)) h3x h5x
    exact (by decide : ¬5 ∣ 6) (hc3 P ▸ hd)
  have hd13 (q : ℕ) (h : ¬ q ∣ 26) (h' : ¬ q ∣ 52) : Disjoint (A q) (A 13) := by
    rw [Set.disjoint_left]
    intro x hq hx
    obtain ⟨P,hd⟩ := exists_sylow_centralizer_dvd_of_dvd_orderOf (hp 13 840 (by decide) (by decide)) hx hq
    rcases hc13 P with hh | hh
    · exact h (hh ▸ hd)
    · exact h' (hh ▸ hd)
  have hd7 (q : ℕ) (h : ¬ q ∣ 7) : Disjoint (A q) E := by
    rw [Set.disjoint_left]
    intro x hq hx
    exact h ((show orderOf x = 7 from hx) ▸ (show q ∣ orderOf x from hq))
  have hdA : Disjoint (A 3 ∪ A 5) (A 13) :=
    disjoint_sup_left.mpr ⟨hd13 3 (by decide) (by decide), hd13 5 (by decide) (by decide)⟩
  have hdB : Disjoint ((A 3 ∪ A 5) ∪ A 13) E :=
    disjoint_sup_left.mpr ⟨disjoint_sup_left.mpr ⟨hd7 3 (by decide),hd7 5 (by decide)⟩,hd7 13 (by decide)⟩
  have hh := Set.ncard_le_card (((A 3 ∪ A 5) ∪ A 13) ∪ E)
  rw [Set.ncard_union_eq hdB,Set.ncard_union_eq hdA,Set.ncard_union_eq hd35,hG] at hh
  omega

end Erdos1160.SeedFourteen.Order10920
