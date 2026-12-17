module

public import Erdos1160.Order15120Generation
import all Erdos1160.Order15120Generation
import all Erdos1160.Order7560SevenGenerator
import Erdos1160.SeedThirteenPrimeSocleDivisors
import all Erdos1160.SimplePrimeGenerationRank

/-!
# Generation at order 20160

A subgroup containing noncommuting elements of orders five and seven
has order at least 1120. If it is proper, the coset action has degree
at most eighteen and adjoining a suitable element of order seven
generates the entire group.
-/

@[expose] public section

open Subgroup Equiv

namespace Erdos1160.Order20160

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem noncommuting_order {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 20160) (H : Subgroup G) (a b : G)
    (ha : orderOf a = 5) (hb : orderOf b = 7) (haH : a ∈ H) (hbH : b ∈ H)
    (hn : ¬ Commute a b) : 1120 ≤ Nat.card H := by
  let x : H := ⟨a, haH⟩
  let y : H := ⟨b, hbH⟩
  have hx : orderOf x = 5 := (orderOf_coe x).symm.trans ha
  have hy : orderOf y = 7 := (orderOf_coe y).symm.trans hb
  have hxy : ¬ Commute x y := fun h => hn (congrArg Subtype.val h.eq)
  have hd := (by decide +kernel : ∀ d ∈ SeedThirteen.socleFactoredDivisors 20160,
    5 ∣ d → 7 ∣ d → d ∣ 840 ∨ d = 315 ∨ d = 630 ∨ d = 560 ∨ 1120 ≤ d) (Nat.card H)
    (SeedThirteen.socleFactoredDivisors_eq _ ▸
      Nat.mem_divisors.mpr ⟨hG ▸ H.card_subgroup_dvd_card, by decide⟩)
    (hx ▸ orderOf_dvd_natCard x) (hy ▸ orderOf_dvd_natCard y)
  rcases hd with h | h | h | h | h
  · exact (hxy (Order7560.commute_divisor840 h x y hx hy)).elim
  · exact (hxy (Order7560.commute315 h x y hx hy)).elim
  · exact (hxy (Order7560.commute630 h x y hx hy)).elim
  · exact (hxy (Order15120.commute560 h x y hx hy)).elim
  · exact h

theorem exists_noncommuting_pair (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 20160) :
    ∃ a b : G, orderOf a = 5 ∧ orderOf b = 7 ∧ ¬ Commute a b := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card' (G := G) 5 (by rw [hG]; decide)
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := G) 7 (by rw [hG]; decide)
  let P := zpowers b
  have hp : Nat.card P = 7 := (Nat.card_zpowers b).trans hb
  have hn : normalizer (P : Set G) ≠ ⊤ := by
    intro he
    let : P.Normal := normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P with he | he
    · rw [he, card_bot] at hp
      contradiction
    · rw [he, card_top, hG] at hp
      contradiction
  obtain ⟨a, ha, h⟩ := prime_order_outside Nat.prime_five v hv _ hn
  refine ⟨a, b, ha, hb, fun hc => h (centralizer_le_normalizer _ ?_)⟩
  apply mem_centralizer_iff.mpr
  rintro x ⟨i, rfl⟩
  exact (hc.symm.zpow_left i).eq

theorem pair_generates_or_small_triple (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 20160) (a b : G) (ha : orderOf a = 5) (hb : orderOf b = 7)
    (hn : ¬ Commute a b) : zpowers a ⊔ zpowers b = ⊤ ∨
      (∃ f : G →* Perm (Fin 18), Function.Injective f) ∧
      ∃ u : G, orderOf u = 7 ∧ zpowers a ⊔ zpowers b ⊔ zpowers u = ⊤ := by
  let H := zpowers a ⊔ zpowers b
  by_cases ht : H = ⊤
  · exact Or.inl ht
  have haH : a ∈ H := (show zpowers a ≤ H from le_sup_left) (mem_zpowers _)
  have hbH : b ∈ H := (show zpowers b ≤ H from le_sup_right) (mem_zpowers _)
  have hc := noncommuting_order hG H a b ha hb haH hbH hn
  have hi : H.index ≤ 18 := by
    rw [index_eq_card_div, hG]
    exact (Nat.div_le_div_left hc (by decide)).trans (by decide)
  obtain ⟨f, hf⟩ := exists_embedding_of_simple_subgroup_index H ht rfl
  refine Or.inr ⟨exists_embedding_perm_of_le hi ⟨f, hf⟩, ?_⟩
  obtain ⟨u, hu, huH⟩ := prime_order_outside Nat.prime_seven b hb H ht
  refine ⟨u, hu, ?_⟩
  let L := H ⊔ zpowers u
  change L = ⊤
  by_contra hLt
  have hlow : Nat.card H * 7 ≤ Nat.card L :=
    card_mul_prime_le_of_adjoin Nat.prime_seven le_sup_left hu huH
      ((show zpowers u ≤ L from le_sup_right) (mem_zpowers u))
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal L.normalCore).resolve_right
    (fun he => hLt (top_le_iff.mp (he ▸ L.normalCore_le)))
  have hf := card_core_quotient_dvd_factorial L
  rw [← index_eq_card, hcore, index_bot, hG] at hf
  have hi : 7 ≤ L.index := Nat.prime_seven.dvd_factorial.mp (dvd_trans (by decide) hf)
  have he := L.card_mul_index.trans hG
  have hm := Nat.mul_le_mul hlow hi
  omega

end Erdos1160.Order20160
