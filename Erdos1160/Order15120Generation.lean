module

public import Erdos1160.Order7560SevenGenerator
public import Erdos1160.IndexPrimeTwoGeneratorCount
import all Erdos1160.Order7560SevenGenerator
import all Erdos1160.SimplePrimeGenerationRank
import Erdos1160.SeedThirteenPrimeSocleDivisors
import Erdos1160.SylowMarkedTwoGenerators
import Erdos1160.OrderFiveHundredSixty

@[expose] public section

open Subgroup Equiv

namespace Erdos1160.Order15120

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem commute560 {G : Type} [Group G] [Finite G] (hG : Nat.card G = 560)
    (a b : G) (ha : orderOf a = 5) (hb : orderOf b = 7) : Commute a b := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  rcases order560_normal_five_or_seven hG with ⟨K, _, hk⟩ | ⟨K, _, hk⟩
  · exact Order7560.commute_normal_prime K hk a b ha hb
      (by rw [index_eq_card_div, hG, hk]; decide) (by decide +kernel)
  · exact (Order7560.commute_normal_prime K hk b a hb ha
      (by rw [index_eq_card_div, hG, hk]; decide) (by decide +kernel)).symm

theorem noncommuting_proper_order {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 15120) (H : Subgroup G) (hH : H ≠ ⊤) (a b : G)
    (ha : orderOf a = 5) (hb : orderOf b = 7) (haH : a ∈ H) (hbH : b ∈ H)
    (hn : ¬ Commute a b) : Nat.card H = 945 ∨ Nat.card H = 1260 ∨ Nat.card H = 1680 := by
  let x : H := ⟨a, haH⟩
  let y : H := ⟨b, hbH⟩
  have hx : orderOf x = 5 := (orderOf_coe x).symm.trans ha
  have hy : orderOf y = 7 := (orderOf_coe y).symm.trans hb
  have hxy : ¬ Commute x y := fun h => hn (congrArg Subtype.val h.eq)
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    (fun he => hH (top_le_iff.mp (he ▸ H.normalCore_le)))
  have hf := card_core_quotient_dvd_factorial H
  rw [← index_eq_card, hcore, index_bot, hG] at hf
  have hidx : 8 < H.index := by
    by_contra! h
    exact (by decide : ¬ 15120 ∣ (8 : ℕ).factorial) (hf.trans (Nat.factorial_dvd_factorial h))
  rw [index_eq_card_div, hG] at hidx
  have hd := (by decide +kernel : ∀ d ∈ SeedThirteen.socleFactoredDivisors 15120,
    8 < 15120 / d → 5 ∣ d → 7 ∣ d → d ∣ 840 ∨ d = 315 ∨ d = 630 ∨ d = 560 ∨
      d = 945 ∨ d = 1260 ∨ d = 1680) (Nat.card H)
    (SeedThirteen.socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hG ▸ H.card_subgroup_dvd_card, by decide⟩)
    hidx (hx ▸ orderOf_dvd_natCard x) (hy ▸ orderOf_dvd_natCard y)
  rcases hd with h | h | h | h | h
  · exact (hxy (Order7560.commute_divisor840 h x y hx hy)).elim
  · exact (hxy (Order7560.commute315 h x y hx hy)).elim
  · exact (hxy (Order7560.commute630 h x y hx hy)).elim
  · exact (hxy (commute560 h x y hx hy)).elim
  · exact h

theorem exists_noncommuting_pair (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 15120) :
    ∃ a b : G, orderOf a = 5 ∧ orderOf b = 7 ∧ ¬ Commute a b := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card' (G := G) 5 (by rw [hG]; decide)
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := G) 7 (by rw [hG]; decide)
  let M := centralizer ({b} : Set G)
  have hm : M ≠ ⊤ := by
    intro h
    have hc := centralizer_eq_top_iff_subset.mp h (Set.mem_singleton b)
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center G) with hbot | htop
    · change b ∈ center G at hc
      rw [hbot, mem_bot] at hc
      rw [hc, orderOf_one] at hb
      contradiction
    · let : IsMulCommutative G := center_eq_top_iff.mp htop
      let : CommGroup G := { (inferInstance : Group G) with mul_comm := isMulCommutative_iff.mp inferInstance }
      have hp : (Nat.card G).Prime := IsSimpleGroup.prime_card
      rw [hG] at hp
      exact (hp.eq_one_or_self_of_dvd 2 (by decide)).elim (by decide) (by decide)
  obtain ⟨a, ha, hn⟩ := prime_order_outside (by decide) v hv M hm
  exact ⟨a, b, ha, hb, fun h => hn (mem_centralizer_singleton_iff.mpr h.eq)⟩

theorem pair_generates_or_small_triple (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 15120) (a b : G) (ha : orderOf a = 5) (hb : orderOf b = 7)
    (hn : ¬ Commute a b) : zpowers a ⊔ zpowers b = ⊤ ∨
      (∃ f : G →* Perm (Fin 16), Function.Injective f) ∧
      ∃ u : G, orderOf u = 2 ∧ zpowers a ⊔ zpowers b ⊔ zpowers u = ⊤ := by
  let H := zpowers a ⊔ zpowers b
  by_cases ht : H = ⊤
  · exact Or.inl ht
  have haH : a ∈ H := (show zpowers a ≤ H from le_sup_left) (mem_zpowers _)
  have hbH : b ∈ H := (show zpowers b ≤ H from le_sup_right) (mem_zpowers _)
  have hc := noncommuting_proper_order hG H ht a b ha hb haH hbH hn
  have hi : H.index ≤ 16 := by
    rw [index_eq_card_div, hG]
    rcases hc with h | h | h <;> rw [h] <;> decide
  obtain ⟨f, hf⟩ := exists_embedding_of_simple_subgroup_index H ht rfl
  refine Or.inr ⟨exists_embedding_perm_of_le hi ⟨f, hf⟩, ?_⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [hG]; decide)
  obtain ⟨u, hu, huH⟩ := prime_order_outside Nat.prime_two v hv H ht
  refine ⟨u, hu, ?_⟩
  let L := H ⊔ zpowers u
  change L = ⊤
  by_contra hLt
  have hHL : H < L := lt_of_le_of_ne le_sup_left (fun h =>
    huH (h ▸ (show u ∈ L from (show zpowers u ≤ L from le_sup_right) (mem_zpowers u))))
  have hl := noncommuting_proper_order hG L hLt a b ha hb (hHL.le haH) (hHL.le hbH) hn
  have hd := card_dvd_of_le hHL.le
  have hh := card_lt_of_lt hHL
  rcases hc with h | h | h <;> rcases hl with h' | h' | h' <;>
    rw [h, h'] at hd hh <;> clear * - hd hh <;> omega

end Erdos1160.Order15120
