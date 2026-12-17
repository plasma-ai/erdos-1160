module

public import Erdos1160.LinkedSylowNormalizerIncidence
public import Erdos1160.SeedThirteenPrimeSocleDivisors
import all Erdos1160.PrimeSylowNormalizerIncidence
import Erdos1160.SylowMarkedTwoGenerators

@[expose] public section

open Subgroup

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private def order9828SevenTest (d : ℕ) : Prop :=
  ∃ r ∈ (d / 7).divisors, r ≡ 1 [MOD 7] ∧ (d / r ∣ 273 ∨ d / r ∣ 126 ∨ d / r ∣ 28)

private instance (d : ℕ) : Decidable (order9828SevenTest d) := by
  unfold order9828SevenTest
  infer_instance

private theorem order9828_seven_test (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 9828)
    (hns : ¬ Group.IsSolvable G) (H : Subgroup G) (hseven : 7 ∣ Nat.card H) :
    order9828SevenTest (Nat.card H) := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have h₇ (P : Sylow 7 G) := actual_incidence_conditions 4 (by decide : 2 < 9828) hG
    (by decide : 9828 = 7 * 1404) (by decide) hns P
  obtain ⟨r,hr,hm,P,hd⟩ := exists_normalizer_incidence_divisor H (fun P => (h₇ P).1) hseven
  have ht : ∀ a ∈ (1404 : ℕ).divisors, primeSylowIncidenceConditions 4 9828 7 a →
      9828 / a = 273 ∨ 9828 / a = 126 ∨ 9828 / a = 28 := by decide +kernel
  rw [(h₇ P).2.1] at hd
  refine ⟨r,hr,hm,?_⟩
  rcases ht _ (h₇ P).2.2.1 (h₇ P).2.2.2 with h | h | h <;> rw [h] at hd <;> tauto

theorem order9828_card_ne_189 (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 9828)
    (hns : ¬ Group.IsSolvable G) (H : Subgroup G) : Nat.card H ≠ 189 := by
  intro he
  have ht := order9828_seven_test G hG hns H (he ▸ (by decide : 7 ∣ 189))
  exact (by decide : ¬order9828SevenTest 189) (he ▸ ht)

theorem order9828_generators (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 9828)
    (hns : ¬ Group.IsSolvable G) :
    ∃ z t : G, orderOf z = 13 ∧ orderOf t = 7 ∧ zpowers z ⊔ zpowers t = ⊤ := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G := G) 13 (hG ▸ (by decide : 13 ∣ 9828))
  obtain ⟨t,ht⟩ := exists_prime_orderOf_dvd_card' (G := G) 7 (hG ▸ (by decide : 7 ∣ 9828))
  let H := zpowers z ⊔ zpowers t
  refine ⟨z,t,hz,ht,?_⟩
  by_contra hne
  have hd13 : 13 ∣ Nat.card H := hz ▸ H.orderOf_dvd_natCard ((show zpowers z ≤ H from le_sup_left) (mem_zpowers z))
  have hd7 : 7 ∣ Nat.card H := ht ▸ H.orderOf_dvd_natCard ((show zpowers t ≤ H from le_sup_right) (mem_zpowers t))
  have h₁₃ (P : Sylow 13 G) := actual_incidence_conditions 4 (by decide : 2 < 9828) hG
    (by decide : 9828 = 13 * 756) (by decide) hns P
  obtain ⟨r,hr,hm,P,hd⟩ := exists_normalizer_incidence_divisor H (fun P => (h₁₃ P).1) hd13
  have hn : ∀ r ∈ (756 : ℕ).divisors, primeSylowIncidenceConditions 4 9828 13 r → 9828 / r = 26 := by decide +kernel
  rw [(h₁₃ P).2.1,hn _ (h₁₃ P).2.2.1 (h₁₃ P).2.2.2] at hd
  obtain ⟨f,hf⟩ := exists_embedding_of_simple_subgroup_index H hne rfl
  have hidx := card_dvd_of_injective f hf
  rw [Nat.card_perm,Nat.card_fin,H.index_eq_card_div,hG] at hidx
  have hcard := (card_lt_of_lt (lt_top_iff_ne_top.mpr hne)).trans_eq (card_top.trans hG)
  have htab : ∀ d ∈ SeedThirteen.socleFactoredDivisors 9828, d < 9828 → 7 ∣ d → 13 ∣ d →
      (9828 / d ≤ 32 → 9828 ∣ (9828 / d).factorial) → order9828SevenTest d →
      ∀ r ∈ (d / 13).divisors, r ≡ 1 [MOD 13] → ¬d / r ∣ 26 := by decide +kernel
  rw [SeedThirteen.socleFactoredDivisors_eq] at htab
  exact htab _ (Nat.mem_divisors.mpr ⟨hG ▸ H.card_subgroup_dvd_card,by decide⟩) hcard hd7 hd13
    (fun _ => hidx) (order9828_seven_test G hG hns H hd7) r hr hm hd

end Erdos1160.SeedFourteen
