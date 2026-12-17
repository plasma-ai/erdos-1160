module

public import Erdos1160.SylowCore
import all Erdos1160.Order1980Simple
import all Erdos1160.OrderThreeHundredTwentyCentralizer

/-!
# Sylow three subgroups in the 120 and 126 branch at order 2520
-/

@[expose] public section

open Subgroup

namespace Erdos1160

private theorem order2520_trivial_prime_action_on_three_or_nine
    {T : Type*} [Group T] [Finite T] {p : ℕ} [Fact p.Prime] (hp : p = 5 ∨ p = 7)
    (hT : Nat.card T = 3 ∨ Nat.card T = 9) (a : MulAut T) (ha : orderOf a ∣ p) : a = 1 := by
  rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp ha with h | h
  · exact orderOf_eq_one_iff.mp h
  let F := orderFiveFixedSubgroup a
  have hA : IsPGroup p (zpowers a) := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, h, pow_one])
  have hm := hA.card_modEq_card_fixedPoints T
  change Nat.card T % p = Nat.card F % p at hm
  have hd := F.card_subgroup_dvd_card
  have ht : Nat.card T < 10 := by rcases hT with he | he <;> omega
  have hf := lt_of_le_of_lt F.card_le_card_group ht
  have hc : Nat.card F = Nat.card T := by
    have test : ∀ n f : Fin 10, (n.val = 3 ∨ n.val = 9) → f.val ∣ n.val →
        (n.val % 5 = f.val % 5 ∨ n.val % 7 = f.val % 7) → f.val = n.val := by decide +kernel
    apply test ⟨_, ht⟩ ⟨_, hf⟩ hT hd
    rcases hp with rfl | rfl
    · exact Or.inl hm
    · exact Or.inr hm
  have hF := F.eq_top_of_card_eq hc
  apply MulEquiv.ext
  intro x
  apply (mem_orderFiveFixedSubgroup_iff a x).mp
  change x ∈ F
  rw [hF]
  exact mem_top x

private theorem order2520_not_dvd_ternary_normalizer {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hp : p = 5 ∨ p = 7) (hG : Nat.card G = 2520)
    (hc : ∀ P : Sylow p G, ¬ 3 ∣ Nat.card (centralizer (P : Set G)))
    (T : Subgroup G) (hT : Nat.card T = 3 ∨ Nat.card T = 9) :
    ¬ p ∣ Nat.card (normalizer (T : Set G)) := by
  intro hd
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := normalizer (T : Set G)) p hd
  let f := T.normalizerMonoidHom
  have ha := order2520_trivial_prime_action_on_three_or_nine hp hT (f x) (hx ▸ orderOf_map_dvd f x)
  have hk : x ∈ f.ker := MonoidHom.mem_ker.mpr ha
  rw [show f.ker = _ from Subgroup.normalizerMonoidHom_ker T] at hk
  have hxT : (x : G) ∈ centralizer (T : Set G) := hk
  let C := zpowers (x : G)
  have hC : Nat.card C = p := by rw [Nat.card_zpowers, Subgroup.orderOf_coe x, hx]
  let P : Sylow p G := Sylow.ofCard C (by
    rw [hC, hG]
    rcases hp with rfl | rfl <;> decide +kernel)
  have hle : T ≤ centralizer (P : Set G) := by
    change T ≤ centralizer (zpowers (x : G) : Set G)
    rw [Subgroup.le_centralizer_iff, Subgroup.zpowers_le]
    exact hxT
  have hd3 : 3 ∣ Nat.card T := by
    rcases hT with h | h
    · exact h.symm ▸ dvd_refl 3
    · exact h.symm ▸ (by decide : 3 ∣ 9)
  exact hc P (hd3.trans (card_dvd_of_le hle))

/-- No element of order five or seven normalizes a subgroup of order three or nine. -/
theorem order2520_five_seven_not_dvd_ternary_normalizer {G : Type*}
    [Group G] [Finite G] [IsSimpleGroup G] (hG : Nat.card G = 2520)
    (h7 : Nat.card (Sylow 7 G) = 120) (h5 : Nat.card (Sylow 5 G) = 126)
    (T : Subgroup G) (hT : Nat.card T = 3 ∨ Nat.card T = 9) :
    (¬ 5 ∣ Nat.card (normalizer (T : Set G))) ∧ (¬ 7 ∣ Nat.card (normalizer (T : Set G))) := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  constructor
  · refine order2520_not_dvd_ternary_normalizer (p := 5) (Or.inl rfl) hG ?_ T hT
    intro Q h
    have he := (normalizer (Q : Set G)).card_mul_index
    rw [← Q.card_eq_index_normalizer, h5, hG] at he
    have hN : Nat.card (normalizer (Q : Set G)) = 20 := by omega
    exact (by decide : ¬ 3 ∣ 20) (hN ▸ h.trans (card_dvd_of_le (centralizer_le_normalizer _)))
  · refine order2520_not_dvd_ternary_normalizer (p := 7) (Or.inr rfl) hG ?_ T hT
    intro P h
    let N := normalizer (P : Set G)
    let C := centralizer (P : Set G)
    have he := (normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer, h7, hG] at he
    have hN : Nat.card N = 21 := by change Nat.card (normalizer (P : Set G)) = 21; omega
    obtain ⟨hP, hI⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 360) hG (by decide)
    let : IsCyclic P := isCyclic_of_prime_card hP
    let : IsMulCommutative P := (inferInstance : IsCyclic P).isMulCommutative
    have hPC : P.toSubgroup ≤ C := P.toSubgroup.le_centralizer
    have hd : Nat.card C ∣ 21 := hN ▸ card_dvd_of_le (centralizer_le_normalizer (P : Set G))
    have hP' : Nat.card P = 7 := by simpa only [pow_one] using hP
    have hd7 : 7 ∣ Nat.card C := (dvd_of_eq hP'.symm).trans (card_dvd_of_le hPC)
    have test : ∀ d ∈ (21 : ℕ).divisors, 3 ∣ d → 7 ∣ d → d = 21 := by decide
    have hC := test _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) h hd7
    have hCN : C = N := eq_of_le_of_card_ge (centralizer_le_normalizer _) (hN.trans hC.symm).le
    exact noncentral_sylow_normalizer_of_simple P (by rw [hP]; decide) (by rw [hI]; decide) hCN.ge

/-- The large Sylow-five branch has exactly seventy Sylow three subgroups. -/
theorem order2520_sylow_three_count_of_120_and_126 {G : Type*}
    [Group G] [Finite G] [IsSimpleGroup G] (hG : Nat.card G = 2520)
    (h7 : Nat.card (Sylow 7 G) = 120) (h5 : Nat.card (Sylow 5 G) = 126) :
    Nat.card (Sylow 3 G) = 70 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 G := default
  let N := normalizer (P : Set G)
  obtain ⟨hP, hI⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 280) hG (by decide)
  have h9 : Nat.card P = 9 := hP
  obtain ⟨hn5, hn7⟩ := order2520_five_seven_not_dvd_ternary_normalizer hG h7 h5
    P.toSubgroup (Or.inr h9)
  have hprod : Nat.card N * Nat.card (Sylow 3 G) = 2520 := by
    rw [P.card_eq_index_normalizer]
    exact N.card_mul_index.trans hG
  have hN : Nat.card N = 2520 / Nat.card (Sylow 3 G) := by
    rw [← hprod, Nat.mul_div_cancel _ Nat.card_pos]
  have hd : Nat.card (Sylow 3 G) ∣ 280 := hI ▸ P.card_dvd_index
  have test : ∀ d ∈ (280 : ℕ).divisors, d ≡ 1 [MOD 3] → ¬ 5 ∣ 2520 / d → ¬ 7 ∣ 2520 / d →
      d = 70 ∨ d = 280 := by decide +kernel
  rcases test _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) (card_sylow_modEq_one 3 G)
    (hN ▸ hn5) (hN ▸ hn7) with h | h
  · exact h
  · rw [h] at hprod
    have hNc : Nat.card N = 9 := by omega
    have hPN : P.toSubgroup = N := eq_of_le_of_card_ge P.toSubgroup.le_normalizer (hNc.trans h9.symm).le
    let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) h9
    have hcen : N ≤ centralizer (P : Set G) := hPN ▸ P.toSubgroup.le_centralizer
    exact (noncentral_sylow_normalizer_of_simple P (by rw [h9]; decide) (by rw [hI]; decide) hcen).elim

end Erdos1160
