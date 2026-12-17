module

public import Erdos1160.CyclicSylowInverseFusion
public import Mathlib.Algebra.Category.Grp.FiniteGrp
public import Mathlib.GroupTheory.Solvable
import Erdos1160.Order1680SimpleNormalizers
import Erdos1160.OrderOneHundredSixtyEightNormalizer
import Erdos1160.SylowSevenEvenAction
import Erdos1160.External.Burnside.Burnside
import all Erdos1160.Order3960RadicalQuotients
import all Erdos1160.CumulativeTwelveSimpleDivisorSolvability

/-!
# Sylow seven fusion in a simple group of order 4032
-/

@[expose] public section

open Subgroup Equiv

namespace Erdos1160

private theorem order4032_centralizer_card {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    [Fact (Nat.Prime 7)] (hns : ¬ Group.IsSolvable G) (P : Sylow 7 G) (hP : Nat.card P = 7)
    {n c : ℕ} (hn : Nat.card (normalizer (P : Set G)) = n)
    (ht : ∀ a ∈ n.divisors, 1 < a → a ∣ 6 → n / a = c) (hnpos : n ≠ 0) :
    Nat.card (centralizer (P : Set G)) = c := by
  obtain ⟨he, hd, hp⟩ := order1680_prime_sylow_centralizer_arithmetic hns P hP
  rw [hn] at he
  have ha := ht _ (Nat.mem_divisors.mpr ⟨⟨_, he.symm.trans (Nat.mul_comm _ _)⟩, hnpos⟩) hp hd
  rw [← he, Nat.mul_div_cancel _ (by omega)] at ha
  exact ha

private theorem order4032_false_of_centralizing_three {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    [Fact (Nat.Prime 7)] (hG : Nat.card G = 4032) (hns : ¬ Group.IsSolvable G)
    (P : Sylow 7 G) (hP : Nat.card P = 7) (hC : 3 ∣ Nat.card (centralizer (P : Set G))) : False := by
  classical
  let : Fintype G := Fintype.ofFinite _
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := centralizer (P : Set G)) 3 hC
  let z : G := x
  have hz : orderOf z = 3 := (Subgroup.orderOf_coe x).trans hx
  have hz1 : z ≠ 1 := by rintro h; rw [h, orderOf_one] at hz; contradiction
  have hpg : IsPGroup 3 (zpowers z) := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hz, pow_one])
  obtain ⟨T, hT⟩ := hpg.exists_le_sylow
  have hzT : z ∈ T := hT (mem_zpowers _)
  have hTcard : Nat.card T = 9 := (sylow_card_index_of_card_eq_prime_pow_mul T (a := 2) (k := 448) hG (by decide)).1
  let : IsMulCommutative T := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hTcard
  let D := centralizer ({z} : Set G)
  have hTle : T.toSubgroup ≤ D := (le_centralizer (H := T.toSubgroup)).trans
    (centralizer_le (Set.singleton_subset_iff.mpr hzT))
  have hPle : P.toSubgroup ≤ D := by
    intro y hy
    exact mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp x.property y hy)
  have h9 : 9 ∣ Nat.card D := hTcard ▸ card_dvd_of_le hTle
  have h7 : 7 ∣ Nat.card D := hP ▸ card_dvd_of_le hPle
  have h63 := (by decide : Nat.Coprime 9 7).mul_dvd_of_dvd_of_dvd h9 h7
  obtain ⟨u, hu⟩ := h63
  let m := Nat.card (ConjClasses.mk z).carrier
  have he : m * Nat.card D = 4032 := (ConjClasses.nat_card_carrier_mul_card_centralizer z).trans hG
  have hm : m ∣ 2 ^ 6 := by
    refine ⟨u, ?_⟩
    rw [hu] at he
    change m * (63 * u) = 4032 at he
    rw [mul_left_comm m 63 u] at he
    omega
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hm
  have hna : ¬ IsMulCommutative G := fun hc => hns (Group.isSolvable_of_comm hc.is_comm.comm)
  exact not_isSimpleGroup_of_conjClasses_card_eq_prime_pow hna Nat.prime_two hz1 hk

/-- The seven-normalizer has order fourteen. -/
theorem order4032_simple_sylow_seven (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 4032) (hns : ¬ Group.IsSolvable G) [Fact (Nat.Prime 7)] :
    Nat.card (Sylow 7 G) = 288 := by
  classical
  let : Fintype (Sylow 7 G) := Fintype.ofFinite _
  let P : Sylow 7 G := default
  have hP (Q : Sylow 7 G) : Nat.card Q = 7 ∧ Q.index = 576 :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 576) hG (by decide)
  have hN (Q : Sylow 7 G) : Nat.card (normalizer (Q : Set G)) * Nat.card (Sylow 7 G) = 4032 := by
    rw [Q.card_eq_index_normalizer, Subgroup.card_mul_index, hG]
  have test : ∀ d ∈ (576 : ℕ).divisors, d ≡ 1 [MOD 7] → d = 1 ∨ d = 8 ∨ d = 36 ∨ d = 64 ∨ d = 288 := by decide +kernel
  have h := test _ (Nat.mem_divisors.mpr ⟨(hP P).2 ▸ P.card_dvd_index, by decide⟩) (card_sylow_modEq_one 7 G)
  rcases h with h | h | h | h | h
  · let : Subsingleton (Sylow 7 G) := Finite.card_le_one_iff_subsingleton.mp h.le
    let : P.toSubgroup.Normal := P.normal_of_subsingleton
    have hc := (hP P).1
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup with he | he
    · rw [he, Subgroup.card_bot] at hc; contradiction
    · rw [he, Subgroup.card_top, hG] at hc; contradiction
  · let e : Sylow 7 G ≃ Fin 8 := (Finite.equivFin _).trans (finCongr h)
    let f := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (Sylow 7 G))
    have hf : Function.Injective f := e.permCongrHom.injective.comp (injective_sylow_action_of_simple (by rw [h]; decide))
    have hc : Nat.card (P.toSubgroup.map f) = 7 := (Subgroup.card_map_of_injective hf).trans (hP P).1
    have hle : Nat.card (normalizer (P : Set G)) ≤ 42 := calc
      _ = Nat.card ((normalizer (P : Set G)).map f) := (Subgroup.card_map_of_injective hf).symm
      _ ≤ _ := Subgroup.card_le_of_le (Subgroup.le_normalizer_map f)
      _ ≤ 42 := card_normalizer_order_seven_perm_eight_le _ hc
    have hh := hN P
    rw [h] at hh
    omega
  · exfalso
    apply no_faithful_sylow_seven_action_degree_thirty_six_of_even_centralizers
      (fun Q => (hP Q).1) h (injective_sylow_action_of_simple (by rw [h]; decide)) (⊤ : Subgroup G)
    · intro Q
      have hh := hN Q
      rw [h] at hh
      have hc := order4032_centralizer_card hns Q (hP Q).1 (n := 112) (c := 56)
        (by omega) (by decide +kernel) (by decide)
      simp only [inf_top_eq, hc]
      decide
    · intro t
      exact sign_eq_one_of_simple_of_two_lt_card (by rw [hG]; decide) _ (t : G)
  · exfalso
    have hh := hN P
    rw [h] at hh
    have hc := order4032_centralizer_card hns P (hP P).1 (n := 63) (c := 21)
      (by omega) (by decide +kernel) (by decide)
    exact order4032_false_of_centralizing_three hG hns P (hP P).1 (hc.symm ▸ (by decide : 3 ∣ 21))
  · exact h

/-- The cyclic restriction and Fourier lemmas at prime seven apply with inversion fusion. -/
theorem order4032_simple_inverse_fusion (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 4032) (hns : ¬ Group.IsSolvable G) :
    ∃ x : G, orderOf x = 7 ∧
      (∀ a : ZMod 7, a ≠ 0 → Nat.card (centralizer ({x ^ a.val} : Set G)) = 7) ∧
      (∀ a b : ZMod 7, a ≠ 0 → b ≠ 0 → (IsConj (x ^ a.val) (x ^ b.val) ↔ b = a ∨ b = -a)) := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 7 G := default
  obtain ⟨hP, _⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 576) hG (by decide)
  have h := (normalizer (P : Set G)).card_mul_index
  rw [← P.card_eq_index_normalizer, order4032_simple_sylow_seven G hG hns, hG] at h
  exact exists_generator_with_inverse_sylow_fusion hns P hP (by omega)

end Erdos1160
