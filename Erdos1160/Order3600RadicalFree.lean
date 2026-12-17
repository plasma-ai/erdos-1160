module

public import Erdos1160.Order3600Simple
public import Erdos1160.RadicalFreeProductSocleProfile

import Erdos1160.SingleSimpleSixtyRadicalFree
import all Erdos1160.Order3960RadicalQuotients
import all Erdos1160.Order3300RadicalQuotients
import all Erdos1160.Order720SimpleChart
import all Erdos1160.Order720SharedThreeNormalizer
import all Erdos1160.SolvablePrimeAction
import Mathlib.Tactic.FinCases

/-!
# Radical-free groups of order 3600
-/

public section

open Equiv Finset MulAction Subgroup

namespace Erdos1160

private theorem simple_card_ten_sylow_three {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hS : Nat.card S = 360 ∨ Nat.card S = 720) : Nat.card (Sylow 3 S) = 10 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rcases hS with h360 | h720
  · exact order_three_hundred_sixty_simple_card_sylow_three h360
  let P : Sylow 3 S := default
  obtain ⟨hP, hPi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 80) h720 (by decide)
  have hmin : 7 ≤ Nat.card (Sylow 3 S) := P.card_eq_index_normalizer ▸
    simple_order720_index_ge_seven h720 _ (simple_order720_proper_normalizer h720
      (by rw [hP]; decide) (by rw [hP]; decide))
  have hd : Nat.card (Sylow 3 S) ∣ 80 := hPi ▸ P.card_dvd_index
  have hm := card_sylow_modEq_one_of_trivial_intersections P
    (fun hx hp hq => simple_order720_sylow_three_ti h720 hx hp hq)
  rw [hP] at hm
  have htest : ∀ i : Fin 81, 7 ≤ i.val → i.val ∣ 80 → i.val ≡ 1 [MOD 9] → i.val = 10 := by decide +kernel
  exact htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hmin hd hm

private theorem no_order3600_of_single_large_socle (G : FiniteGrp.{0}) (hG : Nat.card G = 3600)
    (hbot : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥)
    [IsSimpleGroup (socle G)] (hs : Nat.card (socle G) = 360 ∨ Nat.card (socle G) = 720) : False := by
  classical
  let S := socle G
  let X := Sylow 3 S
  let : Fintype X := Fintype.ofFinite X
  have hten : Nat.card X = 10 := simple_card_ten_sylow_three hs
  let P : X := default
  let : IsPreprimitive S X := order3600_simple_action_preprimitive P (Or.inl hten) (by
    rw [hten]
    rcases hs with h | h <;> rw [h] <;> decide)
  let ψ := MulAction.toPermHom (MulAut S) X
  let f := ψ.comp (MulAut.conjNormal (H := S))
  have hρ := injective_sylow_action_of_simple (H := S) (p := 3) (by omega : 1 < Nat.card X)
  have hf : Function.Injective f := (mulAut_sylow_action_injective hρ).comp
    (socle_conjugation_injective_of_radical_free hbot)
  let φ := f.rangeRestrict.comp S.subtype
  let map : X →ₑ[φ] X := ⟨id, fun _ _ => rfl⟩
  exact order3600_not_preprimitive_range hG (Or.inl hten) f hf
    (IsPreprimitive.of_surjective (f := map) Function.surjective_id)

/-- Every radical-free group of order 3600 is the product of two copies of the
alternating group on five letters. -/
theorem order3600_radical_free_model (G : FiniteGrp.{0}) (hG : Nat.card G = 3600)
    (hR : solvableRadical G = ⊥) : Nonempty (G ≃* (Fin 2 → alternatingGroup (Fin 5))) := by
  classical
  have hbot (N : Subgroup G) (hn : N.Normal) (hs : Group.IsSolvable N) : N = ⊥ :=
    le_bot_iff.mp (hR ▸ @le_solvableRadical G _ _ N hn hs)
  obtain ⟨k, s, hz, _, _, hprod, F, hF, _, ⟨e⟩⟩ := exists_nonabelian_simple_socle_profile G hbot
  have horder (i : Fin k) : s i = 60 ∨ s i = 360 ∨ s i = 720 := by
    obtain ⟨hc, hi, hna⟩ := hF i
    let : IsSimpleGroup (F i) := hi
    have hns : ¬ Group.IsSolvable (F i) := fun h => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr h⟩⟩
    rw [← hc]
    exact card_cases_of_simple_dvd_3600 (F i) hns
      (hc ▸ (dvd_prod_of_mem s (mem_univ i)).trans (hG ▸ hprod))
  have hs (i : Fin k) : 60 ∣ s i := by rcases horder i with h | h | h <;> rw [h] <;> decide
  have hp : 60 ^ k ∣ 3600 := by
    have h := prod_dvd_prod_of_dvd (s := univ) (fun _ : Fin k => 60) s (fun i _ => hs i)
    simpa only [prod_const, card_univ, Fintype.card_fin, hG] using h.trans hprod
  have hk : k = 1 ∨ k = 2 := by
    have hk0 : k ≠ 0 := fun he => (by omega : Nat.card G ≠ 1) (hz.mp he)
    by_contra! hc
    exact (by decide : ¬ 60 ^ 3 ∣ 3600) ((pow_dvd_pow 60 (by omega : 3 ≤ k)).trans hp)
  rcases hk with rfl | rfl
  · let eS : socle G ≃* F 0 := e.trans (MulEquiv.piUnique _)
    let : IsSimpleGroup (F 0) := (hF 0).2.1
    let : IsSimpleGroup (socle G) := eS.isSimpleGroup
    have hc : Nat.card (socle G) = s 0 := (Nat.card_congr eS.toEquiv).trans (hF 0).1
    rcases horder 0 with h | h | h
    · have hd := (Subgroup.card_dvd_of_injective (MulAut.conjNormal (H := socle G))
        (socle_conjugation_injective_of_radical_free hbot)).trans (card_mulAut_dvd_720_of_simple_sixty (hc.trans h))
      exact ((by decide : ¬ 3600 ∣ 720) (hG ▸ hd)).elim
    · exact (no_order3600_of_single_large_socle G hG hbot (Or.inl (hc.trans h))).elim
    · exact (no_order3600_of_single_large_socle G hG hbot (Or.inr (hc.trans h))).elim
  · have hd : s 0 * s 1 ∣ 3600 := by simpa only [Fin.prod_univ_two, hG] using hprod
    have hsi : s 0 = 60 ∧ s 1 = 60 := by
      rcases horder 0 with h | h | h <;> rcases horder 1 with h' | h' | h' <;>
        rw [h, h'] at hd <;> first | exact ⟨h, h'⟩ | norm_num at hd
    have hs60 (i : Fin 2) : Nat.card (F i) = 60 := by
      rw [(hF i).1]
      fin_cases i
      · exact hsi.1
      · exact hsi.2
    let : ∀ i, IsSimpleGroup (F i) := fun i => (hF i).2.1
    let u (i : Fin 2) := (mulEquiv_alternating_five_of_simple_sixty (hs60 i)).some
    have htop := (socle G).eq_top_of_card_eq (by
      rw [Nat.card_congr e.toEquiv, Nat.card_pi, Fin.prod_univ_two, hs60, hs60, hG]
      decide)
    exact ⟨((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv).symm.trans
      (e.trans (MulEquiv.piCongrRight u))⟩

end Erdos1160
