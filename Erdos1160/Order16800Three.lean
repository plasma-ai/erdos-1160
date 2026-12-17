module

public import Erdos1160.ComplementTest
import all Erdos1160.PrimeSylowNormalizerIncidence

/-! # No element of order three centralizes a Sylow subgroup of order seven -/

@[expose] public section

open Finset Subgroup Erdos1160.CharacterRows

namespace Erdos1160.Order16800

variable {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def complements : Finset ℕ := {1, 4, 7, 10, 16, 25, 28, 40, 70, 112}

private theorem three_fusion : FullFusion 16800 3 5600 complements := by decide +kernel

private theorem three_test : ∀ c ∈ complements, 7 ∣ c → complementTest 16800 3 c = false := by
  decide +kernel

local instance threePrime : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem seven_not_dvd_normalizer (hG : Nat.card G = 16800) (hns : ¬ Group.IsSolvable G)
    (Q : Sylow 3 G) : ¬ 7 ∣ Nat.card (normalizer (Q : Set G)) := by
  classical
  have h₂ : 2 ∣ Nat.card G := by rw [hG]; decide
  obtain ⟨y, P, hy, hyC⟩ := select_sylow (G := G) (p := 3) h₂ (by rw [hG]; decide)
  obtain ⟨hP, c, hcB, hC, hF⟩ :=
    three_fusion.normalizer (by decide) (by decide) rfl (by decide) hG hns P
  have he (R : Sylow 3 G) :=
    (actual_incidence_conditions 10 (a := 5600) (by decide) hG rfl (by decide) hns R).2.1
  rw [he Q, ← he P, hF]
  intro hd
  have hc : 7 ∣ c := by omega
  have ht := test_of_full_normalizer (by decide) h₂ hns y P hy hyC hP hC hF (by omega)
  rw [hG, three_test c hcB hc] at ht
  contradiction

theorem three_not_dvd_centralizer (hG : Nat.card G = 16800) (hns : ¬ Group.IsSolvable G)
    (Q : Sylow 7 G) (hQ : Nat.card Q = 7) : ¬ 3 ∣ Nat.card (centralizer (Q : Set G)) := by
  intro hd
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := centralizer (Q : Set G)) 3 hd
  have ho : orderOf y.val = 3 := (Subgroup.orderOf_coe y).trans hy
  have hY : IsPGroup 3 (zpowers y.val) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, ho, pow_one])
  obtain ⟨P, hle⟩ := hY.exists_le_sylow
  have hP := (actual_incidence_conditions 10 (a := 5600) (by decide) hG rfl (by decide) hns P).1
  have he := eq_of_le_of_card_ge hle (by rw [hP, Nat.card_zpowers, ho])
  apply seven_not_dvd_normalizer hG hns P
  rw [← hQ]
  apply card_dvd_of_le
  refine le_trans ?_ (centralizer_le_normalizer (s := (P : Set G)))
  change Q.toSubgroup ≤ centralizer ((P : Subgroup G) : Set G)
  rw [← he, zpowers_eq_closure, centralizer_closure]
  exact fun x hx => mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp y.property x hx)

end Erdos1160.Order16800
