module

public import Erdos1160.Order16380Involutions
import all Erdos1160.PrimeSylowNormalizerIncidence
import Erdos1160.Order1680SimpleNormalizers

public section

open Subgroup
namespace Erdos1160.Order16380

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

local instance oddPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance oddPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
local instance oddPrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
variable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]

private theorem odd_centralizer {p : ℕ} [Fact p.Prime] (hG : Nat.card G = 16380) (hns : ¬ Group.IsSolvable G)
    (P : Sylow p G) (hP : Nat.card P = p) (hp : ¬ p ∣ 156) : ¬ 2 ∣ Nat.card (centralizer (P : Set G)) := by
  intro he
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := centralizer (P : Set G)) 2 he
  have ht := (Subgroup.orderOf_coe u).trans hu
  have hle : P.toSubgroup ≤ centralizer ({(u : G)} : Set G) :=
    fun x hx => mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp u.property x hx)
  have hd := card_dvd_of_le hle
  rw [hP] at hd
  exact hp (hd.trans (involution_centralizer_dvd hG hns ht))

theorem five_centralizers (hG : Nat.card G = 16380) (hns : ¬ Group.IsSolvable G) :
    (Nat.card (Sylow 5 G) = 126 ∧ ∀ P : Sylow 5 G, Nat.card (centralizer (P : Set G)) = 65) ∨
    (Nat.card (Sylow 5 G) = 546 ∧ ∀ P : Sylow 5 G, Nat.card (centralizer (P : Set G)) = 15) := by
  let P₀ : Sylow 5 G := default
  have h (P : Sylow 5 G) := actual_incidence_conditions (a := 3276) 5 (by decide : 2 < 16380)
    hG (by decide) (by decide) hns P
  have h4 : ¬ 4 ∣ 16380 / Nat.card (Sylow 5 G) := fun he =>
    odd_centralizer hG hns P₀ (h P₀).1 (by decide)
      (two_dvd_centralizer hG P₀ (h P₀).1 ((h P₀).2.1 ▸ he))
  have ht : ∀ r ∈ (3276 : ℕ).divisors, primeSylowIncidenceConditions 5 16380 5 r →
      ¬ 4 ∣ 16380 / r → r = 126 ∨ r = 546 := by decide +kernel
  rcases ht _ (h P₀).2.2.1 (h P₀).2.2.2 h4 with hr | hr
  · left; refine ⟨hr, fun P => ?_⟩
    apply centralizer_eq_of_test (n := 130) hG hns P (h P).1
      (by simpa only [hr] using (h P).2.1) (by decide)
    decide +kernel
  · right; refine ⟨hr, fun P => ?_⟩
    apply centralizer_eq_of_test (n := 30) hG hns P (h P).1
      (by simpa only [hr] using (h P).2.1) (by decide)
    decide +kernel

private theorem seven_centralizer_no_five (hG : Nat.card G = 16380) (hns : ¬ Group.IsSolvable G)
    (P : Sylow 7 G) (hP : Nat.card P = 7) : ¬ 5 ∣ Nat.card (centralizer (P : Set G)) := by
  intro hd
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := centralizer (P : Set G)) 5 hd
  have ho := (Subgroup.orderOf_coe u).trans hu
  let Z := zpowers (u : G)
  have hZ : Nat.card Z = 5 := (Nat.card_zpowers _).trans ho
  let Q₀ : Sylow 5 G := default
  have hQ₀ : Nat.card Q₀ = 5 := (sylow_card_index_of_card_eq_prime_pow_mul Q₀
    (a := 1) (k := 3276) hG (by decide)).1
  let Q : Sylow 5 G := Sylow.ofCard Z (hZ.trans (hQ₀.symm.trans Q₀.card_eq_multiplicity))
  have hle : P.toSubgroup ≤ centralizer (Q : Set G) := by
    change P.toSubgroup ≤ centralizer ((zpowers (u : G) : Subgroup G) : Set G)
    rw [zpowers_eq_closure, centralizer_closure]
    exact fun x hx => mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp u.property x hx)
  have hev := card_dvd_of_le hle
  rw [hP] at hev
  rcases five_centralizers hG hns with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h Q] at hev <;> omega

theorem seven_centralizers (hG : Nat.card G = 16380) (hns : ¬ Group.IsSolvable G) :
    (Nat.card (Sylow 7 G) = 260 ∧ ∀ P : Sylow 7 G, Nat.card (centralizer (P : Set G)) = 21) ∨
    (Nat.card (Sylow 7 G) = 1170 ∧ ∀ P : Sylow 7 G, Nat.card (centralizer (P : Set G)) = 7) := by
  let P₀ : Sylow 7 G := default
  have h (P : Sylow 7 G) := actual_incidence_conditions (a := 2340) 5 (by decide : 2 < 16380)
    hG (by decide) (by decide) hns P
  have h4 : ¬ 4 ∣ 16380 / Nat.card (Sylow 7 G) := fun he =>
    odd_centralizer hG hns P₀ (h P₀).1 (by decide)
      (two_dvd_centralizer hG P₀ (h P₀).1 ((h P₀).2.1 ▸ he))
  have ht : ∀ r ∈ (2340 : ℕ).divisors, primeSylowIncidenceConditions 5 16380 7 r →
      ¬ 4 ∣ 16380 / r → r = 78 ∨ r = 260 ∨ r = 1170 := by decide +kernel
  rcases ht _ (h P₀).2.2.1 (h P₀).2.2.2 h4 with hr | hr | hr
  · obtain ⟨hm, hd, _⟩ := order1680_prime_sylow_centralizer_arithmetic hns P₀ (h P₀).1
    rw [(h P₀).2.1, hr] at hm
    have h5 : 5 ∣ Nat.card (centralizer (P₀ : Set G)) * Nat.card P₀.toSubgroup.normalizerMonoidHom.range :=
      hm ▸ (by decide : 5 ∣ 16380 / 78)
    exact (seven_centralizer_no_five hG hns P₀ (h P₀).1
      ((Nat.prime_five.dvd_mul.mp h5).resolve_right fun he => (by decide : ¬ 5 ∣ 6) (he.trans hd))).elim
  · left; refine ⟨hr, fun P => ?_⟩
    apply centralizer_eq_of_test (n := 63) hG hns P (h P).1
      (by simpa only [hr] using (h P).2.1) (by decide)
    decide +kernel
  · right; refine ⟨hr, fun P => ?_⟩
    apply centralizer_eq_of_test (n := 14) hG hns P (h P).1
      (by simpa only [hr] using (h P).2.1) (by decide)
    decide +kernel

end Erdos1160.Order16380
