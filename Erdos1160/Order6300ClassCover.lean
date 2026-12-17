module

public import Erdos1160.Order6300LargeSeven
import Erdos1160.InvolutionPairClassBound

@[expose] public section

open Subgroup MulAction

namespace Erdos1160.SeedThirteen

private theorem exists_conj_mem_of_order_dvd {G : Type*} [Group G] [Finite G]
    {p a : ℕ} [Fact p.Prime] (P : Sylow p G) (x : G) (hx : orderOf x ∣ p ^ a) :
    ∃ g : G, MulAut.conj g x ∈ P.toSubgroup := by
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hx
  have hpg : IsPGroup p (zpowers x) := IsPGroup.of_card ((Nat.card_zpowers x).trans hk)
  obtain ⟨S, hS⟩ := hpg.exists_le_sylow
  obtain ⟨g, hg⟩ := exists_smul_eq G S P
  refine ⟨g, ?_⟩
  rw [← congrArg Sylow.toSubgroup hg]
  exact Subgroup.mem_map.mpr ⟨x, hS (mem_zpowers x), rfl⟩

private theorem conj_power_in_sylow {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (x : G) (hx : p ∣ orderOf x) :
    ∃ g : G, ∃ z ∈ P.toSubgroup, orderOf z = p ∧ Commute (MulAut.conj g x) z := by
  let y := x ^ (orderOf x / p)
  have hy : orderOf y = p := orderOf_pow_orderOf_div (orderOf_pos x).ne' hx
  obtain ⟨g, hg⟩ := exists_conj_mem_of_order_dvd (a := 1) P y (by rw [hy, pow_one])
  exact ⟨g, MulAut.conj g y, hg, ((MulAut.conj g).orderOf_eq y).trans hy,
    (Commute.self_pow x _).map (MulAut.conj g).toMonoidHom⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem order6300_conjugacy_cover (G : FiniteGrp.{0}) (hG : Nat.card G = 6300)
    (P : Sylow 5 G) (T : Sylow 3 G) (Q : Sylow 7 G) (t : G)
    (hn : Nat.card (Sylow 5 G) = 126)
    (hti : ∀ R : Sylow 5 G, R ≠ P → P.toSubgroup ⊓ R.toSubgroup = ⊥)
    (hfus : ∀ y : G, orderOf y = 2 → IsConj t y) (x : G) :
    (∃ a : centralizer ({t} : Set G), IsConj x (a : G)) ∨
    (∃ a : P, a ≠ 1 ∧ IsConj x (a : G)) ∨
    (∃ a : T, IsConj x (a : G)) ∨
    (∃ a : centralizer (Q : Set G), 7 ∣ orderOf (a : G) ∧ IsConj x (a : G)) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  by_cases h2 : 2 ∣ orderOf x
  · let z := x ^ (orderOf x / 2)
    have hz : orderOf z = 2 := orderOf_pow_orderOf_div (orderOf_pos x).ne' h2
    obtain ⟨g, hg⟩ := isConj_iff.mp (hfus z hz).symm
    have hh := (Commute.self_pow x (orderOf x / 2)).map (MulAut.conj g).toMonoidHom
    change Commute (MulAut.conj g x) (MulAut.conj g z) at hh
    change MulAut.conj g z = t at hg
    rw [hg] at hh
    exact Or.inl ⟨⟨MulAut.conj g x, mem_centralizer_singleton_iff.mpr hh.eq⟩, isConj_iff.mpr ⟨g, rfl⟩⟩
  by_cases h5 : 5 ∣ orderOf x
  · obtain ⟨g, z, hz, horder, hcomm⟩ := conj_power_in_sylow P x h5
    let y := MulAut.conj g x
    have hzn : z ≠ 1 := by intro he; rw [he, orderOf_one] at horder; contradiction
    have hfix : y • P = P := by
      by_contra hn
      have hz' : z ∈ (y • P).toSubgroup := by
        apply Subgroup.mem_map.mpr
        exact ⟨z, hz, by change y * z * y⁻¹ = z; rw [hcomm.eq, mul_inv_cancel_right]⟩
      have hi : z ∈ P.toSubgroup ⊓ (y • P).toSubgroup := ⟨hz, hz'⟩
      exact hzn (mem_bot.mp (hti _ hn ▸ hi))
    have hN := (normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer, hn, hG] at hN
    have hd : orderOf x ∣ 50 := by
      have hy : y ∈ normalizer (P : Set G) := Sylow.smul_eq_iff_mem_normalizer.mp hfix
      have hh := (normalizer (P : Set G)).orderOf_dvd_natCard hy
      rwa [show orderOf y = orderOf x from (MulAut.conj g).orderOf_eq x,
        show Nat.card (normalizer (P : Set G)) = 50 by omega] at hh
    have ht : ∀ d ∈ socleFactoredDivisors 50, ¬ 2 ∣ d → d ∣ 25 := by decide +kernel
    have hx := ht _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩) h2
    obtain ⟨a, ha⟩ := exists_conj_mem_of_order_dvd (a := 2) P x hx
    have he : (⟨MulAut.conj a x, ha⟩ : P) ≠ 1 := by
      intro he
      have hval : MulAut.conj a x = 1 := congrArg Subtype.val he
      have hone := (MulAut.conj a).orderOf_eq x
      rw [hval, orderOf_one] at hone
      exact (by decide : ¬ 5 ∣ 1) (hone.symm ▸ h5)
    exact Or.inr (Or.inl ⟨⟨_, ha⟩, he, isConj_iff.mpr ⟨a, rfl⟩⟩)
  by_cases h7 : 7 ∣ orderOf x
  · obtain ⟨g, z, hz, ho, hc⟩ := conj_power_in_sylow Q x h7
    have hQ : Nat.card Q = 7 := (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 900) hG (by decide)).1
    have he : zpowers z = Q.toSubgroup := eq_of_le_of_card_ge (zpowers_le.mpr hz) (by rw [Nat.card_zpowers, ho, hQ])
    have hm : MulAut.conj g x ∈ centralizer (Q : Set G) := by
      change MulAut.conj g x ∈ centralizer (Q.toSubgroup : Set G)
      rw [← he, zpowers_eq_closure, centralizer_closure]
      exact mem_centralizer_singleton_iff.mpr hc.eq
    exact Or.inr (Or.inr (Or.inr ⟨⟨_, hm⟩, ((MulAut.conj g).orderOf_eq x) ▸ h7, isConj_iff.mpr ⟨g, rfl⟩⟩))
  have ht : ∀ d ∈ socleFactoredDivisors 6300, ¬ 2 ∣ d → ¬ 5 ∣ d → ¬ 7 ∣ d → d ∣ 9 := by decide +kernel
  have hd := ht _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hG ▸ orderOf_dvd_natCard x, by decide⟩) h2 h5 h7
  obtain ⟨a, ha⟩ := exists_conj_mem_of_order_dvd (a := 2) T x hd
  exact Or.inr (Or.inr (Or.inl ⟨⟨_, ha⟩, isConj_iff.mpr ⟨a,rfl⟩⟩))

end Erdos1160.SeedThirteen
