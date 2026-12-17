module

public import Erdos1160.SeedFourteenAdditionalIncidenceRows
import all Erdos1160.SeedFourteenAdditionalIncidenceRows
import all Erdos1160.PrimeSylowNormalizerIncidence
import all Erdos1160.Order1980Simple
import all Erdos1160.SmallProperSylowFiveSquare
import Mathlib.RingTheory.ZMod.UnitsCyclic

public section

open Subgroup Finset

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem prime_divides_involution_centralizer {G : Type} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] [Fact (Nat.Prime 2)] (P : Sylow p G) (hp : Nat.card P = p)
    (hn : Nat.card (normalizer (P : Set G)) = 2 ^ 2 * p) (ho : ¬ 2 ∣ p)
    (hfour : ∀ x : G, orderOf x ≠ 4) :
    ∃ t : G, orderOf t = 2 ∧ p ∣ Nat.card (centralizer ({t} : Set G)) := by
  let N := normalizer (P : Set G)
  let R : Sylow 2 N := default
  have hR : Nat.card R = 4 := (sylow_card_index_of_card_eq_prime_pow_mul R hn ho).1
  let f := P.toSubgroup.normalizerMonoidHom.comp R.toSubgroup.subtype
  have hker : f.ker ≠ ⊥ := by
    intro h
    let : IsCyclic P := isCyclic_of_prime_card hp
    have hU : IsCyclic (ZMod (Nat.card P))ˣ := by rw [hp]; exact ZMod.isCyclic_units_prime (Fact.out : p.Prime)
    let : IsCyclic (MulAut P) := (IsCyclic.mulAutMulEquiv P).isCyclic.mpr hU
    let : IsCyclic R := isCyclic_of_injective f (f.ker_eq_bot_iff.mp h)
    obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := R)
    exact hfour ((z : N) : G) ((Subgroup.orderOf_coe (z : N)).trans ((Subgroup.orderOf_coe z).trans
      ((orderOf_eq_card_of_forall_mem_zpowers hz).trans hR)))
  have hd : Nat.card f.ker ∣ 4 := hR ▸ f.ker.card_subgroup_dvd_card
  have h2 : 2 ∣ Nat.card f.ker := by
    have ht : ∀ d ∈ (4 : ℕ).divisors, d ≠ 1 → 2 ∣ d := by decide
    exact ht _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) (fun he => hker (Subgroup.card_eq_one.mp he))
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := f.ker) 2 h2
  let t : N := ((z : R) : N)
  have hmem : t ∈ P.toSubgroup.normalizerMonoidHom.ker := z.property
  rw [P.toSubgroup.normalizerMonoidHom_ker] at hmem
  have hle : P.toSubgroup ≤ centralizer ({(t : G)} : Set G) := fun x hx =>
    mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp hmem x hx)
  exact ⟨(t : G), (Subgroup.orderOf_coe t).trans ((Subgroup.orderOf_coe (z : R)).trans
    ((Subgroup.orderOf_coe z).trans hz)), hp ▸ card_dvd_of_le hle⟩

theorem nonsolvable_zero_13572 : gWith (fun G => ¬ Group.IsSolvable G) 13572 = 0 := by
  apply zero_of_additional_exclusions (by decide) {13572} (by decide +kernel)
  intro G _ hns hg
  have hG := mem_singleton.mp hg
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let : Fact (Nat.Prime 29) := ⟨by decide⟩
  have hfour (x : G) : orderOf x ≠ 4 := by
    intro hx
    let T : Sylow 2 G := Sylow.ofCard (zpowers x) (by rw [Nat.card_zpowers, hx, hG]; decide +kernel)
    obtain ⟨hT, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul T (a := 2) (k := 3393) hG (by decide)
    have hcyc : IsCyclic T := isCyclic_zpowers x
    exact noncentral_sylow_normalizer_of_simple T (by omega) (by omega)
      (hcyc.normalizer_le_centralizer (by rw [hG]; decide))
  have hloc {p a r : ℕ} [Fact p.Prime] (P : Sylow p G) (hn : 13572 = p * a) (ha : ¬ p ∣ a)
      (ht : ∀ s ∈ a.divisors, primeSylowIncidenceConditions 1 13572 p s → s = r)
      (he : 13572 / r = 2 ^ 2 * p) (ho : ¬ 2 ∣ p) :
      ∃ t : G, orderOf t = 2 ∧ p ∣ Nat.card (centralizer ({t} : Set G)) := by
    obtain ⟨hP, hN, hs, hc⟩ := actual_incidence_conditions 1 (by decide : 2 < 13572) hG hn ha hns P
    rw [ht _ hs hc, he] at hN
    exact prime_divides_involution_centralizer P hP hN ho hfour
  obtain ⟨t, ht, h13⟩ := hloc (p := 13) (a := 1044) (r := 261) default (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide)
  obtain ⟨u, hu, h29⟩ := hloc (p := 29) (a := 468) (r := 117) default (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide)
  let T : Sylow 2 G := default
  obtain ⟨hT, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul T (a := 2) (k := 3393) hG (by decide)
  have hf := isConj_of_orderOf_eq_two_of_noncentral_sylow_four T hT
    (noncentral_sylow_normalizer_of_simple T (by omega) (by omega)) hu ht
  rw [card_centralizer_eq_of_isConj hf] at h29
  let C := centralizer ({t} : Set G)
  have h2 : 2 ∣ Nat.card C := ht ▸ C.orderOf_dvd_natCard (show t ∈ C from mem_centralizer_singleton_iff.mpr rfl)
  have hd : 754 ∣ Nat.card C := (by decide : Nat.Coprime 26 29).mul_dvd_of_dvd_of_dvd
    ((by decide : Nat.Coprime 2 13).mul_dvd_of_dvd_of_dvd h2 h13) h29
  have hproper : C ≠ ⊤ := by
    intro htop
    have hz : t ∈ center G := mem_center_iff.mpr fun g => mem_centralizer_singleton_iff.mp
      (show g ∈ C from htop ▸ mem_top _)
    let : (zpowers t).Normal := normal_of_le_center (zpowers_le.mpr hz)
    have hc := (Nat.card_zpowers t).trans ht
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (zpowers t) with h | h
    · rw [h, card_bot] at hc
      contradiction
    · rw [h, card_top, hG] at hc
      contradiction
  have hsmall := card_lt_of_factorial_index_bound (G := G) (k := 28) (b := 754)
    (by rw [hG]; decide +kernel) (by rw [hG]; decide) C hproper
  exact (Nat.not_le_of_lt hsmall) (Nat.le_of_dvd Nat.card_pos hd)

end Erdos1160.SeedFourteen
