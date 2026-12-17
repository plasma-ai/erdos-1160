module

public import Erdos1160.PrimeSylowNormalizerIncidence
public import Erdos1160.Order1680SimpleNormalizers
public import Erdos1160.SylowMarkedTwoGenerators
import all Erdos1160.PrimeSylowNormalizerIncidence

@[expose] public section

open Equiv Subgroup MulAction

namespace Erdos1160.Order7920

private theorem nonsolvable (G : FiniteGrp.{0}) [IsSimpleGroup G] (hg : Nat.card G = 7920) :
    ¬ Group.IsSolvable G := by
  intro hh
  let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr hh)
  have hp : (Nat.card G).Prime := IsSimpleGroup.prime_card
  have he := (Nat.dvd_prime (hg ▸ hp)).mp (by decide : 2 ∣ 7920)
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem eleven (G : FiniteGrp.{0}) [IsSimpleGroup G] (hg : Nat.card G = 7920) (P : Sylow 11 G) :
    Nat.card P = 11 ∧ Nat.card (Sylow 11 G) = 144 ∧ Nat.card (normalizer (P : Set G)) = 55 ∧
      Nat.card (centralizer (P : Set G)) = 11 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨hp,hm,hr,hc⟩ := actual_incidence_conditions 10 (by decide : 2 < 7920) hg
    (by decide : 7920 = 11 * 720) (by decide) (nonsolvable G hg) P
  have test : ∀ i ∈ (720 : ℕ).divisors, primeSylowIncidenceConditions 10 7920 11 i → i = 144 := by decide +kernel
  have hh := test _ hr hc
  rw [hh] at hm
  change Nat.card (normalizer (P : Set G)) = 55 at hm
  obtain ⟨ha,hb,hd⟩ := order1680_prime_sylow_centralizer_arithmetic (nonsolvable G hg) P hp
  rw [hm] at ha
  let m := Nat.card P.toSubgroup.normalizerMonoidHom.range
  have hmd : m ∣ 55 := ha ▸ dvd_mul_left _ _
  have htest : ∀ i ∈ (55 : ℕ).divisors, i ∣ 10 → 1 < i → i = 5 := by decide +kernel
  have he := htest _ (Nat.mem_divisors.mpr ⟨hmd,by decide⟩) hb hd
  change Nat.card (centralizer (P : Set G)) * m = 55 at ha
  rw [he] at ha
  exact ⟨hp,hh,hm,by omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem five (G : FiniteGrp.{0}) [IsSimpleGroup G] (hg : Nat.card G = 7920) (Q : Sylow 5 G) :
    Nat.card Q = 5 ∧ (Nat.card (Sylow 5 G) = 66 ∨ Nat.card (Sylow 5 G) = 396) ∧
      2 ∣ Nat.card (normalizer (Q : Set G)) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨hq,hm,hr,hc⟩ := actual_incidence_conditions 16 (by decide : 2 < 7920) hg
    (by decide : 7920 = 5 * 1584) (by decide) (nonsolvable G hg) Q
  have test : ∀ i ∈ (1584 : ℕ).divisors, primeSylowIncidenceConditions 16 7920 5 i → i = 66 ∨ i = 396 := by decide +kernel
  have hh := test _ hr hc
  refine ⟨hq,hh,?_⟩
  rcases hh with h | h <;> rw [hm,h] <;> decide

theorem generator_or_small_index (G : FiniteGrp.{0}) [IsSimpleGroup G] (hg : Nat.card G = 7920)
    (P : Sylow 11 G) (t : G) (ht : orderOf t = 2) :
    normalizer (P : Set G) ⊔ zpowers t = ⊤ ∨
      ∃ H : Subgroup G, H ≠ ⊤ ∧ H.index ≤ 12 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨hp,_,hm,_⟩ := eleven G hg P
  let M := normalizer (P : Set G)
  let H := M ⊔ zpowers t
  by_cases he : H = ⊤
  · exact Or.inl he
  refine Or.inr ⟨H,he,?_⟩
  have hMH : M ≤ H := le_sup_left
  have htH : t ∈ H := (show zpowers t ≤ H from le_sup_right) (mem_zpowers t)
  have hPH : P.toSubgroup ≤ H := Subgroup.le_normalizer.trans hMH
  let R := P.subtype hPH
  have hR : Nat.card R = 11 := (Nat.card_congr (subgroupOfEquivOfLe hPH).toEquiv).trans hp
  have hnum : 1 < Nat.card (Sylow 11 H) := by
    by_contra! h
    let : Subsingleton (Sylow 11 H) := Finite.card_le_one_iff_subsingleton.mp h
    let : R.toSubgroup.Normal := R.normal_of_subsingleton
    have hall : M.subgroupOf H = ⊤ := (subgroupOf_normalizer_eq hPH).trans R.toSubgroup.normalizer_eq_top
    have hv : (⟨t,htH⟩ : H) ∈ M.subgroupOf H := hall ▸ mem_top _
    have hd := M.orderOf_dvd_natCard (show t ∈ M from hv)
    rw [ht,hm] at hd
    exact (by decide : ¬ 2 ∣ 55) hd
  have hH := H.card_subgroup_dvd_card
  rw [hg] at hH
  have h55 : 55 ∣ Nat.card H := hm ▸ card_dvd_of_le hMH
  have h2 : 2 ∣ Nat.card H := ht ▸ H.orderOf_dvd_natCard htH
  have hr := R.card_dvd_index
  rw [R.toSubgroup.index_eq_card_div,hR] at hr
  have test : ∀ d ∈ (7920 : ℕ).divisors, 55 ∣ d → 2 ∣ d →
      (∃ k ∈ (d / 11).divisors, 1 < k ∧ k ≡ 1 [MOD 11]) → 7920 / d ≤ 12 := by decide +kernel
  rw [H.index_eq_card_div,hg]
  exact test _ (Nat.mem_divisors.mpr ⟨hH,by decide⟩) h55 h2
    ⟨_,Nat.mem_divisors.mpr ⟨hr,by rw [← hR,← R.toSubgroup.index_eq_card_div]; exact R.toSubgroup.index_ne_zero_of_finite⟩,
      hnum,card_sylow_modEq_one 11 H⟩

end Erdos1160.Order7920
