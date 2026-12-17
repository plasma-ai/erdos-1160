module

public import Erdos1160.Order13800PermutationDegree
import all Erdos1160.SimplePrimeGenerationRank

public section

open Subgroup Finset
namespace Erdos1160.SeedThirteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem order13800_generators (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 13800) :
    ∃ z t : G, orderOf z = 23 ∧ orderOf t = 2 ∧ zpowers z ⊔ zpowers t = ⊤ := by
  classical
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let P : Sylow 23 G := default
  have hP : Nat.card P = 23 := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 600) hG (by decide)).1
  let N := normalizer (P : Set G)
  have hn : N ≠ ⊤ := by
    intro hn
    let : P.toSubgroup.Normal := normalizer_eq_top_iff.mp hn
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup with h | h
    · rw [h,card_bot] at hP
      contradiction
    · rw [h,card_top,hG] at hP
      contradiction
  obtain ⟨v,hv⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (hG ▸ (by decide : 2 ∣ 13800))
  obtain ⟨t,ht,htN⟩ := prime_order_outside Nat.prime_two v hv N hn
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G := P) 23 (by rw [hP])
  have hzg : orderOf (z : G) = 23 := (orderOf_coe z).trans hz
  have hzp : zpowers (z : G) = P.toSubgroup := eq_of_le_of_card_ge (zpowers_le.mpr z.property)
    (by rw [Nat.card_zpowers,hzg,hP])
  refine ⟨z,t,hzg,ht,?_⟩
  rw [hzp]
  let H := P.toSubgroup ⊔ zpowers t
  change H = ⊤
  by_contra he
  let U := P.subtype (show P.toSubgroup ≤ H from le_sup_left)
  have hU : Nat.card U = 23 := (Nat.card_congr (subgroupOfEquivOfLe (show P.toSubgroup ≤ H from le_sup_left)).toEquiv).trans hP
  have hgt : 1 < Nat.card (Sylow 23 H) := by
    by_contra! h
    let : Subsingleton (Sylow 23 H) := Finite.card_le_one_iff_subsingleton.mp h
    let : U.toSubgroup.Normal := U.normal_of_subsingleton
    have hH : H ≤ normalizer (P : Set G) := (normal_subgroupOf_iff_le_normalizer (show P.toSubgroup ≤ H from le_sup_left)).mp
      (show U.toSubgroup.Normal from inferInstance)
    exact htN (hH ((show zpowers t ≤ H from le_sup_right) (mem_zpowers t)))
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    (fun hh => he (top_le_iff.mp (hh ▸ H.normalCore_le)))
  have hfac := card_core_quotient_dvd_factorial H
  rw [← Subgroup.index_eq_card,hcore,Subgroup.index_bot,hG,H.index_eq_card_div,hG] at hfac
  have hpdiv : 23 ∣ Nat.card H := hU ▸ U.toSubgroup.card_subgroup_dvd_card
  have hindex : U.index = Nat.card H / 23 := by rw [Subgroup.index_eq_card_div,hU]
  have htest : ∀ d ∈ socleFactoredDivisors 13800, 23 ∣ d → d < 13800 →
      (13800 / d ≤ 32 → 13800 ∣ (13800 / d).factorial) →
      ∀ r ∈ socleFactoredDivisors (d / 23), 1 < r → r ≡ 1 [MOD 23] → d = 552 ∧ r = 24 := by decide +kernel
  obtain ⟨hH,hr⟩ := htest _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr
    ⟨hG ▸ H.card_subgroup_dvd_card,by decide⟩) hpdiv ((card_lt_of_lt (lt_top_iff_ne_top.mpr he)).trans_eq
    (card_top.trans hG)) (fun _ => hfac) _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr
      ⟨hindex ▸ U.card_dvd_index, hindex ▸ U.toSubgroup.index_ne_zero_of_finite⟩) hgt (card_sylow_modEq_one 23 H)
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3 := card_le_prime_mul_card_prime_singular (G := H) (p := 3) (fun Q =>
    (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 184) hH (by decide)).1)
  have h23 := sylow_card_mul_pred_le_card_orderOf (p := 23) (G := H) (fun Q =>
    (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 24) hH (by decide)).1)
  let B : Set H := {x | orderOf x = 23}
  let C : Set H := {x | 3 ∣ orderOf x}
  have hBC : Disjoint B C := Set.disjoint_left.mpr fun x (h : orderOf x = 23) (h' : 3 ∣ orderOf x) =>
    (by decide : ¬ 3 ∣ 23) (h ▸ h')
  have hlim := Set.ncard_le_ncard (Set.subset_univ (B ∪ C))
  rw [Set.ncard_union_eq hBC,Set.ncard_univ,hH] at hlim
  change Nat.card H ≤ 3 * C.ncard at h3
  change Nat.card (Sylow 23 H) * (23 - 1) ≤ B.ncard at h23
  rw [hH] at h3
  rw [hr] at h23
  omega

end Erdos1160.SeedThirteen
