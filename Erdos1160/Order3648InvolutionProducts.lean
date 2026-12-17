module

public import Erdos1160.Order3648Reflection
public import Erdos1160.TwoInvolutions
import all Erdos1160.Order1040InvolutionIncidence
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Products of conjugate involutions at order 3648
-/

@[expose] public section

open Finset Subgroup MulAction

namespace Erdos1160

private theorem exists_fixed_sylow_of_product {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hP : ∀ P : Sylow p G, Nat.card P = p) (t u : G)
    (ht : t * t = 1) (hu : u * u = 1) (hp : p ∣ orderOf (t * u)) :
    ∃ Q : Sylow p G, Q ∈ fixedBy (Sylow p G) t ∧ t * u ∈ centralizer (Q : Set G) := by
  let v := t * u
  let a := v ^ (orderOf v / p)
  have ha : orderOf a = p := orderOf_pow_orderOf_div (orderOf_pos v).ne' hp
  let D := zpowers a
  have hD : Nat.card D = p := (Nat.card_zpowers a).trans ha
  have hpg : IsPGroup p D := IsPGroup.of_card (n := 1) (by rwa [pow_one])
  obtain ⟨Q, hle⟩ := hpg.exists_le_sylow
  have he : D = Q.toSubgroup := eq_of_le_of_card_ge hle (by rw [hD, hP Q])
  have hui : u⁻¹ = u := inv_eq_iff_mul_eq_one.mpr hu
  have hiv : MulAut.conj t v = v⁻¹ := by
    change t * (t * u) * t⁻¹ = (t * u)⁻¹
    rw [← mul_assoc t t u, ht, one_mul, mul_inv_rev, hui]
  have hia : MulAut.conj t a = a⁻¹ := by
    change MulAut.conj t (v ^ _) = (v ^ _)⁻¹
    rw [map_pow, hiv, inv_pow]
  have htD : t ∈ normalizer (D : Set G) := by
    apply mem_normalizer_iff_map_conj_eq.mpr
    rw [show D = zpowers a from rfl, MonoidHom.map_zpowers]
    change zpowers (MulAut.conj t a) = zpowers a
    rw [hia, zpowers_inv]
  have hvD : v ∈ centralizer (D : Set G) := by
    rw [show D = zpowers a from rfl, zpowers_eq_closure, centralizer_closure]
    apply mem_centralizer_singleton_iff.mpr
    exact (Commute.self_pow v _).eq
  refine ⟨Q, mem_fixedBy.mpr (Sylow.smul_eq_iff_mem_normalizer.mpr ?_), ?_⟩
  · exact (congrArg (fun K : Subgroup G => t ∈ normalizer (K : Set G)) he).mp htD
  · exact (congrArg (fun K : Subgroup G => v ∈ centralizer (K : Set G)) he).mp hvD

private theorem card_sigma_centralizer_le {G : Type*} [Group G] [Finite G]
    {p b : ℕ} (t : G) (h : ∀ Q : fixedBy (Sylow p G) t,
      Nat.card (centralizer (Q.val : Set G)) ≤ b) :
    Nat.card (Σ Q : fixedBy (Sylow p G) t, centralizer (Q.val : Set G)) ≤
      Nat.card (fixedBy (Sylow p G) t) * b := by
  classical
  let : Fintype (fixedBy (Sylow p G) t) := Fintype.ofFinite _
  rw [Nat.card_sigma]
  refine (sum_le_sum fun i _ => h i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  rfl

/-- The conjugacy-class estimate from the fixed coset and the fixed Sylow rows. -/
theorem order3648_card_conjugates_le_of_fixed_sylow {G : Type} [Group G] [Finite G]
    [Fact (Nat.Prime 3)] [Fact (Nat.Prime 19)] (hG : Nat.card G = 3648)
    (t : G) (ht : orderOf t = 2) (S : Subgroup G) (hS : Nat.card S = 64)
    (hsub : ∀ H : Subgroup G, IsPGroup 2 H → t ∈ H → H ≤ S)
    (hfix19 : Nat.card (fixedBy (Sylow 19 G) t) = 4)
    (hfix3 : Nat.card (fixedBy (Sylow 3 G) t) ≤ 8)
    (hC19 : ∀ Q : fixedBy (Sylow 19 G) t, Nat.card (centralizer (Q.val : Set G)) ≤ 38)
    (hC3 : ∀ Q : fixedBy (Sylow 3 G) t, Nat.card (centralizer (Q.val : Set G)) ≤ 24) :
    Nat.card (conjugatesOf t) ≤ 408 := by
  classical
  let C (p : ℕ) := Σ Q : fixedBy (Sylow p G) t, centralizer (Q.val : Set G)
  let code := S ⊕ (C 19 ⊕ C 3)
  let read (p : ℕ) (c : C p) : G := t⁻¹ * (c.2 : G)
  let decode : code → G := Sum.elim Subtype.val (Sum.elim (read 19) (read 3))
  have h19 (P : Sylow 19 G) : Nat.card P = 19 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 192) hG (by decide)).1
  have h3 (P : Sylow 3 G) : Nat.card P = 3 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 1216) hG (by decide)).1
  have htt : t * t = 1 := by simpa only [pow_two, ht] using (pow_orderOf_eq_one t)
  have cover (u : conjugatesOf t) : ∃ c : code, decode c = u := by
    have hu : orderOf (u : G) = 2 := (order1040_conj_orderOf u.property).trans ht
    have huu : (u : G) * u = 1 := by simpa only [pow_two, hu] using (pow_orderOf_eq_one (u : G))
    by_cases hq : 19 ∣ orderOf (t * u)
    · obtain ⟨Q, hf, hc⟩ := exists_fixed_sylow_of_product h19 t u htt huu hq
      exact ⟨Sum.inr (Sum.inl ⟨⟨Q, hf⟩, ⟨t * u, hc⟩⟩), inv_mul_cancel_left t u⟩
    by_cases hr : 3 ∣ orderOf (t * u)
    · obtain ⟨Q, hf, hc⟩ := exists_fixed_sylow_of_product h3 t u htt huu hr
      exact ⟨Sum.inr (Sum.inr ⟨⟨Q, hf⟩, ⟨t * u, hc⟩⟩), inv_mul_cancel_left t u⟩
    let H := closure ({t, (u : G)} : Set G)
    have hd := hG ▸ orderOf_dvd_natCard (t * (u : G))
    have cert : ∀ k ∈ (3648 : ℕ).divisors, ¬ 19 ∣ k → ¬ 3 ∣ k → k ∣ 64 := by decide +kernel
    have hk := cert _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hq hr
    have h128 : Nat.card H ∣ 2 ^ 7 :=
      (card_closure_two_involutions_dvd t u htt huu).trans (Nat.mul_dvd_mul_left 2 hk)
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h128
    have hpg : IsPGroup 2 H := IsPGroup.of_card hj
    have hle := hsub H hpg (subset_closure (Set.mem_insert _ _))
    exact ⟨Sum.inl ⟨u, hle (subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩, rfl⟩
  let pick (u : conjugatesOf t) := Classical.choose (cover u)
  have hpick : Function.Injective pick := by
    intro u v he
    exact Subtype.ext (((Classical.choose_spec (cover u)).symm.trans
      (congrArg decode he)).trans (Classical.choose_spec (cover v)))
  have hcode := Nat.card_le_card_of_injective pick hpick
  have hA := card_sigma_centralizer_le t hC19
  have hB := card_sigma_centralizer_le t hC3
  change Nat.card (C 19) ≤ _ at hA
  change Nat.card (C 3) ≤ _ at hB
  change Nat.card (conjugatesOf t) ≤ Nat.card (S ⊕ (C 19 ⊕ C 3)) at hcode
  rw [Nat.card_sum, Nat.card_sum, hS] at hcode
  rw [hfix19] at hA
  omega

end Erdos1160
