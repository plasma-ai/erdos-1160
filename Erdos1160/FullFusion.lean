module

public import Erdos1160.SmallDegree
import all Erdos1160.PrimeSylowNormalizerIncidence

/-!
# Forcing fusion of all nonidentity elements of a prime Sylow subgroup
-/

@[expose] public section

open Finset Subgroup Erdos1160.SeedThirteen Erdos1160.SeedFifteen

namespace Erdos1160.CharacterRows

def FullFusion (n p a : ℕ) (B : Finset ℕ) : Prop :=
  ∀ r ∈ socleFactoredDivisors a, primeSylowIncidenceConditions 10 n p r →
    ∀ b ∈ socleFactoredDivisors (p - 1), 1 < b → p * b ∣ n / r →
      b = p - 1 ∧ n / r / (p * b) ∈ B ∨ ¬ characterChoice n p r b 1 0

instance (n p a : ℕ) (B : Finset ℕ) : Decidable (FullFusion n p a B) := by
  unfold FullFusion
  infer_instance

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]

theorem FullFusion.normalizer {n a : ℕ} {B : Finset ℕ} (htest : FullFusion n p a B)
    (hn : 2 < n) (h₂ : 2 ∣ n) (he : n = p * a) (hna : ¬ p ∣ a)
    (hG : Nat.card G = n) (hns : ¬ Group.IsSolvable G) (P : Sylow p G) :
    Nat.card P = p ∧ ∃ c ∈ B, Nat.card (centralizer (P : Set G)) = p * c ∧
      Nat.card (Subgroup.normalizer (P : Set G)) = p * c * (p - 1) := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨hP, hN, hr, hcond⟩ := actual_incidence_conditions 10 hn hG he hna hns P
  let r := Nat.card (Sylow p G)
  obtain ⟨b, c, ht, hdiv, hsize, hC, v, s, h, D, E, hs, hve, hne, hk, hE, hnorm, hw,
    _, _, _, _, _, _, hres⟩ :=
    prime_character_constraints hns P hP
  have hn' : n / r = c * (p * b) := by
    rw [← hN, hsize]
    ac_rfl
  have hpt : 0 < p * b := Nat.mul_pos hp.pos (by omega)
  have hval : n / r / (p * b) = c := by rw [hn', Nat.mul_div_cancel _ hpt]
  rw [hG] at hres
  have hb : b ∈ socleFactoredDivisors (p - 1) := by
    rw [socleFactoredDivisors_eq]
    exact Nat.mem_divisors.mpr ⟨hdiv, (Nat.sub_pos_of_lt hp.one_lt).ne'⟩
  have hd : p * b ∣ n / r := hn' ▸ dvd_mul_left _ _
  have hc : characterChoice n p r b 1 0 := by
    refine ⟨ht, hd, ?_⟩
    rw [hval]
    have hone : (Irr.one : Irr G).degreeNat = 1 := by
      have h : ((Irr.one : Irr G).degreeNat : ℂ) = 1 := by
        rw [← Irr.degreeNat_spec]
        exact Irr.one_apply _
      exact_mod_cast h
    refine characterSearch_of_rows hp ht Irr.degreeNat Irr.one hone ?_ ?_ v s h D 1 E hs hve hne
      hk (.inr (one_dvd _)) hE hnorm hw (hres 0 (.inl rfl))
    · intro z hz
      apply mem_degreeTable (by omega)
      rw [← hG]
      exact degree_bounds hns (hG ▸ h₂) z hz
    · rw [← hG]
      have hsum := Irr.sum_sq_degree (G := G)
      simp only [Irr.degreeNat_spec] at hsum
      exact_mod_cast hsum
  obtain ⟨heq, hc'⟩ := (htest r (by rwa [socleFactoredDivisors_eq]) hcond
    b hb ht hd).resolve_right (not_not.mpr hc)
  rw [hval] at hc'
  exact ⟨hP, c, hc', hC, by rw [hsize, heq]⟩

omit [IsSimpleGroup G] in
/-- If the chosen involution commutes with an element of order p,
choose a Sylow subgroup containing that element. -/
theorem select_sylow (h₂ : 2 ∣ Nat.card G) (hn : p ∣ Nat.card G) :
    ∃ (t : G) (P : Sylow p G), orderOf t = 2 ∧
      (Nat.card P = p → ¬ 2 ∣ Nat.card (centralizer (P : Set G)) →
        p ∣ Nat.card (ConjClasses.mk t).carrier) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 h₂
  by_cases hu : p ∣ Nat.card (ConjClasses.mk t).carrier
  · exact ⟨t, default, ht, fun _ _ => hu⟩
  · rw [← ConjClasses.nat_card_carrier_mul_card_centralizer t] at hn
    have hd := ((Fact.out : p.Prime).dvd_mul.mp hn).resolve_left hu
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := centralizer ({t} : Set G)) p hd
    have ho : orderOf x.val = p := (Subgroup.orderOf_coe x).trans hx
    have hX : IsPGroup p (zpowers x.val) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, ho, pow_one])
    obtain ⟨P, hle⟩ := hX.exists_le_sylow
    refine ⟨t, P, ht, fun hP he => ?_⟩
    have hgen := eq_of_le_of_card_ge hle (by rw [hP, Nat.card_zpowers, ho])
    have hc : t ∈ centralizer (P : Set G) := by
      change t ∈ centralizer ((P : Subgroup G) : Set G)
      rw [← hgen, zpowers_eq_closure, centralizer_closure]
      exact mem_centralizer_singleton_iff.mpr (mem_centralizer_singleton_iff.mp x.property).symm
    have h := (centralizer (P : Set G)).orderOf_dvd_natCard hc
    rw [ht] at h
    exact (he h).elim

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem full_17640 : FullFusion 17640 5 3528 {2, 7} := by decide +kernel
theorem full_22680 : FullFusion 22680 5 4536 {9, 14} := by decide +kernel
theorem full_24192 : FullFusion 24192 7 3456 {2, 9} := by decide +kernel

end Erdos1160.CharacterRows
