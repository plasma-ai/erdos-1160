module

public import Erdos1160.Order2520SimpleResidual
import all Erdos1160.Order1260SimpleDivisors
import all Erdos1160.Order1040SylowFixedPoints

/-!
# Sylow five and seven fusion at order 2520
-/

@[expose] public section

open Subgroup Equiv MulAction

namespace Erdos1160

private theorem prime_sylow_commuting_subgroup_of_dvd_normalizer
    {G : Type*} [Group G] [Finite G] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (P : Sylow p G) (hP : Nat.card P = p) (hq : q ∣ Nat.card (normalizer (P : Set G)))
    (hcop : ¬ q ∣ p - 1) :
    ∃ D : Subgroup G, Nat.card D = q ∧ D ≤ centralizer (P : Set G) := by
  let f := P.toSubgroup.normalizerMonoidHom
  let C := centralizer (P : Set G)
  let : IsCyclic P := isCyclic_of_prime_card hP
  have hAut : Nat.card (MulAut P) = p - 1 := by
    rw [IsCyclic.card_mulAut, hP, Nat.totient_prime (Fact.out : p.Prime)]
  have him : Nat.card f.range ∣ p - 1 := hAut ▸ f.range.card_subgroup_dvd_card
  have hker : Nat.card f.ker = Nat.card C := by
    change Nat.card P.toSubgroup.normalizerMonoidHom.ker = _
    rw [Subgroup.normalizerMonoidHom_ker]
    exact Nat.card_congr (subgroupOfEquivOfLe (centralizer_le_normalizer (P : Set G))).toEquiv
  have he := card_ker_mul_card_range f
  have hd : q ∣ Nat.card f.ker * Nat.card f.range := he.symm ▸ hq
  have hC : q ∣ Nat.card C := hker ▸ ((Fact.out : q.Prime).dvd_mul.mp hd).resolve_right
    (fun h => hcop (h.trans him))
  obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime (G := C) q (n := 1) (by simpa using hC)
  refine ⟨K.map C.subtype,
    (card_map_of_injective C.subtype_injective).trans (by simpa using hK), ?_⟩
  rintro _ ⟨z, _, rfl⟩
  exact z.property

/-- With 120 Sylow seven subgroups, only 21 or 126 Sylow five subgroups remain. -/
theorem order2520_sylow_five_cases_of_seven_count_120 {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] (hns : ¬ Group.IsSolvable G) (hG : Nat.card G = 2520)
    (h120 : Nat.card (Sylow 7 G) = 120) :
    Nat.card (Sylow 5 G) = 21 ∨ Nat.card (Sylow 5 G) = 126 := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let Q : Sylow 5 G := default
  have hQ (T : Sylow 5 G) : Nat.card T = 5 ∧ T.index = 504 :=
    sylow_card_index_of_card_eq_prime_pow_mul T (a := 1) (k := 504) hG (by decide)
  let M := normalizer (Q : Set G)
  have hprod : Nat.card M * Nat.card (Sylow 5 G) = 2520 := by
    rw [Q.card_eq_index_normalizer]
    exact M.card_mul_index.trans hG
  have h1 : Nat.card (Sylow 5 G) ≠ 1 := fun h => false_of_unique_prime_sylow hns Q (hQ Q).1 h
  have h6 : Nat.card (Sylow 5 G) ≠ 6 := by
    intro h
    have hd := card_dvd_of_injective _ (simple_sylow_action_injective (fun T => (hQ T).1)
      (by rw [h]; decide))
    rw [Nat.card_perm, h, hG] at hd
    exact (by decide : ¬ 2520 ∣ (6 : ℕ).factorial) hd
  have h56 : Nat.card (Sylow 5 G) ≠ 56 := by
    intro h
    rw [h] at hprod
    have hM : Nat.card M = 45 := by omega
    exact false_of_coprime_prime_sylow_normalizer hns Q (hQ Q).1 (by rw [hM]; decide)
  have h36 : Nat.card (Sylow 5 G) ≠ 36 := by
    intro h
    rw [h] at hprod
    have hM : Nat.card M = 70 := by omega
    obtain ⟨D, hD, hDC⟩ := prime_sylow_commuting_subgroup_of_dvd_normalizer Q (hQ Q).1
      (q := 7) (by rw [hM]; decide) (by decide)
    let P : Sylow 7 G := Sylow.ofCard D (by rw [hD, hG]; decide +kernel)
    have hQN : Q.toSubgroup ≤ normalizer (P : Set G) :=
      (le_centralizer_iff.mp hDC).trans (centralizer_le_normalizer _)
    let N := normalizer (P : Set G)
    have h7prod : Nat.card N * Nat.card (Sylow 7 G) = 2520 := by
      rw [P.card_eq_index_normalizer]
      exact N.card_mul_index.trans hG
    rw [h120] at h7prod
    have hN : Nat.card N = 21 := by omega
    have hd : Nat.card Q ∣ Nat.card N := card_dvd_of_le hQN
    rw [(hQ Q).1, hN] at hd
    exact (by decide : ¬ 5 ∣ 21) hd
  have hd : Nat.card (Sylow 5 G) ∣ 504 := (hQ Q).2 ▸ Q.card_dvd_index
  have harith : ∀ d ∈ (504 : ℕ).divisors, d ≡ 1 [MOD 5] → d ≠ 1 → d ≠ 6 →
      d ≠ 36 → d ≠ 56 → d = 21 ∨ d = 126 := by decide +kernel
  exact harith _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) (card_sylow_modEq_one 5 G) h1 h6 h36 h56

end Erdos1160
