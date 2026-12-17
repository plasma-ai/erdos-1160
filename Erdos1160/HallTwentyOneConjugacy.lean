module

public import Erdos1160.HallOddConjugacy
import all Erdos1160.HallOddConjugacy

/-! # Conjugacy of Hall subgroups of order twenty-one -/

@[expose] public section

open MulAction
open scoped Pointwise

namespace Erdos1160

private theorem hall_twenty_one_sylow_pair {G : Type*} [Group G] [Finite G] {n : ℕ}
    [Fact (Nat.Prime 7)] [Fact (Nat.Prime 3)] (hG : Nat.card G = 2 ^ n * 21)
    (H : Subgroup G) (hH : Nat.card H = 21) :
    ∃ (P : Sylow 7 G) (Q : Sylow 3 G), (P : Subgroup G) ⊔ (Q : Subgroup G) = H ∧
      (Q : Subgroup G) ≤ Subgroup.normalizer (P : Set G) := by
  let P₀ : Sylow 7 H := Classical.choice Sylow.nonempty
  let Q₀ : Sylow 3 H := Classical.choice Sylow.nonempty
  have hP₀ : Nat.card P₀ = 7 := by
    rw [P₀.card_eq_multiplicity, hH]
    decide +kernel
  have hQ₀ : Nat.card Q₀ = 3 := by
    rw [Q₀.card_eq_multiplicity, hH]
    decide +kernel
  have hiP : P₀.index = 3 := by
    have h := P₀.card_mul_index
    rw [hP₀, hH] at h
    omega
  have hnP := sylow_normal_of_index_prime_not_modEq_one P₀ Nat.prime_three hiP (by decide)
  let A := (P₀ : Subgroup H).map H.subtype
  let B := (Q₀ : Subgroup H).map H.subtype
  have hA : Nat.card A = 7 := (H.card_subtype P₀).trans hP₀
  have hB : Nat.card B = 3 := (H.card_subtype Q₀).trans hQ₀
  have hAambient : Nat.card A = 7 ^ (Nat.card G).factorization 7 := by
    rw [hA, factorization_card_of_card_two_pow_mul hG (by decide) Nat.prime_seven (by decide)]
    decide +kernel
  have hBambient : Nat.card B = 3 ^ (Nat.card G).factorization 3 := by
    rw [hB, factorization_card_of_card_two_pow_mul hG (by decide) Nat.prime_three (by decide)]
    decide +kernel
  refine ⟨Sylow.ofCard A hAambient, Sylow.ofCard B hBambient, ?_, ?_⟩
  · change A ⊔ B = H
    have hdivA : 7 ∣ Nat.card (A ⊔ B : Subgroup G) := hA ▸ Subgroup.card_dvd_of_le le_sup_left
    have hdivB : 3 ∣ Nat.card (A ⊔ B : Subgroup G) := hB ▸ Subgroup.card_dvd_of_le le_sup_right
    have hdiv : 21 ∣ Nat.card (A ⊔ B : Subgroup G) := Nat.lcm_dvd hdivA hdivB
    have hle : A ⊔ B ≤ H := sup_le (Subgroup.map_subtype_le _) (Subgroup.map_subtype_le _)
    exact Subgroup.eq_of_le_of_card_ge hle (hH ▸ Nat.le_of_dvd Nat.card_pos hdiv)
  · change B ≤ Subgroup.normalizer (A : Set G)
    let : (P₀ : Subgroup H).Normal := hnP
    exact (Subgroup.map_mono (show (Q₀ : Subgroup H) ≤ Subgroup.normalizer ((P₀ : Subgroup H) : Set H) by
      rw [(P₀ : Subgroup H).normalizer_eq_top]; exact le_top)).trans
      (Subgroup.le_normalizer_map H.subtype)

/-- Any two subgroups of order twenty-one in a group of order `2 ^ n * 21` are conjugate. -/
theorem hall_twenty_one_subgroups_conjugate {G : Type*} [Group G] [Finite G] {n : ℕ}
    (hG : Nat.card G = 2 ^ n * 21) (H H' : Subgroup G) (hH : Nat.card H = 21)
    (hH' : Nat.card H' = 21) : ∃ g : G, H.map (MulAut.conj g).toMonoidHom = H' := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨P, Q, hsup, hcent⟩ := hall_twenty_one_sylow_pair hG H hH
  obtain ⟨P', Q', hsup', hcent'⟩ := hall_twenty_one_sylow_pair hG H' hH'
  obtain ⟨u, hu⟩ := exists_smul_eq G P P'
  let C := Subgroup.normalizer (P' : Set G)
  have hconj : (u • Q : Sylow 3 G).toSubgroup ≤
      Subgroup.normalizer ((u • P : Sylow 7 G) : Set G) := by
    change (Q : Subgroup G).map (MulAut.conj u).toMonoidHom ≤
      Subgroup.normalizer ((P : Subgroup G).map (MulAut.conj u).toMonoidHom : Set G)
    exact (Subgroup.map_mono hcent).trans (Subgroup.le_normalizer_map _)
  have hQ : (u • Q : Sylow 3 G).toSubgroup ≤ C := by
    simpa only [C, hu] using hconj
  obtain ⟨v, hv⟩ := exists_smul_eq C ((u • Q : Sylow 3 G).subtype hQ) (Q'.subtype hcent')
  rw [Sylow.smul_subtype] at hv
  have hvQ : (v : G) • (u • Q) = Q' := Sylow.subtype_injective hv
  have hvP : (v : G) • P' = P' :=
    Sylow.smul_eq_iff_mem_normalizer.mpr v.property
  refine ⟨(v : G) * u, ?_⟩
  change MulAut.conj ((v : G) * u) • H = H'
  calc
    _ = (((v : G) * u) • P : Sylow 7 G).toSubgroup ⊔
          (((v : G) * u) • Q : Sylow 3 G).toSubgroup := by
      rw [← hsup, Subgroup.smul_sup, Sylow.coe_subgroup_smul, Sylow.coe_subgroup_smul]
    _ = H' := by rw [mul_smul, mul_smul, hu, hvP, hvQ, hsup']

end Erdos1160
