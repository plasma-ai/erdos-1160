module

public import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Conjugacy of Hall subgroups of order nine and fifteen
-/

@[expose] public section

open MulAction
open scoped Pointwise

namespace Erdos1160

private theorem factorization_card_of_card_two_pow_mul {G : Type*} [Group G]
    {n k p : ℕ} (hG : Nat.card G = 2 ^ n * k) (hk : k ≠ 0)
    (hp : p.Prime) (hp2 : p ≠ 2) :
    (Nat.card G).factorization p = k.factorization p := by
  have hnd : ¬ p ∣ 2 ^ n := fun hd =>
    hp2 (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)).resolve_left hp.ne_one)
  rw [hG, Nat.factorization_mul (by positivity) hk, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnd, zero_add]

private theorem sylow_normal_of_index_prime_not_modEq_one {G : Type*} [Group G] [Finite G]
    {p q : ℕ} [Fact p.Prime] (P : Sylow p G) (hq : q.Prime) (hi : P.index = q)
    (hm : ¬ q ≡ 1 [MOD p]) : (P : Subgroup G).Normal := by
  have hd : Nat.card (Sylow p G) ∣ q := hi ▸ P.card_dvd_index
  have hc : Nat.card (Sylow p G) = 1 := by
    rcases (Nat.dvd_prime hq).mp hd with h | h
    · exact h
    · exact (hm (h ▸ card_sylow_modEq_one p G)).elim
  let : Subsingleton (Sylow p G) := Finite.card_le_one_iff_subsingleton.mp hc.le
  exact Sylow.normal_of_subsingleton P

private theorem hall_fifteen_sylow_pair {G : Type*} [Group G] [Finite G] {n : ℕ}
    [Fact (Nat.Prime 3)] [Fact (Nat.Prime 5)] (hG : Nat.card G = 2 ^ n * 15)
    (H : Subgroup G) (hH : Nat.card H = 15) :
    ∃ (P : Sylow 3 G) (Q : Sylow 5 G), (P : Subgroup G) ⊔ (Q : Subgroup G) = H ∧
      (Q : Subgroup G) ≤ Subgroup.centralizer (P : Set G) := by
  let P₀ : Sylow 3 H := Classical.choice Sylow.nonempty
  let Q₀ : Sylow 5 H := Classical.choice Sylow.nonempty
  have hP₀ : Nat.card P₀ = 3 := by
    rw [P₀.card_eq_multiplicity, hH]
    decide +kernel
  have hQ₀ : Nat.card Q₀ = 5 := by
    rw [Q₀.card_eq_multiplicity, hH]
    decide +kernel
  have hiP : P₀.index = 5 := by
    have h := P₀.card_mul_index
    rw [hP₀, hH] at h
    omega
  have hiQ : Q₀.index = 3 := by
    have h := Q₀.card_mul_index
    rw [hQ₀, hH] at h
    omega
  have hnP := sylow_normal_of_index_prime_not_modEq_one P₀ Nat.prime_five hiP (by decide)
  have hnQ := sylow_normal_of_index_prime_not_modEq_one Q₀ Nat.prime_three hiQ (by decide)
  have hd : Disjoint (P₀ : Subgroup H) (Q₀ : Subgroup H) :=
    Subgroup.disjoint_of_coprime_natCard (by rw [hP₀, hQ₀]; decide)
  let A := (P₀ : Subgroup H).map H.subtype
  let B := (Q₀ : Subgroup H).map H.subtype
  have hA : Nat.card A = 3 := (H.card_subtype P₀).trans hP₀
  have hB : Nat.card B = 5 := (H.card_subtype Q₀).trans hQ₀
  have hAambient : Nat.card A = 3 ^ (Nat.card G).factorization 3 := by
    rw [hA, factorization_card_of_card_two_pow_mul hG (by decide) Nat.prime_three (by decide)]
    decide +kernel
  have hBambient : Nat.card B = 5 ^ (Nat.card G).factorization 5 := by
    rw [hB, factorization_card_of_card_two_pow_mul hG (by decide) Nat.prime_five (by decide)]
    decide +kernel
  refine ⟨Sylow.ofCard A hAambient, Sylow.ofCard B hBambient, ?_, ?_⟩
  · change A ⊔ B = H
    have hdivA : 3 ∣ Nat.card (A ⊔ B : Subgroup G) := hA ▸ Subgroup.card_dvd_of_le le_sup_left
    have hdivB : 5 ∣ Nat.card (A ⊔ B : Subgroup G) := hB ▸ Subgroup.card_dvd_of_le le_sup_right
    have hdiv : 15 ∣ Nat.card (A ⊔ B : Subgroup G) := Nat.lcm_dvd hdivA hdivB
    have hle : A ⊔ B ≤ H := sup_le (Subgroup.map_subtype_le _) (Subgroup.map_subtype_le _)
    exact Subgroup.eq_of_le_of_card_ge hle (hH ▸ Nat.le_of_dvd Nat.card_pos hdiv)
  · change B ≤ Subgroup.centralizer (A : Set G)
    rintro _ ⟨b, hb, rfl⟩ a ⟨a, ha, rfl⟩
    exact congrArg Subtype.val (Subgroup.commute_of_normal_of_disjoint
      (P₀ : Subgroup H) (Q₀ : Subgroup H) hnP hnQ hd a b ha hb).eq

/-- Any two subgroups of order nine in a group of order `2 ^ n * 9` are conjugate. -/
theorem hall_nine_subgroups_conjugate {G : Type*} [Group G] [Finite G] {n : ℕ}
    (hG : Nat.card G = 2 ^ n * 9) (H H' : Subgroup G) (hH : Nat.card H = 9)
    (hH' : Nat.card H' = 9) : ∃ g : G, H.map (MulAut.conj g).toMonoidHom = H' := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hpow : 9 = 3 ^ (Nat.card G).factorization 3 := by
    rw [factorization_card_of_card_two_pow_mul hG (by decide) Nat.prime_three (by decide)]
    decide +kernel
  let P := Sylow.ofCard H (hH.trans hpow)
  let P' := Sylow.ofCard H' (hH'.trans hpow)
  obtain ⟨g, hg⟩ := exists_smul_eq G P P'
  exact ⟨g, congrArg Sylow.toSubgroup hg⟩

/-- Any two subgroups of order fifteen in a group of order `2 ^ n * 15` are conjugate. -/
theorem hall_fifteen_subgroups_conjugate {G : Type*} [Group G] [Finite G] {n : ℕ}
    (hG : Nat.card G = 2 ^ n * 15) (H H' : Subgroup G) (hH : Nat.card H = 15)
    (hH' : Nat.card H' = 15) : ∃ g : G, H.map (MulAut.conj g).toMonoidHom = H' := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨P, Q, hsup, hcent⟩ := hall_fifteen_sylow_pair hG H hH
  obtain ⟨P', Q', hsup', hcent'⟩ := hall_fifteen_sylow_pair hG H' hH'
  obtain ⟨u, hu⟩ := exists_smul_eq G P P'
  let C := Subgroup.centralizer (P' : Set G)
  have hconj : (u • Q : Sylow 5 G).toSubgroup ≤
      Subgroup.centralizer ((u • P : Sylow 3 G) : Set G) := by
    change (Q : Subgroup G).map (MulAut.conj u).toMonoidHom ≤
      Subgroup.centralizer ((MulAut.conj u).toMonoidHom '' (P : Set G))
    exact (Subgroup.map_mono hcent).trans (Subgroup.map_centralizer_le_centralizer_image _ _)
  have hQ : (u • Q : Sylow 5 G).toSubgroup ≤ C := by
    simpa only [C, hu] using hconj
  obtain ⟨v, hv⟩ := exists_smul_eq C ((u • Q : Sylow 5 G).subtype hQ) (Q'.subtype hcent')
  rw [Sylow.smul_subtype] at hv
  have hvQ : (v : G) • (u • Q) = Q' := Sylow.subtype_injective hv
  have hvP : (v : G) • P' = P' :=
    Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.centralizer_le_normalizer _ v.property)
  refine ⟨(v : G) * u, ?_⟩
  change MulAut.conj ((v : G) * u) • H = H'
  calc
    _ = (((v : G) * u) • P : Sylow 3 G).toSubgroup ⊔
          (((v : G) * u) • Q : Sylow 5 G).toSubgroup := by
      rw [← hsup, Subgroup.smul_sup, Sylow.coe_subgroup_smul, Sylow.coe_subgroup_smul]
    _ = H' := by rw [mul_smul, mul_smul, hu, hvP, hvQ, hsup']

/-- Hall subgroups of order nine or fifteen are conjugate in a group with
that odd part. -/
theorem hall_odd_subgroups_conjugate_of_nine_or_fifteen {G : Type*} [Group G] [Finite G]
    {n k : ℕ} (hk : k = 9 ∨ k = 15) (hG : Nat.card G = 2 ^ n * k)
    (H H' : Subgroup G) (hH : Nat.card H = k) (hH' : Nat.card H' = k) :
    ∃ g : G, H.map (MulAut.conj g).toMonoidHom = H' := by
  rcases hk with rfl | rfl
  · exact hall_nine_subgroups_conjugate hG H H' hH hH'
  · exact hall_fifteen_subgroups_conjugate hG H H' hH hH'

end Erdos1160

/-- info: 'Erdos1160.hall_odd_subgroups_conjugate_of_nine_or_fifteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.hall_odd_subgroups_conjugate_of_nine_or_fifteen
