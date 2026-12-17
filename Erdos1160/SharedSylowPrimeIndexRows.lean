module

public import Erdos1160.SharedSylowPrimeIndex
public import Erdos1160.PrimeSuccessorEvenNormalizer
import Erdos1160.SeedThirteenPrimeSocleDivisors
import all Erdos1160.Order3960RadicalQuotients
import all Erdos1160.Order1260SimpleDivisors
import Mathlib.GroupTheory.Perm.ViaEmbedding

@[expose] public section

open Finset Equiv Subgroup

namespace Erdos1160.SeedThirteen

theorem false_of_simple_order4500 (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 4500) :
    False := by
  obtain ⟨H, hH, hf, hb⟩ := exists_small_index_of_shared_sylow_test (p := 5) (a := 3) (m := 36)
    (u := 125) (v := 25) (by decide) hG (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  have hmax : H.index ≤ 6 := by omega
  exact (by decide +kernel : ¬ 4500 ∣ Nat.factorial 6) (hf.trans (Nat.factorial_dvd_factorial hmax))

theorem false_of_simple_order5292 (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 5292) :
    False := by
  obtain ⟨H, hH, hf, hb⟩ := exists_small_index_of_shared_sylow_test (p := 7) (a := 2) (m := 108)
    (u := 49) (v := 7) (by decide) hG (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  have hmax : H.index ≤ 13 := by omega
  exact (by decide +kernel : ¬ 5292 ∣ Nat.factorial 13) (hf.trans (Nat.factorial_dvd_factorial hmax))

theorem false_of_simple_order6000 (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 6000) :
    False := by
  obtain ⟨H, hH, hf, hb⟩ := exists_small_index_of_shared_sylow_test (p := 5) (a := 3) (m := 48)
    (u := 125) (v := 25) (by decide) hG (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  have hmax : H.index ≤ 8 := by omega
  exact (by decide +kernel : ¬ 6000 ∣ Nat.factorial 8) (hf.trans (Nat.factorial_dvd_factorial hmax))

theorem false_of_simple_order7000 (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 7000) :
    False := by
  obtain ⟨H, hH, hf, hb⟩ := exists_small_index_of_shared_sylow_test (p := 5) (a := 3) (m := 56)
    (u := 125) (v := 25) (by decide) hG (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  have hmax : H.index ≤ 9 := by omega
  exact (by decide +kernel : ¬ 7000 ∣ Nat.factorial 9) (hf.trans (Nat.factorial_dvd_factorial hmax))

theorem exists_index_thirteen_of_simple_order4212 (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 4212) :
    ∃ H : Subgroup G, H ≠ ⊤ ∧ H.index = 13 := by
  obtain ⟨H, hH, hf, hb⟩ := exists_small_index_of_shared_sylow_test (p := 3) (a := 4) (m := 52)
    (u := 81) (v := 27) (by decide) hG (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  have hmax : H.index ≤ 13 := by omega
  have hlo : ¬ H.index ≤ 12 := fun h => (by decide : ¬ 4212 ∣ Nat.factorial 12)
    (hf.trans (Nat.factorial_dvd_factorial h))
  exact ⟨H, hH, by omega⟩

/-- The degree-thirteen coset action makes the Sylow thirteen normalizer too large for an even image. -/
theorem false_of_simple_order4212 (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 4212)
    (hns : ¬ Group.IsSolvable G) : False := by
  classical
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  obtain ⟨H, hH, hi⟩ := exists_index_thirteen_of_simple_order4212 G hG
  let X := G ⧸ H
  let : Fintype X := Fintype.ofFinite X
  let e : X ↪ Option X := Function.Embedding.some
  let f₀ := MulAction.toPermHom G X
  let f := (Perm.viaEmbeddingHom e).comp f₀
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    (fun he => hH (top_le_iff.mp (he ▸ H.normalCore_le)))
  have hf₀ : Function.Injective f₀ := (MonoidHom.ker_eq_bot_iff f₀).mp (H.normalCore_eq_ker.symm.trans hcore)
  have hf : Function.Injective f := (Perm.viaEmbeddingHom_injective _).comp hf₀
  have hX : Fintype.card X = 13 := Nat.card_eq_fintype_card.symm.trans (H.index_eq_card.symm.trans hi)
  have hY : Fintype.card (Option X) = 14 := by simp only [Fintype.card_option, hX]
  let P : Sylow 13 G := default
  obtain ⟨hP, hidx⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 324) hG (by decide)
  rw [pow_one] at hP
  have ht : ∀ c ∈ socleFactoredDivisors 324, c ≡ 1 [MOD 13] → c = 1 ∨ c = 27 := by decide +kernel
  let M := normalizer (P : Set G)
  have hcnt := (ht _ (socleFactoredDivisors_eq 324 ▸ Nat.mem_divisors.mpr ⟨hidx ▸ P.card_dvd_index, by decide⟩)
    (card_sylow_modEq_one 13 G)).resolve_left (false_of_unique_prime_sylow hns P hP)
  have hM : Nat.card M = 156 := by
    have hm := M.card_mul_index
    rw [show M.index = Nat.card (Sylow 13 G) from P.card_eq_index_normalizer.symm, hcnt, hG] at hm
    omega
  let C := P.toSubgroup.map f
  let N := normalizer (C : Set (Perm (Option X)))
  let A := alternatingGroup (Option X)
  have hC : Nat.card C = 13 := (card_map_of_injective hf).trans hP
  have hsmall : Nat.card N ≤ 156 := Nat.le_of_dvd (by decide)
    (card_normalizer_prime_perm_succ_dvd (by decide : Nat.Prime 13) hY C hC)
  have hEq : M.map f = N := Subgroup.eq_of_le_of_card_ge (Subgroup.le_normalizer_map f)
    (by rw [Subgroup.card_map_of_injective hf, hM]; exact hsmall)
  have hsign (z : G) : Perm.sign (f z) = 1 := sign_eq_one_of_simple_of_two_lt_card (by rw [hG]; decide) f z
  have hCA : C ≤ A := by
    rintro _ ⟨z, _, rfl⟩
    exact Perm.mem_alternatingGroup.mpr (hsign z)
  have hNA : N ≤ A := by
    rw [← hEq]
    rintro _ ⟨z, _, rfl⟩
    exact Perm.mem_alternatingGroup.mpr (hsign z)
  have hiC : ¬ 13 ∣ C.index := by
    rw [C.index_eq_card_div, Nat.card_perm, Nat.card_eq_fintype_card, hY, hC]
    decide +kernel
  let U := (IsPGroup.of_card (p := 13) (n := 1) (hC.trans (pow_one 13).symm)).toSylow hiC
  have hu : N ⊔ A = ⊤ := U.normalizer_sup_eq_top' hCA
  rw [sup_of_le_right hNA] at hu
  let : Nontrivial (Option X) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [hY]; decide)
  obtain ⟨z, hz⟩ := Perm.sign_surjective (Option X) (-1)
  have hA : z ∈ A := hu ▸ mem_top _
  have he := Perm.mem_alternatingGroup.mp hA
  rw [hz] at he
  exact (by decide : (-1 : ℤˣ) ≠ 1) he

theorem false_of_simple_order7644 (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 7644) :
    False := by
  obtain ⟨H, _, hf, hu, b, c, hb, hmod, hd, he⟩ := exists_small_index_and_sylow_count_of_shared_sylow_test
    (p := 7) (a := 2) (m := 156) (u := 49) (v := 7) (by decide) hG (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [Nat.mul_assoc] at he
  have hprod : c * H.index = 156 := by omega
  have hdiv : H.index ∣ 156 := hprod ▸ dvd_mul_left _ _
  have hlo : ¬ H.index ≤ 12 := fun hi => (by decide : ¬ 7644 ∣ Nat.factorial 12)
    (hf.trans (Nat.factorial_dvd_factorial hi))
  have ht : ∀ i ∈ (156 : ℕ).divisors, 13 ≤ i → i ≤ 19 → i = 13 := by decide +kernel
  have hi := ht H.index (Nat.mem_divisors.mpr ⟨hdiv, by decide⟩) (by omega) (by omega)
  rw [hi] at hprod
  have hc : c = 12 := by omega
  have htt : ∀ b ∈ (12 : ℕ).divisors, b ≡ 1 [MOD 7] → b = 1 := by decide +kernel
  exact hb.ne' (htt b (Nat.mem_divisors.mpr ⟨hc ▸ hd, by decide⟩) hmod)

end Erdos1160.SeedThirteen
