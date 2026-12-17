module

public import Erdos1160.Order6048PointedAction
public import Erdos1160.Order6048SmallAction

@[expose] public section

open Subgroup Equiv MulAction

namespace Erdos1160.SeedThirteen

theorem order6048_pointed_of_normalizer_le (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (H : Subgroup G) (P : Sylow 3 G) (hi : H.index = 28) (hN : normalizer (P : Set G) ≤ H) :
    Order6048Pointed28 G := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let X := G ⧸ H
  let x : X := QuotientGroup.mk 1
  let ρ := toPermHom G X
  have hH : H ≠ ⊤ := fun he => by rw [he, index_top] at hi; contradiction
  have hinj : Function.Injective ρ := by
    apply (MonoidHom.ker_eq_bot_iff ρ).mp
    rw [← H.normalCore_eq_ker]
    exact (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right (fun he => hH (top_le_iff.mp (he ▸ H.normalCore_le)))
  have hPH := P.toSubgroup.le_normalizer.trans hN
  refine ⟨inferInstance, X, inferInstance, P, x, ρ, (index_eq_card H).symm.trans hi, hinj, exists_smul_eq G x, ?_, ?_⟩
  · intro a
    change QuotientGroup.mk ((a : G) * 1) = (QuotientGroup.mk 1 : X)
    rw [mul_one]
    exact QuotientGroup.eq.mpr (by simpa using H.inv_mem (hPH a.property))
  · intro y hy
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    by_contra! hf
    let Q := g⁻¹ • P
    have hQH : Q.toSubgroup ≤ H := by
      rintro _ ⟨a,ha,rfl⟩
      have he := (hf ⟨a,ha⟩).symm
      change (QuotientGroup.mk g : X) = QuotientGroup.mk (a * g) at he
      change g⁻¹ * a * (g⁻¹)⁻¹ ∈ H
      simpa only [MulAut.conj_apply, inv_inv, mul_assoc] using QuotientGroup.eq.mp he
    obtain ⟨a, ha⟩ := exists_smul_eq H (Q.subtype hQH) (P.subtype hPH)
    rw [Sylow.smul_subtype] at ha
    have haz := Sylow.subtype_injective ha
    change (a : G) • (g⁻¹ • P) = P at haz
    rw [← mul_smul] at haz
    have hm := hN (Sylow.smul_eq_iff_mem_normalizer.mp haz)
    have hgi := H.mul_mem (H.inv_mem a.property) hm
    rw [inv_mul_cancel_left] at hgi
    exact hy (QuotientGroup.eq.mpr (by simpa using hgi))

theorem order6048_cover_of_large_subgroup (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 6048)
    (P : Sylow 3 G) (H : Subgroup G) (hH : H ≠ ⊤) (hPH : P.toSubgroup ≤ H)
    (hlarge : 216 ≤ Nat.card H) (hN : H.index = 28 → normalizer (P : Set G) ≤ H) :
    Order6048SmallAction G ∨ Order6048Pointed28 G := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hP : Nat.card P = 27 := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 224) hG (by decide)).1
  have h27 : 27 ∣ Nat.card H := hP ▸ card_dvd_of_le hPH
  have h7 : ¬ 7 ∣ Nat.card H := by
    intro hd
    obtain ⟨v,hv⟩ := exists_prime_orderOf_dvd_card' (G := H) 7 hd
    have hh := order6048_sylow_three_join_seven_eq_top G hG P v ((Subgroup.orderOf_coe v).trans hv)
    exact hH (top_le_iff.mp (hh ▸ (sup_le hPH (zpowers_le.mpr v.property))))
  have ht : ∀ k ∈ socleFactoredDivisors 6048, 216 ≤ k → 27 ∣ k → ¬ 7 ∣ k → 6048 / k ≤ 16 ∨ 6048 / k = 28 := by decide +kernel
  have hd : H.index ≤ 16 ∨ H.index = 28 := by
    rw [index_eq_card_div, hG]
    exact ht _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hG ▸ H.card_subgroup_dvd_card, by decide⟩) hlarge h27 h7
  rcases hd with h | h
  · exact Or.inl ⟨inferInstance, exists_embedding_perm_of_le h (exists_embedding_of_simple_subgroup_index H hH rfl)⟩
  · exact Or.inr (order6048_pointed_of_normalizer_le G H P h (hN h))

end Erdos1160.SeedThirteen
