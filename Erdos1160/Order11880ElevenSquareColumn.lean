module

public import Erdos1160.OrderElevenThreeNormalizer
public import Erdos1160.CyclicSylowInverseFusion
public import Erdos1160.PrimeClassSquareCoefficient
import all Erdos1160.CyclicSylowInverseFusion

@[expose] public section

open Subgroup

namespace Erdos1160.SeedFourteen

private theorem prime_inverse_square_column {G : Type*} [Group G] [Fintype G]
    {p : ℕ} [Fact p.Prime] (hp : 2 < p) (x : G) (hx : orderOf x = p)
    (hcent : ∀ a : ZMod p, a ≠ 0 → Nat.card (centralizer ({x ^ a.val} : Set G)) = p)
    (hf : ∀ a b : ZMod p, a ≠ 0 → b ≠ 0 →
      (IsConj (x ^ a.val) (x ^ b.val) ↔ b = a ∨ b = -a)) :
    ∃ t : G, orderOf t = 2 ∧ ∀ a : ZMod p, a ≠ 0 →
      MonoidAlgebra.classMulCoeff G (ConjClasses.mk t) (ConjClasses.mk t)
        (ConjClasses.mk (x ^ a.val)) = p := by
  classical
  let : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  have hval : (1 : ZMod p).val = 1 := ZMod.val_one p
  have hI := (hf 1 (-1) one_ne_zero (neg_ne_zero.mpr one_ne_zero)).mpr (Or.inr rfl)
  rw [power_neg x hx 1 one_ne_zero, hval, pow_one] at hI
  obtain ⟨t, ht⟩ := isConj_iff.mp hI
  have hinv : MulAut.conj t x = x⁻¹ := ht
  have hc (a : ZMod p) (ha : a ≠ 0) :
      centralizer ({x ^ a.val} : Set G) = zpowers (x ^ a.val) := by
    have hgen := power_generates (zpowers x) (by rw [Nat.card_zpowers, hx]) x (mem_zpowers _) hx a ha
    symm
    exact eq_of_le_of_card_ge (zpowers_le.mpr (mem_centralizer_singleton_iff.mpr rfl))
      (by rw [hgen, hcent a ha, Nat.card_zpowers, hx])
  have hc₁ := hc 1 one_ne_zero
  rw [hval, pow_one] at hc₁
  have h2c : t ^ 2 ∈ centralizer ({x} : Set G) := by
    have h : MulAut.conj (t * t) x = x := by rw [map_mul, MulAut.mul_apply, hinv, map_inv, hinv, inv_inv]
    exact mem_centralizer_singleton_iff.mpr (by simpa only [sq] using mul_inv_eq_iff_eq_mul.mp h)
  obtain ⟨j, hj⟩ := mem_zpowers_iff.mp (hc₁ ▸ h2c)
  have hfixed : MulAut.conj t (t ^ 2) = t ^ 2 := by change t * t ^ 2 * t⁻¹ = _; group
  have hrev : MulAut.conj t (t ^ 2) = (t ^ 2)⁻¹ := by rw [← hj, map_zpow, hinv, inv_zpow]
  have ht4 : (t ^ 2) ^ 2 = 1 := by
    calc
      _ = (t ^ 2)⁻¹ * (t ^ 2) := by rw [sq (t ^ 2)]; exact congrArg (fun z => z * (t ^ 2)) (hfixed.symm.trans hrev)
      _ = 1 := inv_mul_cancel _
  have hd₂ := orderOf_dvd_of_pow_eq_one ht4
  have hdp : orderOf (t ^ 2) ∣ p := by
    let y : zpowers x := ⟨t ^ 2, hc₁ ▸ h2c⟩
    have h := orderOf_dvd_natCard y
    rw [← Subgroup.orderOf_coe, Nat.card_zpowers, hx] at h
    exact h
  have ho : orderOf (t ^ 2) = 1 :=
    ((Nat.dvd_prime (Fact.out : p.Prime)).mp hdp).resolve_right
      (fun he => (Nat.le_of_dvd (by decide : 0 < 2) (he ▸ hd₂)).not_gt hp)
  have htord : orderOf t = 2 := by
    apply orderOf_eq_prime (orderOf_eq_one_iff.mp ho)
    intro he
    rw [he, one_mul, inv_one, mul_one] at ht
    have h2 : x ^ 2 = 1 := by simpa only [sq, ← ht] using inv_mul_cancel x
    have hd := orderOf_dvd_of_pow_eq_one h2
    rw [hx] at hd
    exact (Nat.le_of_dvd (by decide) hd).not_gt hp
  refine ⟨t, htord, fun a ha => ?_⟩
  have hord : orderOf (x ^ a.val) = p :=
    (Nat.card_zpowers _).symm.trans ((power_generates (zpowers x)
      (by rw [Nat.card_zpowers, hx]) x (mem_zpowers _) hx a ha) ▸ (Nat.card_zpowers x).trans hx)
  apply classMulCoeff_square_eq_prime_of_inverts hp _ t hord htord _ (hc a ha)
  change MulAut.conj t (x ^ a.val) = _
  rw [map_pow, hinv, inv_pow]

theorem exists_order11880_eleven_square_column (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 11880) (hns : ¬ Group.IsSolvable G) :
    ∃ x t : G, orderOf x = 11 ∧ orderOf t = 2 ∧
      (∀ a : ZMod 11, a ≠ 0 → Nat.card (centralizer ({x ^ a.val} : Set G)) = 11) ∧
      (∀ a b : ZMod 11, a ≠ 0 → b ≠ 0 →
        (IsConj (x ^ a.val) (x ^ b.val) ↔ b = a ∨ b = -a)) ∧
      ∀ a : ZMod 11, a ≠ 0 →
        MonoidAlgebra.classMulCoeff G (ConjClasses.mk t) (ConjClasses.mk t)
          (ConjClasses.mk (x ^ a.val)) = 11 := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let P : Sylow 11 G := default
  have hp := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 1080) hG (by decide)).1
  have hc := (normalizer (P : Set G)).card_mul_index
  rw [← P.card_eq_index_normalizer, eleven_sylow_count_11880 G hG hns, hG] at hc
  obtain ⟨x, hx, hcent, hf⟩ := exists_generator_with_inverse_sylow_fusion hns P hp (by omega)
  obtain ⟨t, ht, hsq⟩ := prime_inverse_square_column (by decide : 2 < 11) x hx hcent hf
  exact ⟨x, t, hx, ht, hcent, hf, hsq⟩

end Erdos1160.SeedFourteen
