module

public import Erdos1160.Order792Sylow
import all Erdos1160.Order3960RadicalQuotients
import all Erdos1160.Order3300RadicalQuotients

@[expose] public section

open Equiv Subgroup MulAction
open scoped Pointwise

namespace Erdos1160

/-- The automorphism stabilizer of a prime-order Sylow subgroup embeds in the
normalizer of its permutation image on the Sylow subgroups. -/
theorem card_mulAut_dvd_sylow_prime_successor {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (hP : Nat.card P = p) (hc : Nat.card (Sylow p G) = p + 1) :
    Nat.card (MulAut G) ∣ p * (p - 1) * (p + 1) := by
  classical
  let X := Sylow p G
  let : Fintype X := Fintype.ofFinite X
  let H := stabilizer (MulAut G) P
  let f := MulAction.toPermHom G X
  let a := MulAction.toPermHom (MulAut G) X
  have hp : p.Prime := Fact.out
  have hf : Function.Injective f := injective_sylow_action_of_simple (by
    rw [hc]; exact Nat.succ_lt_succ hp.pos)
  have ha : Function.Injective a := mulAut_sylow_action_injective hf
  let C := P.toSubgroup.map f
  have hC : Nat.card C = p := (Subgroup.card_map_of_injective hf).trans hP
  have hconj (b : H) {z : Perm X} (hz : z ∈ C) : a b.val * z * (a b.val)⁻¹ ∈ C := by
    obtain ⟨x, hx, rfl⟩ := hz
    have he := congrArg (fun R : X => R.toSubgroup) (mem_stabilizer_iff.mp b.property)
    change b.val • P.toSubgroup = P.toSubgroup at he
    have hx' : b.val x ∈ P.toSubgroup := by
      change b.val • x ∈ P.toSubgroup
      rw [← he]
      exact Subgroup.smul_mem_pointwise_smul x b.val P.toSubgroup hx
    refine ⟨b.val x, hx', ?_⟩
    have hg : MulAut.conj (b.val x) = b.val * MulAut.conj x * b.val⁻¹ := by
      apply MulEquiv.ext
      intro y
      change b.val x * y * (b.val x)⁻¹ = b.val (x * (b.val.symm y) * x⁻¹)
      rw [map_mul, map_mul, map_inv, b.val.apply_symm_apply]
    have heq (y : G) : f y = a (MulAut.conj y) := Equiv.ext fun _ => rfl
    rw [heq, heq, hg, map_mul, map_mul, map_inv]
  have hle : H.map a ≤ normalizer (C : Set (Perm X)) := by
    rintro z ⟨b, hb, rfl⟩
    apply mem_normalizer_iff.mpr
    intro x
    refine ⟨hconj ⟨b, hb⟩, fun hh => ?_⟩
    have h := hconj (⟨b, hb⟩ : H)⁻¹ hh
    simpa only [Subgroup.coe_inv, map_inv, inv_inv, mul_assoc,
      inv_mul_cancel_left, inv_mul_cancel, mul_one] using h
  have hd : Nat.card H ∣ p * (p - 1) := by
    have hh : Nat.card (H.map a) = Nat.card H := Subgroup.card_map_of_injective ha
    exact hh ▸ (Subgroup.card_dvd_of_le hle).trans (card_normalizer_prime_perm_succ_dvd hp
      (Nat.card_eq_fintype_card.symm.trans hc) C hC)
  have ho : orbit (MulAut G) P = Set.univ := Set.eq_univ_of_forall fun R => by
    obtain ⟨g, hg⟩ := exists_smul_eq G P R
    exact ⟨MulAut.conj g, hg⟩
  have hi : H.index = p + 1 := by
    change (stabilizer (MulAut G) P).index = _
    rw [index_stabilizer, ho, Set.ncard_univ, hc]
  rw [← H.card_mul_index, hi]
  exact Nat.mul_dvd_mul hd dvd_rfl

/-- The cofactor divisors force the Sylow count when only the prime successor survives. -/
theorem card_mulAut_dvd_of_prime_successor_test {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] {p k : ℕ} (hp : p.Prime) (hG : Nat.card G = p * k)
    (hk : 1 < k) (hpk : ¬ p ∣ k)
    (ht : ∀ r ∈ k.divisors, r ≡ 1 [MOD p] → r = 1 ∨ r = p + 1) :
    Nat.card (MulAut G) ∣ p * (p - 1) * (p + 1) := by
  let : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := default
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := k)
    (by simpa using hG) hpk
  rw [pow_one] at hP
  apply card_mulAut_dvd_sylow_prime_successor P hP
  apply (ht _ (Nat.mem_divisors.mpr ⟨hi ▸ P.card_dvd_index, by omega⟩) (card_sylow_modEq_one p G)).resolve_left
  intro he
  let : Subsingleton (Sylow p G) := Finite.card_le_one_iff_subsingleton.mp he.le
  let : P.toSubgroup.Normal := P.normal_of_subsingleton
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup with h | h
  · rw [h, Subgroup.card_bot] at hP
    exact hp.ne_one hP.symm
  · rw [h, Subgroup.card_top, hG] at hP
    exact (lt_mul_of_one_lt_right (a := p) hp.pos hk).ne hP.symm

end Erdos1160
