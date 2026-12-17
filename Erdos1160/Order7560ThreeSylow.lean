module

public import Erdos1160.SmallSylowYoshida
public import Mathlib.Algebra.Category.Grp.FiniteGrp
import all Erdos1160.PrimeSylowNormalizerIncidence

public section
open Subgroup MulAction Finset

namespace Erdos1160.SeedThirteen

private theorem centralizes_of_fixed_divisor {G : Type*} [Group G] [Finite G]
    (K D : Subgroup G) {q : ℕ} [Fact q.Prime] (hq : IsPGroup q D)
    (hle : D ≤ normalizer (K : Set G))
    (ht : ∀ a ∈ (Nat.card K).divisors, Nat.card K ≡ a [MOD q] → a = Nat.card K) :
    D ≤ centralizer (K : Set G) := by
  let := MulDistribMulAction.compHom K (K.normalizerMonoidHom.comp (Subgroup.inclusion hle))
  let F : Subgroup K :=
    { carrier := fixedPoints D K
      one_mem' := fun g => smul_one g
      mul_mem' := fun {y z} hy hz g => by rw [smul_mul', hy g, hz g]
      inv_mem' := fun {y} hy g => by rw [smul_inv', hy g] }
  have hF := F.eq_top_of_card_eq (ht _ (Nat.mem_divisors.mpr ⟨F.card_subgroup_dvd_card,Nat.card_pos.ne'⟩)
    (hq.card_modEq_card_fixedPoints K))
  intro g hg
  have he : K.normalizerMonoidHom ⟨g,hle hg⟩ = 1 := by
    apply MulEquiv.ext
    intro x
    exact (show x ∈ F from hF ▸ mem_top x) (⟨g,hg⟩ : D)
  have hm : (⟨g,hle hg⟩ : normalizer (K : Set G)) ∈ K.normalizerMonoidHom.ker := he
  rwa [Subgroup.normalizerMonoidHom_ker] at hm

private theorem not_dvd_normalizer_of_fixed_divisor {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) {q : ℕ} [Fact q.Prime] (hQ : ∀ Q : Sylow q G, Nat.card Q = q)
    (hnQ : ∀ Q : Sylow q G, ¬ Nat.card K ∣ Nat.card (normalizer (Q : Set G)))
    (ht : ∀ a ∈ (Nat.card K).divisors, Nat.card K ≡ a [MOD q] → a = Nat.card K) :
    ¬ q ∣ Nat.card (normalizer (K : Set G)) := by
  intro hd
  let N := normalizer (K : Set G)
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := N) q hd
  let D := zpowers (x : G)
  have hD : Nat.card D = q := (Nat.card_zpowers _).trans ((orderOf_coe x).trans hx)
  have hp : IsPGroup q D := IsPGroup.of_card (show Nat.card D = q ^ 1 by simpa using hD)
  obtain ⟨Q,hDQ⟩ := hp.exists_le_sylow
  have he := eq_of_le_of_card_ge hDQ ((hQ Q).trans hD.symm).le
  have hc := centralizes_of_fixed_divisor K D hp (zpowers_le.mpr x.property) ht
  have hle : K ≤ normalizer (Q : Set G) := by rw [← Sylow.coe_coe, ← he]; exact (le_centralizer_iff.mp hc).trans (centralizer_le_normalizer _)
  exact hnQ Q (card_dvd_of_le hle)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem order7560_card_sylow_three (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 7560) :
    Nat.card (Sylow 3 G) = 70 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let P : Sylow 3 G := default
  let N := normalizer (P : Set G)
  have hP := sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 280) hG (by decide)
  have hp : P.toSubgroup ≠ ⊤ := fun he => by
    have hh := hP.1
    rw [he,card_top,hG] at hh
    contradiction
  have hns : ¬ Group.IsSolvable G := fun hs => by
    let : IsMulCommutative G := (commutator_eq_bot_iff G).mp
      ((IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator G)).resolve_right
        (Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne)
    let : CommGroup G := { (inferInstance : Group G) with mul_comm := isMulCommutative_iff.mp inferInstance }
    have hprime : (Nat.card G).Prime := IsSimpleGroup.prime_card
    rw [hG] at hprime
    exact (hprime.eq_one_or_self_of_dvd 2 (by decide)).elim (by decide) (by decide)
  have h5 (Q : Sylow 5 G) := Erdos1160.actual_incidence_conditions 0 (by decide : 2 < 7560) hG
    (by decide : 7560 = 5 * 1512) (by decide) hns Q
  have h7 (Q : Sylow 7 G) := Erdos1160.actual_incidence_conditions 0 (by decide : 2 < 7560) hG
    (by decide : 7560 = 7 * 1080) (by decide) hns Q
  have hN5 : ¬ 5 ∣ Nat.card N := not_dvd_normalizer_of_fixed_divisor P.toSubgroup (fun Q => (h5 Q).1)
    (fun Q => by rw [hP.1,(h5 Q).2.1]; exact (by decide +kernel : ∀ r ∈ (1512 : ℕ).divisors,
      primeSylowIncidenceConditions 0 7560 5 r → ¬ 27 ∣ 7560/r) _ (h5 Q).2.2.1 (h5 Q).2.2.2)
    (by rw [hP.1]; decide +kernel)
  have hN7 : ¬ 7 ∣ Nat.card N := not_dvd_normalizer_of_fixed_divisor P.toSubgroup (fun Q => (h7 Q).1)
    (fun Q => by rw [hP.1,(h7 Q).2.1]; exact (by decide +kernel : ∀ r ∈ (1080 : ℕ).divisors,
      primeSylowIncidenceConditions 0 7560 7 r → ¬ 27 ∣ 7560/r) _ (h7 Q).2.2.1 (h7 Q).2.2.2)
    (by rw [hP.1]; decide +kernel)
  have hN : Nat.card N = 7560 / Nat.card (Sylow 3 G) := by
    rw [P.card_eq_index_normalizer,← hG,← N.card_mul_index,Nat.mul_div_cancel _ (Nat.pos_of_ne_zero N.index_ne_zero_of_finite)]
  rw [hN] at hN5 hN7
  have hd := (by decide +kernel : ∀ r ∈ (280 : ℕ).divisors, r ≡ 1 [MOD 3] → ¬ 5 ∣ 7560 / r →
    ¬ 7 ∣ 7560 / r → r = 70 ∨ r = 280) _ (Nat.mem_divisors.mpr ⟨hP.2 ▸ P.card_dvd_index,by decide⟩)
    (card_sylow_modEq_one 3 G) hN5 hN7
  refine hd.resolve_right fun hh => ?_
  apply normalizer_ne_self_of_small_sylow P (by rw [hP.1]; decide) hp (by rw [hP.1]; decide)
  exact (eq_of_le_of_card_ge le_normalizer (by change Nat.card N ≤ Nat.card P; rw [hN,hh,hP.1]; decide)).symm

end Erdos1160.SeedThirteen
