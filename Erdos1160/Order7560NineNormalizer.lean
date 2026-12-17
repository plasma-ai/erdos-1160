module

public import Erdos1160.Order7560ThreeSylow
import all Erdos1160.Order7560ThreeSylow
import all Erdos1160.PrimeSylowNormalizerIncidence
import Erdos1160.SimpleAbelianSylowTransfer

public section
open Subgroup MulAction Finset

namespace Erdos1160.SeedThirteen

private theorem not_dvd_normalizer_of_centralizer_test {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) {q : ℕ} [Fact q.Prime] (hQ : ∀ Q : Sylow q G, Nat.card Q = q)
    (hnQ : ∀ Q : Sylow q G, ¬ Nat.card K ∣ Nat.card (centralizer (Q : Set G)))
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
  have hle : K ≤ centralizer (Q : Set G) := by rw [← Sylow.coe_coe, ← he]; exact le_centralizer_iff.mp hc
  exact hnQ Q (card_dvd_of_le hle)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem order7560_order_nine_normalizer (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 7560)
    (K : Subgroup G) (hK : Nat.card K = 9) :
    ¬ 5 ∣ Nat.card (normalizer (K : Set G)) ∧ ¬ 7 ∣ Nat.card (normalizer (K : Set G)) := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hns : ¬ Group.IsSolvable G := fun hs => by
    let : IsMulCommutative G := (commutator_eq_bot_iff G).mp
      ((IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator G)).resolve_right
        (Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne)
    let : CommGroup G := { (inferInstance : Group G) with mul_comm := isMulCommutative_iff.mp inferInstance }
    have hprime : (Nat.card G).Prime := IsSimpleGroup.prime_card
    rw [hG] at hprime
    exact (hprime.eq_one_or_self_of_dvd 2 (by decide)).elim (by decide) (by decide)
  have h5 (Q : Sylow 5 G) := Erdos1160.actual_incidence_conditions 8 (by decide : 2 < 7560) hG
    (by decide : 7560 = 5 * 1512) (by decide) hns Q
  have h7 (Q : Sylow 7 G) := Erdos1160.actual_incidence_conditions 8 (by decide : 2 < 7560) hG
    (by decide : 7560 = 7 * 1080) (by decide) hns Q
  constructor
  · apply not_dvd_normalizer_of_fixed_divisor K (fun Q => (h5 Q).1) _ (by rw [hK]; decide +kernel)
    intro Q
    rw [hK,(h5 Q).2.1]
    exact (by decide +kernel : ∀ r ∈ (1512 : ℕ).divisors, primeSylowIncidenceConditions 8 7560 5 r →
      ¬ 9 ∣ 7560/r) _ (h5 Q).2.2.1 (h5 Q).2.2.2
  · apply not_dvd_normalizer_of_centralizer_test K (fun Q => (h7 Q).1) _ (by rw [hK]; decide +kernel)
    intro Q hd
    rw [hK] at hd
    have hQ := (h7 Q).1
    let : IsCyclic Q := isCyclic_of_prime_card hQ
    let : CommGroup Q := { (inferInstance : Group Q) with mul_comm := isMulCommutative_iff.mp inferInstance }
    let C := centralizer (Q : Set G)
    let N := normalizer (Q : Set G)
    have hle : C ≤ N := centralizer_le_normalizer _
    have hQQ : Q.toSubgroup ≤ C := by
      intro a ha b hb
      exact congrArg Subtype.val (mul_comm (⟨b,hb⟩ : Q) (⟨a,ha⟩ : Q))
    have h7C : 7 ∣ Nat.card C := hQ ▸ card_dvd_of_le hQQ
    have hNC := card_dvd_of_le hle
    change Nat.card C ∣ Nat.card (normalizer (Q : Set G)) at hNC
    rw [(h7 Q).2.1] at hNC
    have h63 := (by decide +kernel : ∀ r ∈ (1080 : ℕ).divisors, primeSylowIncidenceConditions 8 7560 7 r →
      63 ∣ 7560/r → 7560/r = 63) _ (h7 Q).2.2.1 (h7 Q).2.2.2
      (((by decide : Nat.Coprime 7 9).mul_dvd_of_dvd_of_dvd h7C hd).trans hNC)
    have he : C = N := eq_of_le_of_card_ge hle (by
      change Nat.card (normalizer (Q : Set G)) ≤ Nat.card C
      rw [(h7 Q).2.1,h63]
      exact Nat.le_of_dvd Nat.card_pos ((by decide : Nat.Coprime 7 9).mul_dvd_of_dvd_of_dvd h7C hd))
    have hp : Q.toSubgroup ≠ ⊤ := fun ht => by
      rw [show Nat.card Q = Nat.card Q.toSubgroup from rfl,ht,card_top,hG] at hQ
      contradiction
    have hb : Q.toSubgroup = ⊥ := eq_bot_iff.mpr (fun a ha => by
      apply eq_one_of_centralizes_abelian_sylow_normalizer Q hp ha
      exact (le_centralizer_iff.mp (show N ≤ centralizer (Q : Set G) from he.ge)) ha)
    rw [show Nat.card Q = Nat.card Q.toSubgroup from rfl,hb,card_bot] at hQ
    contradiction

end Erdos1160.SeedThirteen
