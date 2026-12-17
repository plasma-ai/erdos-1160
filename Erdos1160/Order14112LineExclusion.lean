module

public import Erdos1160.SharedPrimeSquareIntersection
public import Erdos1160.CrossSylowAction
import all Erdos1160.Order7200LineFlags

@[expose] public section

open Subgroup

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem false_of_thirty_six_seven_sylows {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {m n : ℕ} (hG : Nat.card G = n) (hn : n = 7 ^ 2 * m) (hm : ¬ 7 ∣ m) (hm1 : 1 < m)
    (hns : ¬ Group.IsSolvable G)
    (htable : ∀ d ∈ m.divisors, 1 < d → d ≡ 1 [MOD 7] → (d ≤ 32 → n ∣ d.factorial) →
      ¬ (m / d).Coprime ((7 ^ 2 - 1) * (7 ^ 2 - 7)) → d = 36)
    (htab : ∀ d ∈ m.divisors, 1 < d → (d ≤ 32 → n ∣ d.factorial) →
      ∀ b ∈ (m / d).divisors, 1 < b → b ≡ 1 [MOD 7] →
      ∀ k ∈ Finset.range (d + 1), d % 7 ≤ k → k * (b * (k - 1) + 1 - k) ≤ d →
        d * b ≠ 36 * k) : False := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hP (P : Sylow 7 G) := sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := m) (hG.trans hn) hm
  let U : Sylow 7 G := default
  obtain ⟨hd,hpos,hmod,hf⟩ := cross_sylow_count U (hG ▸ hn ▸ dvd_mul_of_dvd_left (by decide : 7 ∣ 7 ^ 2) m) hns (hP U).2
  have hr := htable _ hd hpos hmod (fun _ => hG ▸ hf) (actual_prime_square_normalizer_not_coprime U (hP U).1 (hP U).2 hns)
  obtain ⟨P,Q,hne,hR⟩ := exists_shared_sylow_subgroup_of_count (v := 7) (fun P => (hP P).1)
    (by decide : 0 < 7 ^ 2) (hr ▸ (by decide : ¬7 ^ 2 ∣ 36 - 1)) (by decide +kernel)
  let H := normalizer ((P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) : Set G)
  obtain ⟨hH,hi,hf,b,hb,hpos,hmod,k,hk,hlo,hbound,hflag⟩ :=
    shared_line_conditions_of_pair hG hn hm hm1 P Q hne hR
  exact htab _ (Nat.mem_divisors.mpr ⟨hi,by omega⟩) (H.one_lt_index_of_ne_top hH)
    (fun _ => hf) _ hb hpos hmod _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hlo hbound (hr ▸ hflag)

theorem false_of_order7056_simple {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 7056) (hns : ¬ Group.IsSolvable G) : False :=
  false_of_thirty_six_seven_sylows (m := 144) hG (by decide) (by decide) (by decide) hns
    (by decide +kernel) (by decide +kernel)

theorem false_of_order14112_simple {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 14112) (hns : ¬ Group.IsSolvable G) : False :=
  false_of_thirty_six_seven_sylows (m := 288) hG (by decide) (by decide) (by decide) hns
    (by decide +kernel) (by decide +kernel)

end Erdos1160.SeedFourteen
