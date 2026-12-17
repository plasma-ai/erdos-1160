module

public import Erdos1160.SharedPrimeSquareIntersection
public import Erdos1160.CrossSylowAction
import all Erdos1160.Order7200LineFlags

@[expose] public section

open Subgroup

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem square_sylow_counts {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {p m : ℕ} [Fact p.Prime] (hG : Nat.card G = 14700) (hn : 14700 = p ^ 2 * m)
    (hm : ¬p ∣ m) (hns : ¬ Group.IsSolvable G) (r s : ℕ)
    (hc : ∀ d ∈ m.divisors, 1 < d → d ≡ 1 [MOD p] → (d ≤ 32 → 14700 ∣ d.factorial) → d = r ∨ d = s) :
    Nat.card (Sylow p G) = r ∨ Nat.card (Sylow p G) = s := by
  let P : Sylow p G := default
  obtain ⟨_,hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (hG.trans hn) hm
  have hp : p ∣ Nat.card G := hG ▸ hn ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by decide : 2 ≠ 0)) m
  obtain ⟨hd,hpos,hmod,hf⟩ := cross_sylow_count P hp hns hi
  exact hc _ hd hpos hmod (fun _ => hG ▸ hf)

theorem order14700_five_line {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    [Fact (Nat.Prime 5)] (hG : Nat.card G = 14700) (hns : ¬ Group.IsSolvable G) :
    ∃ R : Subgroup G, Nat.card R = 5 ∧ Nat.card (normalizer (R : Set G)) = 150 := by
  have hP (P : Sylow 5 G) := sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 588) hG (by decide)
  have hr := square_sylow_counts (p := 5) (m := 588) hG (by decide) (by decide) hns 21 196 (by decide +kernel)
  have hnd : ¬5 ^ 2 ∣ Nat.card (Sylow 5 G) - 1 := by rcases hr with h | h <;> rw [h] <;> decide
  obtain ⟨P,Q,hne,hR⟩ := exists_shared_sylow_subgroup_of_count (v := 5) (fun P => (hP P).1)
    (by decide : 0 < 5 ^ 2) hnd (by decide +kernel)
  let R := P.toSubgroup ⊓ Q.toSubgroup
  let H := normalizer (R : Set G)
  obtain ⟨hH,hi,hf,b,hb,hpos,hmod,k,hk,hlo,hbound,hflag⟩ :=
    shared_line_conditions_of_pair (m := 588) hG (by decide) (by decide) (by decide) P Q hne hR
  have htab : ∀ d ∈ (588 : ℕ).divisors, 1 < d → (d ≤ 32 → 14700 ∣ d.factorial) →
      ∀ b ∈ (588 / d).divisors, 1 < b → b ≡ 1 [MOD 5] →
      ∀ k ∈ Finset.range (d + 1), d % 5 ≤ k → k * (b * (k - 1) + 1 - k) ≤ d →
        (d * b = 21 * k ∨ d * b = 196 * k) → d = 98 := by decide +kernel
  have hd : H.index = 98 := htab _ (Nat.mem_divisors.mpr ⟨hi,by decide⟩) (H.one_lt_index_of_ne_top hH)
    (fun _ => hf) _ hb hpos hmod _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hlo hbound
    (hr.elim (fun h => Or.inl (h ▸ hflag)) (fun h => Or.inr (h ▸ hflag)))
  have hc := H.card_mul_index
  rw [hd,hG] at hc
  exact ⟨R,hR,show Nat.card H = 150 by omega⟩

theorem order14700_seven_lines {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    [Fact (Nat.Prime 7)] (hG : Nat.card G = 14700) (hns : ¬ Group.IsSolvable G) :
    Nat.card (Sylow 7 G) = 50 ∧
      ∀ P Q : Sylow 7 G, P ≠ Q → P.toSubgroup ⊓ Q.toSubgroup = ⊥ := by
  have hP (P : Sylow 7 G) := sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 300) hG (by decide)
  have hr := square_sylow_counts (p := 7) (m := 300) hG (by decide) (by decide) hns 15 50 (by decide +kernel)
  have hn (P Q : Sylow 7 G) (hne : P ≠ Q) (hR : Nat.card ↥(P.toSubgroup ⊓ Q.toSubgroup) = 7) : False := by
    let H := normalizer ((P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) : Set G)
    obtain ⟨hH,hi,hf,b,hb,hpos,hmod,k,hk,hlo,hbound,hflag⟩ :=
      shared_line_conditions_of_pair (m := 300) hG (by decide) (by decide) (by decide) P Q hne hR
    have htab : ∀ d ∈ (300 : ℕ).divisors, 1 < d → (d ≤ 32 → 14700 ∣ d.factorial) →
        ∀ b ∈ (300 / d).divisors, 1 < b → b ≡ 1 [MOD 7] →
        ∀ k ∈ Finset.range (d + 1), d % 7 ≤ k → k * (b * (k - 1) + 1 - k) ≤ d →
          ¬ (d * b = 15 * k ∨ d * b = 50 * k) := by decide +kernel
    exact htab _ (Nat.mem_divisors.mpr ⟨hi,by decide⟩) (H.one_lt_index_of_ne_top hH)
      (fun _ => hf) _ hb hpos hmod _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hlo hbound
      (hr.elim (fun h => Or.inl (h ▸ hflag)) (fun h => Or.inr (h ▸ hflag)))
  refine ⟨hr.resolve_left fun h => ?_,?_⟩
  · obtain ⟨P,Q,hne,hR⟩ := exists_shared_sylow_subgroup_of_count (v := 7) (fun P => (hP P).1)
      (by decide : 0 < 7 ^ 2) (h ▸ (by decide : ¬7 ^ 2 ∣ 15 - 1)) (by decide +kernel)
    exact hn P Q hne hR
  · intro P Q hne
    let R := P.toSubgroup ⊓ Q.toSubgroup
    have hd := card_dvd_of_le (show R ≤ P.toSubgroup from inf_le_left)
    rw [(hP P).1] at hd
    have hh : Nat.card R = 1 ∨ Nat.card R = 7 ∨ Nat.card R = 49 :=
      (by decide : ∀ d ∈ (49 : ℕ).divisors, d = 1 ∨ d = 7 ∨ d = 49) _ (Nat.mem_divisors.mpr ⟨hd,by decide⟩)
    rcases hh with h | h | h
    · exact R.eq_bot_of_card_eq h
    · exact (hn P Q hne h).elim
    · have h₁ := eq_of_le_of_card_ge (show R ≤ P.toSubgroup from inf_le_left) ((hP P).1.trans h.symm).le
      have h₂ := eq_of_le_of_card_ge (show R ≤ Q.toSubgroup from inf_le_right) ((hP Q).1.trans h.symm).le
      exact (hne (Sylow.ext (h₁.symm.trans h₂))).elim

end Erdos1160.SeedFourteen
