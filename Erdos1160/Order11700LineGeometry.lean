module

public import Erdos1160.TwiceOddPrimeSquareSylow
public import Erdos1160.SharedPrimeSquareIntersection
public import Erdos1160.CrossSylowAction
import all Erdos1160.Order7200LineFlags

@[expose] public section

open Subgroup

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem order11700_five_lines {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    [Fact (Nat.Prime 5)] (hG : Nat.card G = 11700) (hns : ¬ Group.IsSolvable G) :
    Nat.card (Sylow 5 G) = 26 ∧
      ∀ P Q : Sylow 5 G, P ≠ Q → P.toSubgroup ⊓ Q.toSubgroup = ⊥ := by
  have hP (P : Sylow 5 G) := sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 468) hG (by decide)
  let U : Sylow 5 G := default
  obtain ⟨hm,hpos,hmod,hf⟩ := cross_sylow_count U (hG ▸ (by decide : 5 ∣ 11700)) hns (hP U).2
  have htable : ∀ r ∈ (468 : ℕ).divisors, 1 < r → r ≡ 1 [MOD 5] → (r ≤ 32 → 11700 ∣ r.factorial) →
      ¬ (468 / r).Coprime ((5 ^ 2 - 1) * (5 ^ 2 - 5)) → r = 156 ∨ r = 26 := by decide +kernel
  have hr := htable _ hm hpos hmod (fun _ => hG ▸ hf) (actual_prime_square_normalizer_not_coprime U (hP U).1 (hP U).2 hns)
  have hn (P Q : Sylow 5 G) (hne : P ≠ Q) (hR : Nat.card ↥(P.toSubgroup ⊓ Q.toSubgroup) = 5) : False := by
    let H := normalizer ((P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) : Set G)
    obtain ⟨hH,hi,hf,b,hb,hpos,hmod,k,hk,hlo,hbound,hflag⟩ :=
      shared_line_conditions_of_pair (m := 468) hG (by decide) (by decide) (by decide) P Q hne hR
    have htab : ∀ d ∈ (468 : ℕ).divisors, 1 < d → (d ≤ 32 → 11700 ∣ d.factorial) →
        ∀ b ∈ (468 / d).divisors, 1 < b → b ≡ 1 [MOD 5] →
        ∀ k ∈ Finset.range (d + 1), d % 5 ≤ k → k * (b * (k - 1) + 1 - k) ≤ d →
          (d * b = 156 * k ∨ d * b = 26 * k) → d = 26 ∨ d = 78 := by decide +kernel
    have hdeg : H.index = 26 ∨ H.index = 78 := htab _ (Nat.mem_divisors.mpr ⟨hi,by decide⟩) (H.one_lt_index_of_ne_top hH)
      (fun _ => hf) _ hb hpos hmod _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hlo hbound
      (hr.elim (fun h => Or.inl (h ▸ hflag)) (fun h => Or.inr (h ▸ hflag)))
    let R := P.toSubgroup ⊓ Q.toSubgroup
    have hle (S : Sylow 5 G) (hRS : R ≤ S.toSubgroup) : S.toSubgroup ≤ H := by
      let : IsMulCommutative S := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) (hP S).1
      exact (le_centralizer_iff.mp (hRS.trans S.le_centralizer)).trans (centralizer_le_normalizer _)
    let A := P.subtype (hle P inf_le_left)
    let B := Q.subtype (hle Q inf_le_right)
    have hc := H.card_mul_index
    rw [hG] at hc
    have hone : Nat.card (Sylow 5 H) = 1 := by
      rcases hdeg with h | h
      · rw [h] at hc
        exact prime_square_sylow_count_one_of_twice_odd (p := 5) (m := 9) (k := 225)
          (by change Nat.card H = 450; omega) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      · rw [h] at hc
        exact prime_square_sylow_count_one_of_twice_odd (p := 5) (m := 3) (k := 75)
          (by change Nat.card H = 150; omega) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    let : Subsingleton (Sylow 5 H) := Finite.card_le_one_iff_subsingleton.mp hone.le
    exact hne (Sylow.subtype_injective (Subsingleton.elim A B))
  refine ⟨hr.resolve_left fun h => ?_,?_⟩
  · obtain ⟨P,Q,hne,hR⟩ := exists_shared_sylow_subgroup_of_count (v := 5) (fun P => (hP P).1)
      (by decide : 0 < 5 ^ 2) (h ▸ (by decide : ¬5 ^ 2 ∣ 156 - 1)) (by decide +kernel)
    exact hn P Q hne hR
  · intro P Q hne
    let R := P.toSubgroup ⊓ Q.toSubgroup
    have hd := card_dvd_of_le (show R ≤ P.toSubgroup from inf_le_left)
    rw [(hP P).1] at hd
    have hh : Nat.card R = 1 ∨ Nat.card R = 5 ∨ Nat.card R = 25 :=
      (by decide : ∀ d ∈ (25 : ℕ).divisors, d = 1 ∨ d = 5 ∨ d = 25) _ (Nat.mem_divisors.mpr ⟨hd,by decide⟩)
    rcases hh with h | h | h
    · exact R.eq_bot_of_card_eq h
    · exact (hn P Q hne h).elim
    · have h₁ := eq_of_le_of_card_ge (show R ≤ P.toSubgroup from inf_le_left) ((hP P).1.trans h.symm).le
      have h₂ := eq_of_le_of_card_ge (show R ≤ Q.toSubgroup from inf_le_right) ((hP Q).1.trans h.symm).le
      exact (hne (Sylow.ext (h₁.symm.trans h₂))).elim

end Erdos1160.SeedFourteen
