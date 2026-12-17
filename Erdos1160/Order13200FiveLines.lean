module

public import Erdos1160.SeedFourteenLinkedOrderScreens
public import Erdos1160.SharedPrimeSquareIntersection
public import Erdos1160.CrossSylowAction
public import Erdos1160.PrimeLineNormalizer
import all Erdos1160.Order7200LineFlags

@[expose] public section

open Subgroup

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem order13200_five_lines (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 13200)
    (hns : ¬ Group.IsSolvable G) :
    Nat.card (Sylow 5 G) = 176 ∧ ∀ P Q : Sylow 5 G, P ≠ Q → P.toSubgroup ⊓ Q.toSubgroup = ⊥ := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨h3,h11⟩ := order13200_sylow_three_eleven_counts G hG hns
  have hN {p : ℕ} [Fact p.Prime] (Q : Sylow p G) (hQ : Nat.card (Sylow p G) = 100) :
      Nat.card (normalizer (Q : Set G)) = 132 := by
    have hh := (normalizer (Q : Set G)).card_mul_index
    rw [← Q.card_eq_index_normalizer,hQ,hG] at hh
    omega
  have hP (P : Sylow 5 G) := sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 528) hG (by decide)
  let U : Sylow 5 G := default
  obtain ⟨hd,hpos,hmod,hf⟩ := cross_sylow_count U (hG ▸ (by decide : 5 ∣ 13200)) hns (hP U).2
  have hn (P Q : Sylow 5 G) (hne : P ≠ Q) (hR : Nat.card ↥(P.toSubgroup ⊓ Q.toSubgroup) = 5) : False := by
    let R := P.toSubgroup ⊓ Q.toSubgroup
    let H := normalizer (R : Set G)
    obtain ⟨hH,hi,hF,b,hb,hb1,hbm,k,hk,hlo,hbound,hflag⟩ :=
      shared_line_conditions_of_pair (m := 528) hG (by decide) (by decide) (by decide) P Q hne hR
    have hq {p : ℕ} [Fact p.Prime] (hcop : p.Coprime (5-1))
        (hc : ∀ Q : Sylow p G, Nat.card Q = p) (hs : Nat.card (Sylow p G) = 100) : ¬p ∣ Nat.card H := by
      intro h
      obtain ⟨T,hT⟩ := exists_reciprocal_sylow_normalizer_for_line (q := p) R hR hcop hc h
      rw [hN T hs] at hT
      exact (by decide : ¬ 5 ∣ 132) hT
    have ha := hq (by decide : Nat.Coprime 3 (5-1))
      (fun T => (sylow_card_index_of_card_eq_prime_pow_mul T (a := 1) (k := 4400) hG (by decide)).1) h3
    have he := hq (by decide : Nat.Coprime 11 (5-1))
      (fun T => (sylow_card_index_of_card_eq_prime_pow_mul T (a := 1) (k := 1200) hG (by decide)).1) h11
    have hcard : Nat.card H = 13200 / H.index := by
      rw [← hG,← H.card_mul_index,Nat.mul_div_cancel _ (Nat.pos_of_ne_zero H.index_ne_zero_of_finite)]
    rw [hcard] at ha he
    have test : ∀ r ∈ (528 : ℕ).divisors, 1 < r → r ≡ 1 [MOD 5] → (r ≤ 32 → 13200 ∣ r.factorial) →
        ¬ (528 / r).Coprime ((5 ^ 2 - 1) * (5 ^ 2 - 5)) →
        ∀ d ∈ (528 : ℕ).divisors, 1 < d → (d ≤ 32 → 13200 ∣ d.factorial) →
          ¬ 3 ∣ 13200 / d → ¬ 11 ∣ 13200 / d →
          ∀ b ∈ (528 / d).divisors, 1 < b → b ≡ 1 [MOD 5] → ∀ k ∈ Finset.range (d+1),
          d % 5 ≤ k → k * (b * (k - 1) + 1 - k) ≤ d → d*b ≠ r*k := by decide +kernel
    exact test _ hd hpos hmod (fun _ => hG ▸ hf) (actual_prime_square_normalizer_not_coprime U (hP U).1 (hP U).2 hns) _
      (Nat.mem_divisors.mpr ⟨hi,by decide⟩) (H.one_lt_index_of_ne_top hH) (fun _ => hF)
      ha he _ hb hb1 hbm _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hlo hbound hflag
  refine ⟨?_,?_⟩
  · by_contra h
    have ht : ∀ r ∈ (528 : ℕ).divisors, 1 < r → r ≡ 1 [MOD 5] → r ≠ 176 → ¬ 25 ∣ r - 1 := by decide +kernel
    obtain ⟨P,Q,hne,hR⟩ := exists_shared_sylow_subgroup_of_count (v := 5) (fun P => (hP P).1)
      (by decide : 0 < 5 ^ 2) (ht _ hd hpos hmod h) (by decide +kernel)
    exact hn P Q hne hR
  · intro P Q hne
    let R := P.toSubgroup ⊓ Q.toSubgroup
    have hdr := card_dvd_of_le (show R ≤ P.toSubgroup from inf_le_left)
    rw [(hP P).1] at hdr
    have hh : Nat.card R = 1 ∨ Nat.card R = 5 ∨ Nat.card R = 25 :=
      (by decide : ∀ d ∈ (25 : ℕ).divisors, d = 1 ∨ d = 5 ∨ d = 25) _ (Nat.mem_divisors.mpr ⟨hdr,by decide⟩)
    rcases hh with h | h | h
    · exact R.eq_bot_of_card_eq h
    · exact (hn P Q hne h).elim
    · have h₁ := eq_of_le_of_card_ge (show R ≤ P.toSubgroup from inf_le_left) ((hP P).1.trans h.symm).le
      have h₂ := eq_of_le_of_card_ge (show R ≤ Q.toSubgroup from inf_le_right) ((hP Q).1.trans h.symm).le
      exact (hne (Sylow.ext (h₁.symm.trans h₂))).elim

end Erdos1160.SeedFourteen
