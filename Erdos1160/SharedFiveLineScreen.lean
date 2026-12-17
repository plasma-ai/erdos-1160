module

public import Erdos1160.SharedFiveSmallNormalizer
public import Erdos1160.CrossSylowAction
import all Erdos1160.Order7200LineFlags

@[expose] public section

open Subgroup Finset
open Erdos1160.SeedThirteen.Order7200

namespace Erdos1160.SeedFourteen

local instance sharedFiveLinePrime : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Retain the actual normalizer and its Sylow count while screening a
shared line. The three excluded orders all have a unique Sylow subgroup. -/
theorem shared_five_pair_screen {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {n m : ℕ} (hG : Nat.card G = n) (hn : n = 5 ^ 2 * m) (hm : ¬5 ∣ m) (hm1 : 1 < m)
    (P Q : Sylow 5 G) (hne : P ≠ Q)
    (hL : Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) = 5) :
    let L := P.toSubgroup ⊓ Q.toSubgroup
    let H := normalizer (L : Set G)
    let b := Nat.card (Sylow 5 H)
    let d := H.index
    d ∈ m.divisors ∧ 1 < d ∧ (d ≤ 32 → n ∣ d.factorial) ∧ Nat.card (Lines L) = d ∧
      b ∈ (m / d).divisors ∧ 1 < b ∧ b ≡ 1 [MOD 5] ∧ n / d ≠ 150 ∧ n / d ≠ 450 ∧ n / d ≠ 1350 ∧
      ∃ k ∈ range (d + 1), d % 5 ≤ k ∧ k * (b * (k - 1) + 1 - k) ≤ d ∧
        d * b = Nat.card (Sylow 5 G) * k := by
  classical
  have hP (S : Sylow 5 G) := sylow_card_index_of_card_eq_prime_pow_mul S (a := 2) (k := m) (hG.trans hn) hm
  let L := P.toSubgroup ⊓ Q.toSubgroup
  let H := normalizer (L : Set G)
  obtain ⟨hH, hi, hfact, _⟩ := shared_line_conditions_of_pair hG hn hm hm1 P Q hne hL
  let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) (hP P).1
  let : IsMulCommutative Q := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) (hP Q).1
  have hPH : P.toSubgroup ≤ H := (le_centralizer_iff.mp ((show L ≤ P.toSubgroup from inf_le_left).trans P.le_centralizer)).trans (centralizer_le_normalizer _)
  have hQH : Q.toSubgroup ≤ H := (le_centralizer_iff.mp ((show L ≤ Q.toSubgroup from inf_le_right).trans Q.le_centralizer)).trans (centralizer_le_normalizer _)
  let A := P.subtype hPH
  let B := Q.subtype hQH
  let : Nontrivial (Sylow 5 H) := ⟨⟨A, B, fun he => hne (Sylow.subtype_injective he)⟩⟩
  have hA : Nat.card A = 5 ^ 2 := (Nat.card_congr (subgroupOfEquivOfLe hPH).toEquiv).trans (hP P).1
  have hmul : m = A.index * H.index := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5 ^ 2)
    rw [← hn, ← Nat.mul_assoc, ← hA, A.card_mul_index, H.card_mul_index, hG]
  have hiA : A.index = m / H.index := by rw [hmul, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero H.index_ne_zero_of_finite)]
  have hcardH : Nat.card H = n / H.index := by rw [← hG, ← H.card_mul_index, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero H.index_ne_zero_of_finite)]
  have hd : Nat.card (Lines L) = H.index := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := H))
    rw [card_lines_mul_normalizer, Nat.mul_comm H.index, H.card_mul_index]
  have hnot := false_of_two_sylow_five_small_overgroup (hP P).1 hne H hPH hQH
  rw [hcardH] at hnot
  obtain ⟨k, hk, hlo, hbd, hf⟩ := PrimeSquareLineGraph.exists_line_multiplicity_bound
    (fun S => (hP S).1) hL P (show L ≤ P.toSubgroup from inf_le_left) hd (r := Nat.card (Sylow 5 H)) rfl
  exact ⟨Nat.mem_divisors.mpr ⟨hi, by omega⟩,
    H.one_lt_index_of_ne_top hH, (fun _ => hfact), hd,
    Nat.mem_divisors.mpr ⟨hiA ▸ A.card_dvd_index, hiA ▸ A.toSubgroup.index_ne_zero_of_finite⟩,
    Finite.one_lt_card, card_sylow_modEq_one 5 H, (fun he => hnot (Or.inl (he ▸ (by decide : 150 ∣ 300 ∧ 150 < 300)))),
    (fun he => hnot (Or.inr (Or.inl he))), (fun he => hnot (Or.inr (Or.inr he))),
    k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), hlo, hbd, hf⟩

theorem exists_shared_five_screen {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {n m : ℕ} (hG : Nat.card G = n) (hn : n = 5 ^ 2 * m) (hm : ¬5 ∣ m) (hm1 : 1 < m) (hns : ¬Group.IsSolvable G)
    (hcount : ∀ r ∈ m.divisors, 1 < r → r ≡ 1 [MOD 5] → (r ≤ 32 → n ∣ r.factorial) → ¬25 ∣ r-1) :
    ∃ P Q : Sylow 5 G, P ≠ Q ∧
      let r := Nat.card (Sylow 5 G)
      let L := P.toSubgroup ⊓ Q.toSubgroup
      let H := normalizer (L : Set G)
      let b := Nat.card (Sylow 5 H)
      let d := H.index
      Nat.card L = 5 ∧ r ∈ m.divisors ∧ 1 < r ∧ r ≡ 1 [MOD 5] ∧ (r ≤ 32 → n ∣ r.factorial) ∧
      d ∈ m.divisors ∧ 1 < d ∧ (d ≤ 32 → n ∣ d.factorial) ∧ Nat.card (Lines L) = d ∧
      b ∈ (m / d).divisors ∧ 1 < b ∧ b ≡ 1 [MOD 5] ∧ n / d ≠ 150 ∧ n / d ≠ 450 ∧ n / d ≠ 1350 ∧
      ∃ k ∈ range (d+1), d%5 ≤ k ∧ k*(b*(k-1)+1-k) ≤ d ∧ d*b = r*k := by
  classical
  have hP (S : Sylow 5 G) := sylow_card_index_of_card_eq_prime_pow_mul S (a := 2) (k := m) (hG.trans hn) hm
  let U : Sylow 5 G := default
  obtain ⟨hmem,hpos,hmod,hfac⟩ := cross_sylow_count U (hG ▸ hn ▸ (dvd_mul_of_dvd_left (by decide : 5 ∣ 5 ^ 2) m)) hns (hP U).2
  rw [hG] at hfac
  obtain ⟨P,Q,hne,hL⟩ := exists_shared_sylow_subgroup_of_count (v := 5) (fun S => (hP S).1)
    (by decide : 0 < 5 ^ 2) (hcount _ hmem hpos hmod (fun _ => hfac)) (by decide +kernel)
  exact ⟨P, Q, hne, hL, hmem, hpos, hmod, (fun _ => hfac),
    shared_five_pair_screen hG hn hm hm1 P Q hne hL⟩

end Erdos1160.SeedFourteen
