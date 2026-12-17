module

public import Erdos1160.PrimeSquareLineMultiplicity
public import Erdos1160.SharedSylowPermutationDegree
import all Erdos1160.Order7200LineFlags

@[expose] public section

open Subgroup
open Erdos1160.SeedThirteen.Order7200

namespace Erdos1160.SeedFourteen

theorem shared_line_multiplicity_of_pair {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {p n m : ℕ} [Fact p.Prime] (hG : Nat.card G = n) (hn : n = p ^ 2 * m)
    (hm : ¬p ∣ m) (hm1 : 1 < m) (P Q : Sylow p G) (hPQ : P ≠ Q)
    (hR : Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) = p) :
    let H := normalizer ((P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) : Set G)
    H ≠ ⊤ ∧ H.index ∣ m ∧ n ∣ H.index.factorial ∧
      ∃ b ∈ (m / H.index).divisors, b = Nat.card (Sylow p H) ∧ 1 < b ∧ b ≡ 1 [MOD p] ∧
      ∃ k ≤ H.index, H.index % p ≤ k ∧ k * (b * (k - 1) + 1 - k) ≤ H.index ∧
        H.index * b = Nat.card (Sylow p G) * k := by
  have hp := (Fact.out : p.Prime)
  have hP (P : Sylow p G) : Nat.card P = p ^ 2 ∧ P.index = m :=
    sylow_card_index_of_card_eq_prime_pow_mul P (hG.trans hn) hm
  have hf (H : Subgroup G) (hH : H ≠ ⊤) : n ∣ H.index.factorial := by
    obtain ⟨f,hf⟩ := exists_embedding_of_simple_subgroup_index H hH rfl
    have hd := card_dvd_of_injective f hf
    rwa [Nat.card_perm,Nat.card_fin,hG] at hd
  have hne (K : Subgroup G) (hk : 1 < Nat.card K) (hless : Nat.card K < n) :
      normalizer (K : Set G) ≠ ⊤ := by
    intro he
    let : K.Normal := normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K with rfl | rfl
    · rw [card_bot] at hk
      omega
    · rw [card_top,hG] at hless
      omega
  have hpsq : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide)
  have hu : p ^ 2 < n := by rw [hn]; exact lt_mul_of_one_lt_right (by positivity) hm1
  let R := P.toSubgroup ⊓ Q.toSubgroup
  let H := normalizer (R : Set G)
  have hNH := hne R (hR ▸ hp.one_lt) (hR ▸ (show p < n from
    (Nat.le_pow (by decide : 0 < 2)).trans_lt hu))
  have hle (T : Sylow p G) (hRT : R ≤ T) : T.toSubgroup ≤ H := by
    let : IsMulCommutative T := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) (hP T).1
    exact (le_centralizer_iff.mp (hRT.trans T.le_centralizer)).trans (centralizer_le_normalizer _)
  have hPH := hle P inf_le_left
  have hQH := hle Q inf_le_right
  let A := P.subtype hPH
  let B := Q.subtype hQH
  have hA : Nat.card A = p ^ 2 := (Nat.card_congr (subgroupOfEquivOfLe hPH).toEquiv).trans (hP P).1
  let : Nontrivial (Sylow p H) := ⟨⟨A,B,fun h => hPQ (Sylow.subtype_injective h)⟩⟩
  have hcard := A.card_mul_index
  rw [hA] at hcard
  have hmul : m = A.index * H.index := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < p ^ 2)
    rw [← hn,← Nat.mul_assoc,hcard,H.card_mul_index,hG]
  have hiA : A.index = m / H.index := by rw [hmul,Nat.mul_div_cancel _ (Nat.pos_of_ne_zero H.index_ne_zero_of_finite)]
  have hd : Nat.card (Lines R) = H.index := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := H))
    rw [card_lines_mul_normalizer, Nat.mul_comm H.index, H.card_mul_index]
  obtain ⟨k,hk,hmod,hbound,hflags⟩ := PrimeSquareLineGraph.exists_line_multiplicity_bound
    (fun T => (hP T).1) hR P (show R ≤ P.toSubgroup from inf_le_left) hd (r := Nat.card (Sylow p H)) rfl
  exact ⟨hNH,(hP P).2 ▸ index_dvd_of_le hPH,hf _ hNH,_,
    Nat.mem_divisors.mpr ⟨hiA ▸ A.card_dvd_index,hiA ▸ A.toSubgroup.index_ne_zero_of_finite⟩,
    rfl,Finite.one_lt_card,card_sylow_modEq_one p H,k,hk,hmod,hbound,hflags⟩

theorem shared_line_conditions_of_pair {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {p n m : ℕ} [Fact p.Prime] (hG : Nat.card G = n) (hn : n = p ^ 2 * m)
    (hm : ¬p ∣ m) (hm1 : 1 < m) (P Q : Sylow p G) (hPQ : P ≠ Q)
    (hR : Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) = p) :
    let H := normalizer ((P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) : Set G)
    H ≠ ⊤ ∧ H.index ∣ m ∧ n ∣ H.index.factorial ∧
      ∃ b ∈ (m / H.index).divisors, 1 < b ∧ b ≡ 1 [MOD p] ∧
      ∃ k ≤ H.index, H.index % p ≤ k ∧ k * (b * (k - 1) + 1 - k) ≤ H.index ∧
        H.index * b = Nat.card (Sylow p G) * k := by
  obtain ⟨ht, hi, hf, b, hb, _, hpos, hmod, hk⟩ :=
    shared_line_multiplicity_of_pair hG hn hm hm1 P Q hPQ hR
  exact ⟨ht, hi, hf, b, hb, hpos, hmod, hk⟩

end Erdos1160.SeedFourteen
