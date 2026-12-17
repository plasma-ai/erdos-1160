module

public import Erdos1160.SharedFiveSmallNormalizer
public import Erdos1160.CrossSylowAction
import all Erdos1160.Order7200LineFlags

@[expose] public section

open Subgroup Equiv
open Erdos1160.SeedThirteen.Order7200

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

local instance order10800SharedDegreePrime5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

theorem order10800_shared_line (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 10800) (hns : ¬ Group.IsSolvable G) :
    ∃ (P Q : Sylow 5 G), P ≠ Q ∧
      let L := P.toSubgroup ⊓ Q.toSubgroup
      Nat.card L = 5 ∧ (normalizer (L : Set G)).index = 12 ∧
      Nat.card (Sylow 5 (normalizer (L : Set G))) = 6 := by
  have hP (S : Sylow 5 G) := sylow_card_index_of_card_eq_prime_pow_mul S (a := 2) (k := 432) hG (by decide)
  let U : Sylow 5 G := default
  obtain ⟨hm,hpos,hmod,hf⟩ := cross_sylow_count U (hG ▸ (by decide : 5 ∣ 10800)) hns (hP U).2
  have hscreen := actual_prime_square_normalizer_not_coprime U (hP U).1 (hP U).2 hns
  have htab₁ : ∀ r ∈ (432 : ℕ).divisors, 1 < r → r ≡ 1 [MOD 5] → (r ≤ 32 → 10800 ∣ r.factorial) →
      ¬(432 / r).Coprime ((5 ^ 2 - 1) * (5 ^ 2 - 5)) →
      (r = 16 ∨ r = 36 ∨ r = 216) ∧ ¬5 ^ 2 ∣ r-1 := by decide +kernel
  obtain ⟨hr,hnot⟩ := htab₁ _ hm hpos hmod (fun _ => hG ▸ hf) hscreen
  obtain ⟨P,Q,hne,hL⟩ := exists_shared_sylow_subgroup_of_count (v := 5) (fun P => (hP P).1)
    (by decide : 0 < 5 ^ 2) hnot (by decide +kernel)
  let L := P.toSubgroup ⊓ Q.toSubgroup
  let H := normalizer (L : Set G)
  obtain ⟨hH,hi,hfact,b,hb,hbpos,hbm,k,hk,hlo,hbound,hflag⟩ :=
    shared_line_conditions_of_pair (m := 432) hG (by decide) (by decide) (by decide) P Q hne hL
  have htab₂ : ∀ r ∈ ({16,36,216} : Finset ℕ), ∀ d ∈ (432 : ℕ).divisors, 1 < d → (d ≤ 32 → 10800 ∣ d.factorial) →
      ∀ b ∈ (432 / d).divisors, 1 < b → b ≡ 1 [MOD 5] →
      ∀ k ∈ Finset.range (d+1), d % 5 ≤ k → k * (b * (k-1)+1-k) ≤ d → d*b = r*k →
        (d = 12 ∧ r = 36) ∨ ((d = 36 ∨ d = 72) ∧ r = 216) := by decide +kernel
  have hrow := htab₂ _ (by simpa using hr) _ (Nat.mem_divisors.mpr ⟨hi,by decide⟩) (H.one_lt_index_of_ne_top hH)
    (fun _ => hfact) _ hb hbpos hbm _ (Finset.mem_range.mpr (by omega)) hlo hbound hflag
  have hc := H.card_mul_index.trans hG
  rcases hrow with ⟨hd,hr⟩ | ⟨hd,hr⟩
  · refine ⟨P,Q,hne,hL,hd,?_⟩
    have hd' : Nat.card (Lines L) = 12 := by
      have h := card_lines_mul_normalizer L
      change Nat.card (Lines L) * Nat.card H = Nat.card G at h
      rw [hd] at hc
      rw [hG,show Nat.card H = 900 by omega] at h
      omega
    let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) (hP P).1
    let : IsMulCommutative Q := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) (hP Q).1
    have hPH : P.toSubgroup ≤ H := (le_centralizer_iff.mp ((show L ≤ P.toSubgroup from inf_le_left).trans P.le_centralizer)).trans (centralizer_le_normalizer _)
    have hQH : Q.toSubgroup ≤ H := (le_centralizer_iff.mp ((show L ≤ Q.toSubgroup from inf_le_right).trans Q.le_centralizer)).trans (centralizer_le_normalizer _)
    let A := P.subtype hPH
    let B := Q.subtype hQH
    let : Nontrivial (Sylow 5 H) := ⟨⟨A,B,fun he => hne (Sylow.subtype_injective he)⟩⟩
    have hA : Nat.card A = 25 := (Nat.card_congr (subgroupOfEquivOfLe hPH).toEquiv).trans (hP P).1
    have hind : A.index = 36 := by
      rw [hd] at hc
      rw [Subgroup.index_eq_card_div,hA,show Nat.card H = 900 by omega]
    obtain ⟨k,hk,hlo,hbound,hflags⟩ := PrimeSquareLineGraph.exists_line_multiplicity_bound
      (fun S => (hP S).1) hL P (show L ≤ P.toSubgroup from inf_le_left) hd' (r := Nat.card (Sylow 5 H)) rfl
    rw [hr] at hflags
    have ht : ∀ r ∈ (36 : ℕ).divisors, 1 < r → r ≡ 1 [MOD 5] →
        ∀ k ∈ Finset.range 13, 12 % 5 ≤ k → k * (r * (k-1)+1-k) ≤ 12 → 12*r=36*k → r=6 := by decide +kernel
    exact ht _ (Nat.mem_divisors.mpr ⟨hind ▸ A.card_dvd_index,by decide⟩) Finite.one_lt_card
      (card_sylow_modEq_one 5 H) k (Finset.mem_range.mpr (by omega)) hlo hbound hflags
  · have hN := (normalizer (P : Set G)).card_mul_index.trans hG
    rw [← P.card_eq_index_normalizer,hr] at hN
    have hproper : P.toSubgroup ≠ ⊤ := by
      intro he
      have hh := (hP P).1
      change Nat.card P.toSubgroup = 25 at hh
      rw [he,card_top,hG] at hh
      contradiction
    have hdiv : Nat.card H ∣ 300 := by
      rcases hd with he | he <;> rw [he] at hc
      · rw [show Nat.card H = 300 by omega]
      · rw [show Nat.card H = 150 by omega]
        decide
    exact (false_of_shared_five_line_inverting_normalizer P Q (hP P).1 (hP Q).1 hproper hne
      (by omega) hL hdiv).elim

end Erdos1160.SeedFourteen
