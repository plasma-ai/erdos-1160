module

public import Erdos1160.Order20160Seven
public import Erdos1160.Order20160Traces
public import Erdos1160.PrimeCharacterCensus

/-! # The Sylow five-subgroups at order 20160 -/

@[expose] public section

open Finset Subgroup Erdos1160.CharacterRows

namespace Erdos1160.Order20160

set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

local instance fivePrime : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
local instance primeTwoFive : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem five_count (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 20160)
    (h : ∀ H : Subgroup G, H ≠ ⊤ → Nat.card H ≤ 360) :
    Nat.card (Sylow 5 G) = 336 ∨ Nat.card (Sylow 5 G) = 2016 := by
  classical
  by_contra hbad
  have hr : Nat.card (Sylow 5 G) = 56 ∨ Nat.card (Sylow 5 G) = 126 := by
    have := (remaining_sylow_counts G hG h).1
    omega
  let : Fintype G := Fintype.ofFinite G
  have hns := not_solvable hG
  let P : Sylow 5 G := default
  have hP : Nat.card P = 5 := by rw [P.card_eq_multiplicity, hG]; decide +kernel
  have hN : Nat.card (normalizer (P : Set G)) = 360 ∨
      Nat.card (normalizer (P : Set G)) = 160 := by
    have he := (normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer, hG] at he
    rcases hr with hr | hr <;> rw [hr] at he <;> omega
  obtain ⟨t, c, ht, hdiv, hsize, hc, v, s, a, D, E, hs, he', hne, hk, hE, hn, hw,
    u, hu, f, hsum, h8, htr, hres⟩ := prime_character_constraints hns P hP
  have ht' : ∀ t ∈ (4 : ℕ).divisors, 1 < t → t = 2 ∨ t = 4 := by decide
  rcases ht' _ (Nat.mem_divisors.mpr ⟨hdiv, by decide⟩) ht with rfl | rfl
  · have hc2 : 2 ∣ c := by omega
    have hd := h8 hc2 3 (by change 8 ∣ _; omega)
    rw [hG] at hu hd hres
    have force (b : ℕ) (hb : b ∈ ({63, 64} : Finset ℕ)) : InvolutionValue 20160 5 u b := by
      by_contra hf
      apply Bool.false_ne_true ((test_five_two b hb).symm.trans ?_)
      refine characterSearch_of_rows (by decide) ht Irr.degreeNat Irr.one degree_one
        (degree_mem hG (by decide) hns) (degree_sum hG) v s a D 1 E hs he' hne hk
        (.inr (one_dvd _)) hE hn hw ?_
      intro z hz
      rcases hres b (.inr ⟨hc2, hf⟩) z hz with hh | ⟨hh, hl, hd'⟩
      · exact .inl hh
      exact .inr ⟨hh, .inr (hl.resolve_left (by omega)), hd'⟩
    rw [← SeedThirteen.socleFactoredDivisors_eq] at hu
    exact five_traces u hu hd (force 63 (by decide)) (force 64 (by decide))
  · have heven : 2 ∣ Nat.card G := by rw [hG]; decide
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 heven
    have htest := test_of_full_normalizer (by decide) heven hns y P hy
      (fun _ h => (h (by rw [hc]; omega)).elim) hP hc hsize (by omega)
    rw [hG] at htest
    rcases hN with hN | hN
    · rw [show c = 18 by omega, test_five_more] at htest
      contradiction
    · rw [show c = 8 by omega, test_five_four] at htest
      contradiction

end Erdos1160.Order20160

/-- info: 'Erdos1160.Order20160.five_count' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order20160.five_count
