module

public import Erdos1160.PrimeNormalizerFixedActions

@[expose] public section

open Equiv Subgroup

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem gWith_order21560_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 21560 = 0 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hempty : {G : FiniteGrp.{0} | Nat.card G = 21560 ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG,hs⟩
    let : IsSimpleGroup G := hs
    have hns : ¬ Group.IsSolvable G := by
      intro hv
      let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr hv)
      have hv := IsSimpleGroup.prime_card (α := G)
      rw [hG] at hv
      have he := (Nat.dvd_prime hv).mp (by decide : 2 ∣ 21560)
      omega
    let P : Sylow 7 G := default
    obtain ⟨hP,hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 440) hG (by decide)
    obtain ⟨hd,hr,hm,hfac⟩ := cross_sylow_count P (hG ▸ (by decide : 7 ∣ 21560)) hns hi
    have ht : ∀ r ∈ (440 : ℕ).divisors, 1 < r → r ≡ 1 [MOD 7] → r = 8 ∨ r = 22 := by decide +kernel
    have h22 : Nat.card (Sylow 7 G) = 22 := by
      rcases ht _ hd hr hm with h8 | h22
      · rw [h8,hG] at hfac
        exact ((by decide : ¬21560 ∣ Nat.factorial 8) hfac).elim
      · exact h22
    have htot := (normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer,h22,hG] at htot
    have hN : Nat.card (normalizer (P : Set G)) = 980 := by omega
    exact false_of_prime_normalizer_fixed_action (q := 5) P hP h22 (by decide)
      (by rw [hN]; decide) (by decide +kernel) (by decide +kernel)
  simp [gWith,hempty]

end Erdos1160.SeedFifteen

/-- info: 'Erdos1160.SeedFifteen.gWith_order21560_simple_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFifteen.gWith_order21560_simple_eq_zero
