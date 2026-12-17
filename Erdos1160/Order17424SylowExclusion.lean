module

public import Erdos1160.FiniteOddNonsolvableCounts
import Erdos1160.SimpleAbelianSylowTransfer
import Erdos1160.SylowCore
import all Erdos1160.Order1260SimpleDivisors
import all Erdos1160.Order3960RadicalQuotients

/-! # No simple groups of order 17424 -/

@[expose] public section

open Subgroup

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
/-- A simple group of order 17424 would have a self-normalizing abelian Sylow subgroup. -/
theorem gWith_order17424_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 17424 = 0 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hempty : {G : FiniteGrp.{0} | Nat.card G = 17424 ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG, hs⟩
    let : IsSimpleGroup G := hs
    have hns : ¬ Group.IsSolvable G := by
      intro hv
      let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr hv)
      have hv := IsSimpleGroup.prime_card (α := G)
      rw [hG] at hv
      have he := (Nat.dvd_prime hv).mp (by decide : 2 ∣ 17424)
      omega
    let P : Sylow 11 G := default
    obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 144) hG (by decide)
    have hproper := sylow_ne_top_of_not_solvable hns P
    let N := normalizer (P : Set G)
    have hN : N ≠ ⊤ := by
      intro ht
      let : P.toSubgroup.Normal := normalizer_eq_top_iff.mp ht
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup with hb | ht
      · exact P.ne_bot_of_dvd_card (hG ▸ (by decide : 11 ∣ 17424)) hb
      · exact hproper ht
    have hgt : 1 < Nat.card (Sylow 11 G) := P.card_eq_index_normalizer ▸ one_lt_index_of_ne_top hN
    have hdiv : Nat.card (Sylow 11 G) ∈ (144 : ℕ).divisors := Nat.mem_divisors.mpr ⟨
      hi ▸ P.card_dvd_index, by decide⟩
    have hcases : ∀ d ∈ (144 : ℕ).divisors, 1 < d → d ≡ 1 [MOD 11] → d = 12 ∨ d = 144 := by decide +kernel
    have hcount : Nat.card (Sylow 11 G) = 144 := by
      rcases hcases _ hdiv hgt (card_sylow_modEq_one 11 G) with h12 | h144
      · have hd := card_dvd_of_injective _ (injective_sylow_action_of_simple hgt)
        rw [Nat.card_perm, hG, h12] at hd
        exact ((by decide : ¬ 17424 ∣ Nat.factorial 12) hd).elim
      · exact h144
    have hm := N.card_mul_index
    rw [← P.card_eq_index_normalizer, hcount, hG] at hm
    have hcard : Nat.card N = 121 := by omega
    have hself : N = P.toSubgroup :=
      (eq_of_le_of_card_ge P.le_normalizer (hcard.trans hP.symm).le).symm
    let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq hP
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) 11 (by rw [hP]; decide)
    have hzc : (z : G) ∈ centralizer (N : Set G) := by
      rw [hself]
      exact P.le_centralizer z.property
    have hz1 : z = 1 := Subtype.ext (eq_one_of_centralizes_abelian_sylow_normalizer P hproper z.property hzc)
    exact (by decide : (11 : ℕ) ≠ 1) (hz.symm.trans (hz1 ▸ orderOf_one))
  simp [gWith, hempty]

end Erdos1160.SeedFifteen

/-- info: 'Erdos1160.SeedFifteen.gWith_order17424_simple_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFifteen.gWith_order17424_simple_eq_zero
