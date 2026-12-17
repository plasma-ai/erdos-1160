module

public import Erdos1160.PrimePowerOneGeneratorCount
public import Erdos1160.SylowSubgroupInventory
public import Erdos1160.PrimeOrderPermutationInventory
import all Erdos1160.CumulativeTenPrimeTransfer
import all Erdos1160.Order3276And3672NormalPrimes
import all Erdos1160.SimplePrimeGenerationRank
import all Erdos1160.SeedFourteenSmallSylowActionCaps
import all Erdos1160.PrimeSylowNormalizerIncidence
import Erdos1160.SeedFourteenSingleSocleLiftCount

@[expose] public section

open Finset Subgroup Equiv Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem order520_has_normal_thirteen (G : FiniteGrp.{0}) (hG : Nat.card G = 520) :
    HasNormalPrime 13 G := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  rcases normal_prime_or_normal_complement_of_sylow_count (p := 13) (m := 40)
      (by decide) (by decide) (by decide) (by decide +kernel) hG with h | ⟨K,hK,hc⟩
  · exact h
  let : K.Normal := hK
  obtain ⟨L,hL,h5⟩ := normal_prime_in_normal_complement (q := 5) (k := 8)
    (by decide) (by decide) (by decide) (by decide +kernel) K hc
  let : L.Normal := hL
  apply lift_normal_prime_of_quotient (p := 13) (k := 5) hG L h5 (by decide) (by decide +kernel)
  intro Q hQ
  exact exists_normal_prime_of_card_mul_of_lt (by decide : Nat.Prime 13) (by decide : 0 < 8) (by decide) hQ

private theorem proper_sylow_thirteen_normal (H : Type) [Group H] [Finite H]
    (hd : Nat.card H ∣ 9360) (hlt : Nat.card H < 9360) (hp : 13 ∣ Nat.card H)
    (h2 : 2 ∣ Nat.card H) (hf : 9360 ∣ (9360 / Nat.card H).factorial)
    (Q : Sylow 13 H) (hQ : Nat.card Q = 13) : Q.toSubgroup.Normal := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have htest : ∀ k ∈ socleFactoredDivisors 9360, k < 9360 → 13 ∣ k → 2 ∣ k →
      (9360 / k ≤ 32 → 9360 ∣ (9360 / k).factorial) → ∀ r ∈ socleFactoredDivisors (k / 13),
        r ≡ 1 [MOD 13] → r = 1 ∨ k = 520 := by decide +kernel
  have hi := Q.card_dvd_index
  rw [index_eq_card_div, hQ] at hi
  have hpos : Nat.card H / 13 ≠ 0 := by
    have := Nat.le_of_dvd Nat.card_pos hp
    omega
  rcases htest _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩) hlt hp h2
      (fun _ => hf) _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hi, hpos⟩)
      (card_sylow_modEq_one 13 H) with hu | h
  · let : Subsingleton (Sylow 13 H) := Finite.card_le_one_iff_subsingleton.mp hu.le
    exact Q.normal_of_subsingleton
  obtain ⟨U, hU, hu⟩ := order520_has_normal_thirteen (FiniteGrp.of H) h
  let : U.Normal := hU
  let V : Sylow 13 H := Sylow.ofCard U (hu.trans (hQ.symm.trans Q.card_eq_multiplicity))
  let : V.toSubgroup.Normal := inferInstanceAs U.Normal
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq H V Q
  have he : Q = V := hg.symm.trans Sylow.smul_eq_of_normal
  exact he ▸ (inferInstance : V.toSubgroup.Normal)

private theorem sylow_thirteen_forty (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 9360) :
    Nat.card (Sylow 13 G) = 40 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let P : Sylow 13 G := default
  obtain ⟨_, _, hd, hcond⟩ := actual_incidence_conditions 3 (by decide : 2 < 9360) hG
    (by decide : 9360 = 13 * 720) (by decide)
    (nonsolvable_of_simple_composite_even G (hG ▸ (by decide)) (hG ▸ (by decide))) P
  exact (by decide +kernel : ∀ r ∈ (720 : ℕ).divisors, primeSylowIncidenceConditions 3 9360 13 r → r = 40) _ hd hcond

private theorem prime_mover (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 9360) (P : Sylow 13 G) :
    Nat.card P = 13 ∧ ∃ x : G, orderOf x = 2 ∧ P.toSubgroup ⊔ zpowers x = ⊤ := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP : Nat.card P = 13 := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 720) hG (by decide)).1
  let N := normalizer (P : Set G)
  have hi : N.index = 40 := P.card_eq_index_normalizer.symm.trans (sylow_thirteen_forty G hG)
  have hproper : N ≠ ⊤ := by intro he; rw [he, index_top] at hi; omega
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (hG ▸ (by decide))
  obtain ⟨x, hx, hxN⟩ := prime_order_outside Nat.prime_two a ha N hproper
  refine ⟨hP, x, hx, ?_⟩
  let H := P.toSubgroup ⊔ zpowers x
  change H = ⊤
  by_contra he
  have hPH : P.toSubgroup ≤ H := le_sup_left
  have hxH : x ∈ H := (show zpowers x ≤ H from le_sup_right) (mem_zpowers x)
  have hc := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    (fun h => he (top_le_iff.mp (h ▸ H.normalCore_le)))
  have hf := card_core_quotient_dvd_factorial H
  rw [← index_eq_card, hc, index_bot, hG, H.index_eq_card_div, hG] at hf
  have hlt := (card_lt_of_lt (lt_top_iff_ne_top.mpr he)).trans_eq (card_top.trans hG)
  let Q := P.subtype hPH
  have hQ : Nat.card Q = 13 := (Nat.card_congr (subgroupOfEquivOfLe hPH).toEquiv).trans hP
  have hh := proper_sylow_thirteen_normal H (hG ▸ H.card_subgroup_dvd_card) hlt (hP ▸ card_dvd_of_le hPH)
    (hx ▸ H.orderOf_dvd_natCard hxH) hf Q hQ
  exact hxN ((normal_subgroupOf_iff_le_normalizer hPH).mp hh hxH)

theorem gWith_order9360_simple_le :
    gWith (fun G => IsSimpleGroup G) 9360 ≤ 159683015719016770736580078592 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hS (S : Sylow 13 (Perm (Fin 40))) : Nat.card S = 2197 := by
    have hh : Nat.card (Perm (Fin 40)) = 13 ^ 3 * 371377006485160552728999212378750976000000000 := by
      rw [Nat.card_perm, Nat.card_fin]
      decide +kernel
    exact (sylow_card_index_of_card_eq_prime_pow_mul S hh (by decide +kernel)).1
  have hm (S : Sylow 13 (Perm (Fin 40))) : Nat.card {T : Subgroup S // Nat.card T = 13} ≤ 2197 := by
    apply (card_subgroups_of_order_le_sylow_product_shortened S 13).trans
    rw [hS]
    decide +kernel
  have hq : Nat.card {x : Perm (Fin 40) // orderOf x = 2} ≤ 72682301192087742711233536 := by
    have h := card_prime_order_permutations_le_type_sum (d := 40) Nat.prime_two
    simp_rw [Perm.card_of_cycleType, Fintype.card_fin] at h
    exact h.trans (by decide +kernel)
  apply (gWith_le_prime_power_marks_one_generator_of_exists (A := Perm (Fin 40)) (p := 13) (q := 2)
    (u := 13) (fun G => IsSimpleGroup G) (by decide) hm ?_ ?_).trans
  · exact (Nat.mul_le_mul_left _ hq).trans_eq (by decide +kernel)
  · intro G hG hi P
    exact @prime_mover G hi hG P
  · intro G hG hi
    let : IsSimpleGroup G := hi
    exact faithful_at_sylow_count (default : Sylow 13 G) (by decide : 1 < 40) (sylow_thirteen_forty G hG)

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.gWith_order9360_simple_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.gWith_order9360_simple_le
