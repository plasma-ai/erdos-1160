module

public import Erdos1160.Definitions
public import Erdos1160.Order2080EvenAction
import all Erdos1160.SolvablePrimeCoreSplit
import Erdos1160.Order1040Solvable
import Erdos1160.SimpleSylowDivisorSolvability
import Erdos1160.FiniteChiefQuotientBounds
import all Erdos1160.CumulativeElevenSolvableChiefFactorCounts

/-!
# Solvability and a class count at order 2080
-/

@[expose] public section

open MulAction Subgroup

namespace Erdos1160

private theorem order2080_not_simple {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 2080) : ¬ IsSimpleGroup G := by
  classical
  intro hs
  let : IsSimpleGroup G := hs
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 5 G := default
  let X := Sylow 5 G
  let C := centralizer (P : Set G)
  let N := normalizer (P : Set G)
  let f := P.toSubgroup.normalizerMonoidHom
  have hP (R : Sylow 5 G) : Nat.card R = 5 := by
    rw [R.card_eq_multiplicity, hG]; decide +kernel
  have hX : Nat.card X = 26 := order2080_card_sylow_five hG
  have hN : Nat.card N = 80 := by
    have hh := N.card_mul_index
    rw [← P.card_eq_index_normalizer, order2080_card_sylow_five hG, hG] at hh
    omega
  let : IsCyclic P := isCyclic_of_prime_card (hP P)
  have hA : Nat.card (MulAut P) = 4 := by rw [IsCyclic.card_mulAut, hP P]; decide
  have hR : Nat.card f.range ∣ 4 := hA ▸ f.range.card_subgroup_dvd_card
  have hker : Nat.card f.ker = Nat.card C := by
    change Nat.card P.toSubgroup.normalizerMonoidHom.ker = Nat.card C
    rw [Subgroup.normalizerMonoidHom_ker]
    exact Nat.card_congr (subgroupOfEquivOfLe (centralizer_le_normalizer (P : Set G))).toEquiv
  have hprod := Subgroup.card_ker_mul_card_range f
  change Nat.card f.ker * Nat.card f.range = Nat.card N at hprod
  rw [hker, hN] at hprod
  have h4 : 2 ^ 2 ∣ Nat.card C := by
    have hh : ∀ i ∈ (4 : ℕ).divisors, i = 1 ∨ i = 2 ∨ i = 4 := by decide +kernel
    rcases hh _ (Nat.mem_divisors.mpr ⟨hR, by decide⟩) with h | h | h <;> rw [h] at hprod <;> omega
  obtain ⟨S, hS⟩ := Sylow.exists_subgroup_card_pow_prime (G := C) 2 (n := 2) h4
  let K := S.map C.subtype
  have hK : Nat.card K = 4 := (card_map_of_injective C.subtype_injective).trans hS
  have hKC : K ≤ C := map_subtype_le _
  have hpK : IsPGroup 2 K := IsPGroup.of_card (n := 2) hK
  let F := fixedPoints K X
  have hPF : P ∈ F := mem_fixedPoints.mpr (fun k =>
    Sylow.smul_eq_iff_mem_normalizer.mpr (centralizer_le_normalizer _ (hKC k.property)))
  have hQ : ∃ Q ∈ F, Q ≠ P := by
    by_contra! hn
    have he : F = {P} := Set.eq_singleton_iff_unique_mem.mpr ⟨hPF, hn⟩
    have hm := hpK.card_modEq_card_fixedPoints X
    change Nat.card X ≡ Nat.card F [MOD 2] at hm
    have hc : Nat.card ({P} : Set X) = 1 := by
      apply Nat.card_eq_one_iff_exists.mpr
      exact ⟨⟨P, by simp⟩, fun Q => Subtype.ext (Set.mem_singleton_iff.mp Q.property)⟩
    rw [hX, he, hc] at hm
    exact (by decide : ¬ 26 ≡ 1 [MOD 2]) hm
  obtain ⟨Q, hQF, hQP⟩ := hQ
  have hKQ : K ≤ normalizer (Q : Set G) := fun x hx =>
    Sylow.smul_eq_iff_mem_normalizer.mp (mem_fixedPoints.mp hQF ⟨x, hx⟩)
  let a := Q.toSubgroup.normalizerMonoidHom.comp (Subgroup.inclusion hKQ)
  have hainj : Function.Injective a := by
    apply a.ker_eq_bot_iff.mp
    by_contra hnon
    have hd : Nat.card a.ker ∣ 4 := hK ▸ a.ker.card_subgroup_dvd_card
    have hne : Nat.card a.ker ≠ 1 := fun he => hnon ((eq_bot_iff_card _).mpr he)
    have hh : ∀ i ∈ (4 : ℕ).divisors, i ≠ 1 → 2 ∣ i := by decide +kernel
    obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card' (G := a.ker) 2
      (hh _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hne)
    let t : G := ((v : K) : G)
    have ht : orderOf t = 2 := (orderOf_coe (v : K)).trans ((orderOf_coe v).trans hv)
    have htQ : t ∈ centralizer (Q : Set G) := by
      have hk : Subgroup.inclusion hKQ (v : K) ∈ Q.toSubgroup.normalizerMonoidHom.ker := v.property
      rwa [Subgroup.normalizerMonoidHom_ker] at hk
    exact hQP (order2080_centralized_sylow_five_unique hG ht Q P htQ (hKC (v : K).property))
  let : IsCyclic (MulAut Q) := isCyclic_mulAut_of_prime_card (hP Q)
  let : IsCyclic K := isCyclic_of_injective a hainj
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := K)
  have ho : orderOf (u : G) = 4 := (orderOf_coe u).trans
    ((orderOf_eq_card_of_forall_mem_zpowers hu).trans hK)
  exact order2080_no_four_in_sylow_five_centralizer hG P ho (hKC u.property)

/-- Every group of order 2080 is solvable. -/
theorem order2080_isSolvable (G : FiniteGrp.{0}) (hG : Nat.card G = 2080) :
    Group.IsSolvable G := by
  refine isSolvable_of_simple_divisor_orders (n := 2080) ?_ G hG
  intro H hd hs
  have hcases : ∀ d ∈ (2080 : ℕ).divisors,
      d.primeFactors.card ≤ 2 ∨ d ∣ 1040 ∨ d = 2080 := by decide +kernel
  rcases hcases _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) with hsmall | h1040 | h2080
  · exact isSolvable_of_primeFactors_card_le_two H hsmall
  · by_cases h : Nat.card H = 1040
    · exact order1040_isSolvable h
    · exact isSolvable_of_card_proper_dvd_order1040 h1040
        (lt_of_le_of_ne (Nat.le_of_dvd (by decide) h1040) h)
  · exact (order2080_not_simple h2080 hs).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The chief-factor recurrence bounds the number of groups at order 2080. -/
theorem g_order2080_le : g 2080 ≤ 905674224786 :=
  (g_le_solvable_classes_of_cover order2080_isSolvable).trans
    ((gWith_solvable_le_chief_count_table refinedChiefActionCount
      gWith_solvable_le_sum_refined_chief_factors 12 2080 (by decide) (by decide)).trans_eq
        (by decide +kernel))

end Erdos1160

/-- info: 'Erdos1160.g_order2080_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order2080_le
