module

public import Erdos1160.Order2520SimpleResidual
import all Erdos1160.Order2520RadicalQuotients
import all Erdos1160.OddExtensionFibers
import Erdos1160.NormalPrime
import all Erdos1160.SolvableRadicalChiefFactorFiniteCount
import all Erdos1160.Order1680NonsolvableCount
import Erdos1160.OrderOneHundredSixtyEight
import Erdos1160.OrderThreeHundredSixtySharp
import Erdos1160.OrderFiveHundredFourNormalizerCosetBound
import Erdos1160.CoprimeSylowAutomorphismProduct
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.Order1344Sylow
import Mathlib.Data.Fin.VecNotation

/-!
# The order-2520 count outside the remaining simple case
-/

@[expose] public section

namespace Erdos1160

private def order2520Split (k p : ℕ) [NeZero p] (G : FiniteGrp.{0}) : Prop :=
  ∃ N : FiniteGrp.{0}, Nat.card N = k ∧ HasSplitPresentation N (FiniteGrp.of (CyclicPrime p)) G

private theorem order2520_split_of_normal (G : FiniteGrp.{0}) (T : Subgroup G) [T.Normal]
    {k p : ℕ} [Fact p.Prime] (hc : k.Coprime p) (hk : Nat.card T = k) (hp : T.index = p) :
    order2520Split k p G := by
  obtain ⟨Q, hQ, φ, ⟨e⟩⟩ := exists_split_of_normal_coprime T (by rw [hk, hp]; exact hc)
  let N := FiniteGrp.of T
  let F := FiniteGrp.of (CyclicPrime p)
  have hF : Nat.card F = p := by change Nat.card (CyclicPrime p) = p; simp [CyclicPrime]
  let f : Q ≃* F := mulEquivOfPrimeCardEq (hQ.trans hp) hF
  exact ⟨N, hk, _, ⟨e.trans (SemidirectProduct.congr' (MulEquiv.refl N) f)⟩⟩

private theorem order2520_split_le (k p B : ℕ) [Fact p.Prime] (hp : ¬ p ∣ k) (hB : 0 < B)
    (hlin : (∏ q ∈ k.primeFactors, sylowLinearBound p q (k.factorization q)) ≤ B) :
    gWith (order2520Split k p) 2520 ≤ g k * B := by
  let Q := FiniteGrp.of (CyclicPrime p)
  apply gWith_split_le_of_fixed_complement_bound Q k 2520 B
  intro N hN
  let S : Sylow p (MulAut N) := default
  have hQ : Nat.card Q = p ^ 1 := by change Nat.card (CyclicPrime p) = p ^ 1; simp [CyclicPrime]
  have hcap := card_sylow_mulAut_le_prod_linear_of_not_dvd_card (hN.symm ▸ hp) S
  rw [hN] at hcap
  simpa only [pow_one] using gWith_split_le_of_sylow_aut N Q 2520 B 1 (IsPGroup.of_card hQ)
    (rank_le_of_card_prime_pow Q Fact.out hQ) S (hcap.trans hlin) hB

private def order2520Family : Fin 8 → FiniteGrp.{0} → Prop :=
  ![HasSolvableRadicalQuotientOrder 60, HasSolvableRadicalQuotientOrder 120,
    HasSolvableRadicalQuotientOrder 168, HasSolvableRadicalQuotientOrder 360,
    HasSolvableRadicalQuotientOrder 504, order2520Split 360 7, order2520Split 504 5,
    fun G => IsSimpleGroup G]

private theorem order2520_cover (G : FiniteGrp.{0}) (hG : Nat.card G = 2520)
    (hNS : ¬ Group.IsSolvable G) : ∃ i, order2520Family i G := by
  let R := solvableRadical G
  by_cases hb : R = ⊥
  · by_cases hs : IsSimpleGroup G
    · exact ⟨7, hs⟩
    obtain ⟨T, hT, h | h⟩ := order2520_radical_free_normal_hall G hG hb hs
    · let : T.Normal := hT
      let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
      exact ⟨5, order2520_split_of_normal G T (by decide : Nat.Coprime 360 7) h.1 h.2⟩
    · let : T.Normal := hT
      let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
      exact ⟨6, order2520_split_of_normal G T (by decide : Nat.Coprime 504 5) h.1 h.2⟩
  let Q := FiniteGrp.of (G ⧸ R)
  have hpos : 1 < Nat.card Q := by
    by_contra! h
    let : Subsingleton (G ⧸ R) := Finite.card_le_one_iff_subsingleton.mp h
    exact hNS (Group.isSolvable_of_subgroup_quotient R)
  have hlt : Nat.card Q < 2520 := by
    change Nat.card (G ⧸ R) < 2520
    rw [← hG, R.card_eq_card_quotient_mul_card_subgroup]
    exact (lt_mul_iff_one_lt_right Nat.card_pos).mpr (R.one_lt_card_iff_ne_bot.mpr hb)
  have h := order2520_proper_radical_free Q (hG ▸ R.card_quotient_dvd_card) hlt hpos
    (quotient_solvableRadical_no_solvable_normal_subgroup G _
      (solvableRadical_normal (G ⧸ R)) (solvableRadical_isSolvable (G ⧸ R)))
  simp only [order2520ProperTerminals, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩
  · exact ⟨3, h⟩
  · exact ⟨4, h⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem order2520_lifts :
    refinedRadicalChiefLiftMultiplier 60 6 2520 = 161280 ∧
    refinedRadicalChiefLiftMultiplier 120 5 2520 = 11520 ∧
    refinedRadicalChiefLiftMultiplier 168 4 2520 = 16128 ∧
    refinedRadicalChiefLiftMultiplier 360 3 2520 = 360 ∧
    refinedRadicalChiefLiftMultiplier 504 3 2520 = 504 := by decide +kernel

/-- All nonsolvable classes apart from the simple groups without an index-seven subgroup
contribute at most 568,727,599 classes. -/
theorem gWith_order2520_nonsolvable_le_simple_residual :
    gWith (fun G => ¬ Group.IsSolvable G) 2520 ≤
      568727599 + gWith Order2520SimpleWithoutIndexSeven 2520 := by
  have h := gWith_le_sum_of_cover (fun G => ¬ Group.IsSolvable G) order2520Family 2520 order2520_cover
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  change gWith _ 2520 ≤ gWith (HasSolvableRadicalQuotientOrder 60) 2520 +
    (gWith (HasSolvableRadicalQuotientOrder 120) 2520 +
    (gWith (HasSolvableRadicalQuotientOrder 168) 2520 +
    (gWith (HasSolvableRadicalQuotientOrder 360) 2520 +
    (gWith (HasSolvableRadicalQuotientOrder 504) 2520 +
    (gWith (order2520Split 360 7) 2520 +
    (gWith (order2520Split 504 5) 2520 + gWith (fun G => IsSimpleGroup G) 2520)))))) at h
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := order2520_lifts
  have aux {d f M : ℕ} (hB : gWith (fun G => solvableRadical G = ⊥) d ≤ 1)
      (hdf : 2520 ≤ 2 ^ f * d) (hM : refinedRadicalChiefLiftMultiplier d f 2520 = M) :
      gWith (HasSolvableRadicalQuotientOrder d) 2520 ≤ M := by
    have h := gWith_radical_quotient_le_chief_lift_multiplier refinedRadicalChiefActionCount
      d f 2520 (refined_radical_chief_factor_bounds _) (by decide) hdf
    rw [show radicalChiefLiftMultiplier refinedRadicalChiefActionCount d f 2520 = M from hM,
      gWith_radical_quotient_order_self] at h
    exact h.trans ((Nat.mul_le_mul_right _ hB).trans_eq (one_mul M))
  have ha := aux gWith_order_sixty_radical_free_le_one (by decide) h₁
  have hb := aux gWith_order_one_hundred_twenty_radical_free_le_one (by decide) h₂
  have hc := gWith_radical_quotient_le_of_refined_terminal_cap 168 4 2520 1400 16128
    (by decide) g_one_hundred_sixty_eight_le_1400 (by decide) h₃
  have hd := gWith_radical_quotient_le_of_refined_terminal_cap 360 3 2520 285194 360
    (by decide) g_three_hundred_sixty_le_285194 (by decide) h₄
  have he := gWith_radical_quotient_le_of_refined_terminal_cap 504 3 2520 873880 504
    (by decide) g_five_hundred_four_le_873880 (by decide) h₅
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hf := (order2520_split_le 360 7 7 (by decide) (by decide) (by decide +kernel)).trans
    (Nat.mul_le_mul_right 7 g_three_hundred_sixty_le_285194)
  have hg := (order2520_split_le 504 5 1 (by decide) (by decide) (by decide +kernel)).trans
    (Nat.mul_le_mul_right 1 g_five_hundred_four_le_873880)
  have hh := gWith_order2520_simple_le_residual
  omega

end Erdos1160

/-- info: 'Erdos1160.gWith_order2520_nonsolvable_le_simple_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order2520_nonsolvable_le_simple_residual
