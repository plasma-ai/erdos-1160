module

public import Erdos1160.SylowPermutationExtensionCount
public import Erdos1160.SeedFourteenSolvableChiefRecurrence
import all Erdos1160.SeedFourteenSolvableChiefRecurrence
import all Erdos1160.CumulativeElevenSolvableChiefFactorCounts

public section
open Finset
open Erdos1160.SeedThirteen Erdos1160.SeedFourteen

namespace Erdos1160.SeedFifteen

/-- The action on an irreducible elementary kernel is determined up to the Sylow index. -/
@[expose] def sylowChiefActionCount (d q : ℕ) : ℕ :=
  let p := d.minFac
  let i := q / p ^ padicValNat p q
  if d = 2 then 1 else if d = 3 then min (2 ^ padicValNat 2 q) i else i

@[expose] def sylowChiefWeight (n d : ℕ) : ℕ :=
  sylowChiefActionCount d (n/d) * d ^ (padicValNat d.minFac (n/d) + 1).choose 2

private noncomputable def sylowChiefCost (d q : ℕ) : ℕ :=
  if binaryChiefExcluded d q then 0 else sylowChiefActionCount d q * d ^ (q.factorization d.minFac + 1).choose 2

private theorem sylowChiefCost_bound :
    ElementaryChiefFactorQuotientBounds (fun G => Group.IsSolvable G) sylowChiefCost := by
  intro p r q hp hr Q hQ hsolv
  have hold := SeedFourteen.chiefCost_bound p r q hr Q hQ hsolv
  by_cases he : binaryChiefExcluded (p^r) q
  · simpa only [sylowChiefCost, SeedFourteen.chiefCost, he, ite_true] using hold
  rw [SeedFourteen.chiefCost, ite_eq_right he] at hold
  rw [sylowChiefCost, ite_eq_right he]
  let P : Sylow p Q := default
  have hindex : P.index = q / p ^ padicValNat p q := by
    rw [Subgroup.index_eq_card_div, P.card_eq_multiplicity, hQ, Nat.factorization_def q hp.out]
  have h := gWith_elementary_extension_le_sylow_index p r hr Q P
  rw [hQ,hindex] at h
  rw [sylowChiefActionCount, hp.out.pow_minFac hr.ne']
  rw [hp.out.pow_minFac hr.ne', ← pow_mul] at hold
  rw [← pow_mul]
  by_cases h2 : p^r = 2
  · simpa only [h2, ite_true, refinedChiefActionCount] using hold
  by_cases h3 : p^r = 3
  · simp only [ite_eq_right h2, ite_eq_left h3]
    rcases le_total (2^padicValNat 2 q) (q/p^padicValNat p q) with hle | hle
    · simpa only [min_eq_left hle, refinedChiefActionCount, ite_eq_right h2, ite_eq_left h3] using hold
    · simpa only [min_eq_right hle] using h
  · simpa only [ite_eq_right h2, ite_eq_right h3] using h

/-- An ordinary closed chief-factor table with a Sylow-index bound for each irreducible action. -/
theorem solvable_le_of_sylow_chief_edges {n z : ℕ} (es : List (ℕ × ℕ)) (hn : 1 < n)
    (hd : chiefDivisorSet n = chiefEdgeDivisors es) (hc : SolvableChiefEdges n es)
    (hz : (∑ d ∈ chiefEdgeDivisors es, chiefEdgeCap es d * sylowChiefWeight n d) ≤ z) :
    gWith (fun G => Group.IsSolvable G) n ≤ z := by
  have h := gWith_solvable_le_sum_chief_factors_of_fixed_bounds sylowChiefCost sylowChiefCost_bound n hn
  have hD : n.divisors.filter IsPrimePow = chiefEdgeDivisors es := (solvableChiefDivisors_eq n).symm.trans hd
  rw [hD] at h
  refine h.trans ((sum_le_sum fun d hmem => ?_).trans hz)
  obtain ⟨_, hprime⟩ := mem_filter.mp (hD ▸ hmem : d ∈ n.divisors.filter IsPrimePow)
  by_cases he : binaryChiefExcluded d (n / d)
  · simp [sylowChiefCost, he]
  · have hquot := (SeedFourteen.chiefEdge_bound es hc hmem).resolve_left he
    simpa only [sylowChiefCost, ite_eq_right he, sylowChiefWeight,
      Nat.factorization_def (n/d) (Nat.minFac_prime hprime.one_lt.ne')] using
      Nat.mul_le_mul_right (sylowChiefWeight n d) hquot

end Erdos1160.SeedFifteen
