module

public import Erdos1160.BinaryChiefFactorImage
public import Erdos1160.SolvableChiefCostCertificate
import all Erdos1160.CumulativeElevenSolvableChiefFactorCounts

public section

open Finset
open Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

/-- A binary chief factor with two-group automorphism image has dimension one. -/
@[expose] def binaryChiefExcluded (d q : ℕ) : Prop :=
  let r := padicValNat 2 d
  d.minFac = 2 ∧ 2 ≤ r ∧ Nat.gcd q (∏ i : Fin r, (2 ^ r - 2 ^ i.val)) ∣ 2 ^ padicValNat 2 q

instance (d q : ℕ) : Decidable (binaryChiefExcluded d q) := by
  unfold binaryChiefExcluded
  infer_instance

private noncomputable def chiefCost (d q : ℕ) : ℕ := if binaryChiefExcluded d q then 0 else
  refinedChiefActionCount d q * d ^ (q.factorization d.minFac + 1).choose 2

private theorem chiefCost_bound :
    ElementaryChiefFactorQuotientBounds (fun G => Group.IsSolvable G) chiefCost := by
  intro p r q hp hr Q hQ hsolv
  by_cases he : binaryChiefExcluded (p ^ r) q
  · rw [chiefCost, ite_eq_left he]
    refine (Higman.gWith_le_of_order_cover (Q := fun _ => False) ?_).trans (by simp [gWith])
    rintro E _ ⟨S, hS⟩
    obtain ⟨hp2, hdim, hg⟩ := he
    have htwo : p = 2 := (hp.out.pow_minFac hr.ne').symm.trans hp2
    subst p
    have hval : padicValNat 2 (2 ^ r) = r := by
      rw [← Nat.factorization_def _ Nat.prime_two, Nat.factorization_pow_self Nat.prime_two]
    rw [hval] at hdim hg
    exact not_irreducible_binary_of_gcd_dvd_two_pow hdim S.quotientAction (hQ ▸ hg) hS
  · rw [chiefCost, ite_eq_right he]
    exact refinedChiefFactorQuotientBounds _ _ _ hr Q hQ hsolv

@[expose] def SolvableChiefEdges (n : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | (d, c) :: es => (binaryChiefExcluded d (n / d) ∨
      gWith (fun G => Group.IsSolvable G) (n / d) ≤ c) ∧ SolvableChiefEdges n es

private theorem chiefEdge_bound {n d : ℕ} (es : List (ℕ × ℕ))
    (hc : SolvableChiefEdges n es) (hd : d ∈ chiefEdgeDivisors es) :
    binaryChiefExcluded d (n / d) ∨ gWith (fun G => Group.IsSolvable G) (n / d) ≤ chiefEdgeCap es d := by
  induction es with
  | nil => simp [chiefEdgeDivisors] at hd
  | cons e es ih =>
    obtain ⟨a, c⟩ := e
    have hm : d = a ∨ d ∈ chiefEdgeDivisors es := by simpa [chiefEdgeDivisors] using hd
    by_cases ha : d = a
    · subst d
      simpa [chiefEdgeCap] using hc.1
    · simpa [chiefEdgeCap, List.lookup_cons, beq_eq_false_iff_ne.mpr ha] using
        ih hc.2 (hm.resolve_left ha)

/-- A closed chief-factor row can use any established bound for each solvable
quotient. Excluded binary dimensions have zero cost. -/
theorem solvable_le_of_chief_edges {n z : ℕ} (es : List (ℕ × ℕ)) (hn : 1 < n)
    (hd : chiefDivisorSet n = chiefEdgeDivisors es) (hc : SolvableChiefEdges n es)
    (hz : (∑ d ∈ chiefEdgeDivisors es, chiefEdgeCap es d * chiefWeight n d) ≤ z) :
    gWith (fun G => Group.IsSolvable G) n ≤ z := by
  have h := gWith_solvable_le_sum_chief_factors_of_fixed_bounds chiefCost chiefCost_bound n hn
  have hD : n.divisors.filter IsPrimePow = chiefEdgeDivisors es := (solvableChiefDivisors_eq n).symm.trans hd
  rw [hD] at h
  refine h.trans ((sum_le_sum fun d hmem => ?_).trans hz)
  obtain ⟨_, hprime⟩ := mem_filter.mp (hD ▸ hmem : d ∈ n.divisors.filter IsPrimePow)
  by_cases he : binaryChiefExcluded d (n / d)
  · simp [chiefCost, he]
  · have hquot := (chiefEdge_bound es hc hmem).resolve_left he
    simpa only [chiefCost, ite_eq_right he, chiefWeight, refinedChiefActionCount,
      Nat.factorization_def (n / d) (Nat.minFac_prime hprime.one_lt.ne')] using
      Nat.mul_le_mul_right (chiefWeight n d) hquot

end Erdos1160.SeedFourteen
