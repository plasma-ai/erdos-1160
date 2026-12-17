module

public import Erdos1160.FiniteFieldProjectiveCoverage
public import Erdos1160.FiniteFieldProjectiveRemainder
public import Erdos1160.StrictFiniteFieldProjectiveRemainder
import all Erdos1160.ProjectiveQuotientSeparation
import all Erdos1160.StrictLargeOddPartAfterSmallPermutation
import all Erdos1160.StrictLargeOddPartAfterSmallPermutationAndTwentyOneAndBinaryHeavy
import all Erdos1160.StrictFiniteFieldProjectiveRemainder
import Erdos1160.ProjectiveTorusBinaryArithmetic

/-!
# Proper extension fields in the strict and eventual odd-part complements
-/

public section

open Finset
open scoped MatrixGroups

namespace Erdos1160

/-- At a logarithmic dyadic exponent, the square-field projective group fails
both the normalizer-profile budget and the small permutation criterion. -/
theorem square_field_psl_two_profile {p : ℕ} [hp : Fact p.Prime] (hpbig : 2^80 ≤ p) :
    let S := FiniteGrp.of PSL(2, GaloisField p 2)
    let d := Nat.card S
    let m := 8*(p.log2+1)
    256 ≤ m ∧ d < 2^m ∧ 7*d.factorization 2 ≤ 5*m ∧ p ∣ oddPart d ∧ 3 ∣ oddPart d ∧ 2 ∣ d ∧
      IsSimpleGroup S ∧ ¬ IsMulCommutative S ∧ HasSmallFieldProjectiveRepresentation S ∧
      ¬ HasSmallFaithfulPermutationAction S ∧
      ¬ HasLowCostSocleProfileWith sylowNormalizerSimpleCensus (binaryLightSocleBits m) S := by
  let F := GaloisField p 2
  let q := p^2
  let S := FiniteGrp.of PSL(2, F)
  let d := Nat.card S
  let m := 8*(p.log2+1)
  have hp5 : 5 ≤ p := by omega
  have hk := (Nat.le_log2 hp.out.ne_zero).mpr hpbig
  have hm : 256 ≤ m := by dsimp [m]; omega
  have hd0 : 0 < d := Nat.card_pos
  have hF : Nat.card F = q := GaloisField.card p 2 (by decide)
  have hqp : p ≤ q := Nat.le_self_pow (by decide) _
  have hq5 : 5 ≤ q := by omega
  have hqodd : Odd q := (hp.out.odd_of_ne_two (by omega)).pow
  have hcard := card_projective_linear_two_mul_denominator F
  rw [hF, Nat.odd_iff.mp hqodd] at hcard
  change d*2 = q*(q^2-1) at hcard
  have hsquare : 25 ≤ q^2 := Nat.pow_le_pow_left hq5 2
  have hqd : q < d := by
    have hh := Nat.mul_le_mul_left q (show 3 ≤ q^2-1 by omega)
    omega
  have hpdiv : p ∣ d := by
    have hh : p ∣ d*2 := hcard.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by decide : 2 ≠ 0)) _
    exact (hp.out.dvd_mul.mp hh).resolve_right (fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)
  have h3p : ¬ 3 ∣ p := fun h => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.out).mp h; omega
  have hqmod : q%3 = 1 := by
    change p^2%3 = 1
    rw [Nat.pow_mod]
    rcases (show p%3 = 1 ∨ p%3 = 2 by omega) with h | h <;> rw [h]
  have hqm : q^2%3 = 1 := by rw [Nat.pow_mod, hqmod]
  have h3d : 3 ∣ d := by
    have hh : 3 ∣ d*2 := hcard.symm ▸ dvd_mul_of_dvd_right (show 3 ∣ q^2-1 by omega) q
    exact (Nat.prime_three.dvd_mul.mp hh).resolve_right (by decide)
  have hdivodd {l : ℕ} (hl : l.Prime) (hne : l ≠ 2) (h : l ∣ d) : l ∣ oddPart d := by
    rw [← two_pow_mul_oddPart d] at h
    exact (hl.dvd_mul.mp h).resolve_left (fun hh =>
      hne ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp (hl.dvd_of_dvd_pow hh)))
  have heven : 2 ∣ d := by
    obtain ⟨z, hz⟩ := hqodd
    have hsq : q^2 = 4*(z*(z+1))+1 := by rw [hz]; ring
    rw [hsq, Nat.add_sub_cancel] at hcard
    exact ⟨q*(z*(z+1)), by nlinarith only [hcard]⟩
  have hql : q < 2^(2*(p.log2+1)) :=
    (Nat.pow_lt_pow_left Nat.lt_log2_self (by decide : 2 ≠ 0)).trans_eq (by rw [← pow_mul, Nat.mul_comm 2])
  have hdm : d < 2^m := by
    have hdq : d < q^3 := by
      have h1 := Nat.le_mul_of_pos_right d (by decide : 0 < 2)
      have h2 : q*(q^2-1) < q*q^2 := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      exact (h1.trans_eq hcard).trans_lt (h2.trans_eq (by ring))
    apply (hdq.trans (Nat.pow_lt_pow_left hql (by decide : 3 ≠ 0))).trans_le
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    dsimp [m]
    omega
  have hbin := (projective_linear_two_odd_order_parts_strengthened hq5 hqodd hcard).1
  have hv := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    (show 2^d.factorization 2 ≤ 2^(2*(p.log2+1)) from hbin.trans (by omega))
  let : IsSimpleGroup S := Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (by omega)
  have hnc : ¬ IsMulCommutative S := by
    intro hc
    have hprime := Group.is_simple_iff_prime_card.mp (inferInstance : IsSimpleGroup S)
    have heq := (Nat.prime_dvd_prime_iff_eq hp.out hprime).mp hpdiv
    change p = d at heq
    omega
  have hpoly : 2*m^4+4 ≤ p := (polynomial_le_two_pow hk).trans ((Nat.le_log2 hp.out.ne_zero).mp le_rfl)
  have hfac : 2^(p-1) ≤ p.factorial := by
    have h := @Nat.factorial_mul_pow_le_factorial 1 (p-1)
    simpa [show 1+(p-1)=p by omega] using h
  refine ⟨hm, hdm, by change 7*d.factorization 2 ≤ 5*(8*(p.log2+1)); omega, hdivodd hp.out (by omega) hpdiv,
    hdivodd Nat.prime_three (by decide) h3d, heven, inferInstance, hnc,
    hasSmallFieldProjectiveRepresentation_psl_two F (by omega), ?_, ?_⟩
  · rintro ⟨k, hks, f, hf⟩
    have hdiv := Subgroup.card_dvd_of_injective f hf
    rw [Nat.card_perm, Nat.card_fin] at hdiv
    have hpk := hp.out.dvd_factorial.mp (hpdiv.trans hdiv)
    have hl := hfac.trans ((Nat.factorial_le hpk).trans hks)
    change 2^(p-1) ≤ d^2 at hl
    have hlim := hl.trans_lt (Nat.pow_lt_pow_left hdm (by decide : 2 ≠ 0))
    rw [← pow_mul] at hlim
    have hsmall := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hlim
    have hmp := Nat.le_self_pow (by decide : 4 ≠ 0) m
    omega
  · intro hold
    have hcost := (prime_factorial_le_sylowNormalizerSimpleCensus hnc hp.out hpdiv).trans
      (census_le_budget_of_simple_low_cost_profile _ _ hold)
    have hb : binaryLightSocleBits m ≤ m^4 := by
      have h := Nat.pow_le_pow_right (show 0 < m by omega) (by decide : 3 ≤ 4)
      unfold binaryLightSocleBits
      omega
    have hceil : 2^binaryLightSocleBits m * chiefFactorWeight d ≤ 2^(2*m^4) :=
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hb) (chiefFactorWeight_le_of_lt_two_pow hd0 hdm)).trans_eq
        (by rw [← pow_add]; congr 1; omega)
    have hh := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (hfac.trans (hcost.trans hceil))
    omega


/-- Proper square-field groups occur in the old strict filter at unbounded exponents
and odd parts. For the old eventual filter, only their residue-ring representation
question remains. The enlarged catalogue removes them from both new filters. -/
theorem exists_square_field_class_removed_from_strict (Q B : ℕ) :
    ∃ p : ℕ, ∃ _hp : Fact p.Prime,
      let S := FiniteGrp.of PSL(2, GaloisField p 2)
      let d := Nat.card S
      let m := 8*(p.log2+1)
      B < m ∧ max B 33 < oddPart d ∧ d ∈ strictFieldProjectiveOrders m ∧
        strictBeforeFieldProjectiveClass m d S ∧ ¬strictFieldProjectiveRemainderClass m d S ∧
        (remainingAfterBoundedAndLight (HasNormalizerProfileOrSmallProjectiveQuotient m) Q m d S ↔
          ¬HasSmallProjectiveRepresentation S) ∧
        ¬remainingAfterBoundedAndLight (HasNormalizerProfileOrResidueOrFieldProjectiveQuotient m) Q m d S := by
  obtain ⟨p, hb, hp⟩ := Nat.exists_infinite_primes (max (max (max (Q+1) (B+1)) (2^B)) (2^80))
  let : Fact p.Prime := ⟨hp⟩
  let S := FiniteGrp.of PSL(2, GaloisField p 2)
  let d := Nat.card S
  let m := 8*(p.log2+1)
  have hk := (Nat.le_log2 hp.ne_zero).mpr (show 2^B ≤ p by omega)
  obtain ⟨_, hd, hl, hpo, h3o, heven, hs, hn, hfield, hperm, hprofile⟩ :=
    square_field_psl_two_profile (p := p) (by omega)
  let : IsSimpleGroup S := hs
  have hd0 : 0 < d := Nat.card_pos
  change p ∣ oddPart d at hpo
  change 3 ∣ oddPart d at h3o
  have hop := Nat.le_of_dvd (odd_oddPart hd0.ne').pos hpo
  have ho : max (max Q B) 33 < oddPart d := by omega
  have hnotpow (r e : ℕ) (hr : r.Prime) (hh : oddPart d = r^e) : False := by
    rw [hh] at hpo h3o
    have h₁ := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hpo)
    have h₂ := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp (Nat.prime_three.dvd_of_dvd_pow h3o)
    omega
  have hchain : ¬∃ a, PrimeCofactorChain a d := fun ⟨_, hc⟩ =>
    simple_not_prime_cofactor_chain hn (by change 1 < oddPart d; omega) hc rfl
  have horder : d ∈ strictFieldProjectiveOrders m := by
    simp only [strictFieldProjectiveOrders, strictSmallPermutationOrders, mem_filter]
    refine ⟨⟨⟨mem_Ico.mpr ⟨hd0, hd⟩, by omega, hchain, ?_, ?_, ?_, ?_⟩, ?_⟩, by omega⟩
    · intro h
      exact hnotpow _ 1 h.1 (pow_one _).symm
    · exact fun ⟨r, hr, he⟩ => hnotpow _ 2 hr he
    · exact fun ⟨r, hr, _, he⟩ => hnotpow _ 3 hr he
    · rintro (h | h | ⟨r, hr, _, he⟩)
      · omega
      · omega
      · exact hnotpow _ 4 hr he
    · exact fun h => (not_lt_of_ge hl) h.2
  obtain ⟨_, _, hr, _⟩ := hasProductSocleProfile_singleton_of_simple S hn
  have hbot := hr (solvableRadical S) inferInstance inferInstance
  let V := FiniteGrp.of (S ⧸ solvableRadical S)
  let u : V ≃* S := (QuotientGroup.quotientMulEquivOfEq hbot).trans QuotientGroup.quotientBot
  have hnotN : ¬ HasNormalSolvable (oddPart d) S := by
    rintro ⟨N, hN, hx, hcard⟩
    rw [hr N hN hx, Subgroup.card_bot] at hcard
    omega
  have hnotSyl : ¬ HasNormalSylowTwo S := by
    rintro ⟨P, hP⟩
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have htop := (IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup).resolve_left (P.ne_bot_of_dvd_card heven)
    have hpg : IsPGroup 2 (⊤ : Subgroup S) := htop ▸ P.isPGroup'
    exact hn (Subgroup.center_eq_top_iff.mp
      ((IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S)).resolve_left
        (hpg.of_equiv Subgroup.topEquiv).bot_lt_center.ne'))
  have hsol : ¬Group.IsSolvable S := fun h => hn ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr h⟩⟩
  have horig : largeOddPartOriginalRemainderClass d S := ⟨hnotN, fun h => hnotSyl h.1⟩
  have hbefore : strictBeforeFieldProjectiveClass m d S := by
    refine ⟨⟨hnotN, ?_, ?_⟩, fun h => hperm ((hasSmallFaithfulPermutationAction_mulEquiv_iff V S u).mp h.2)⟩
    · rintro ((h | ⟨_, h⟩) | ⟨_, h⟩)
      · exact hnotSyl h.1
      · exact hsol (isSolvable_of_normal_solvable_hall_in_binary_core h)
      · exact hsol h
    · rintro ⟨hprime, _, he, _⟩
      exact hnotpow _ _ hprime he
  have hpq : HasSolvableRadicalQuotientIn HasSmallFieldProjectiveRepresentation S :=
    (hasSmallFieldProjectiveRepresentation_mulEquiv_iff V S u).mpr hfield
  have hprev : HasSolvableRadicalQuotientIn HasSmallProjectiveRepresentation S ↔ HasSmallProjectiveRepresentation S :=
    hasSmallProjectiveRepresentation_mulEquiv_iff V S u
  have holdprof : ¬ HasSolvableRadicalQuotientIn
      (HasLowCostSocleProfileWith sylowNormalizerSimpleCensus (binaryLightSocleBits m)) S :=
    fun h => hprofile ((hasLowCostSocleProfileWith_mulEquiv_iff _ _ V S u).mp h)
  refine ⟨p, inferInstance, by omega, by change max B 33 < oddPart d; omega, horder, hbefore,
    fun h => h.2 ⟨hl, Or.inr hpq⟩, ⟨fun h hR => h.2.2.2 ⟨hl, Or.inr (hprev.mpr hR)⟩, ?_⟩,
    fun h => h.2.2.2 ⟨hl, Or.inr (Or.inr hpq)⟩⟩
  intro hR
  exact ⟨horig, fun h => (not_le_of_gt (show Q < oddPart d by omega)) h.1,
    fun h => (not_le_of_gt (show max Q 33 < oddPart d by omega)) h.1,
    fun h => h.2.elim holdprof (fun hh => hR (hprev.mp hh))⟩

/-- At arbitrarily large exponents the projective classes from the strict remainder
give a strict decrease in the sum over the actual filtered isomorphism classes. -/
theorem exists_lt_sum_strict_field_projective_remainder (B : ℕ) :
    ∃ m > B, (∑ n ∈ strictFieldProjectiveOrders m, gWith (strictFieldProjectiveRemainderClass m n) n) <
      ∑ n ∈ strictFieldProjectiveOrders m, gWith (strictBeforeFieldProjectiveClass m n) n := by
  classical
  obtain ⟨p, hp, hm, _, hmem, hold, hnew, _, _⟩ := exists_square_field_class_removed_from_strict 0 B
  let : Fact p.Prime := hp
  let S := FiniteGrp.of PSL(2, GaloisField p 2)
  let d := Nat.card S
  let m := 8*(p.log2+1)
  let P := strictFieldProjectiveRemainderClass m
  let O := strictBeforeFieldProjectiveClass m
  have hsub (n : ℕ) : classesWith (P n) n ⊆ classesWith (O n) n :=
    Set.image_mono fun _ ⟨hcard, h₁, _⟩ => ⟨hcard, h₁⟩
  have hl : 7*d.factorization 2 ≤ 5*m ∧
      HasSolvableRadicalQuotientIn HasSmallResidueOrFieldProjectiveRepresentation S := by
    by_contra h
    exact hnew ⟨hold, h⟩
  have hmissing : cls S ∉ classesWith (P d) d := by
    rintro ⟨G, ⟨_, hG⟩, he⟩
    obtain ⟨e⟩ := (cls_eq_iff G S).mp he
    obtain ⟨f⟩ := radicalQuotientEquiv e
    exact hG.2 ⟨hl.1, (hasSmallResidueOrFieldProjectiveRepresentation_mulEquiv_iff _ _ f).mpr hl.2⟩
  have hrow : gWith (P d) d < gWith (O d) d := by
    apply Set.ncard_lt_ncard _ (classesWith_finite _ _)
    exact ⟨hsub _, fun h => hmissing (h ⟨S, ⟨rfl, hold⟩, rfl⟩)⟩
  refine ⟨m, hm, sum_lt_sum (fun n _ => Set.ncard_le_ncard (hsub n) (classesWith_finite _ _)) ?_⟩
  exact ⟨d, hmem, hrow⟩

end Erdos1160
