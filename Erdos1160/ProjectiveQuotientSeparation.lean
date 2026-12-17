module

public import Erdos1160.ProjectiveQuotientRemainder
public import Erdos1160.SylowNormalizerProfileExample

import all Erdos1160.FullIndexPrimeSylowCount
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Ring

/-!
# Unbounded separation of the projective and normalizer criteria
-/

@[expose] public section

open Finset
open scoped MatrixGroups

namespace Erdos1160

private theorem prime_le_normalizer_degree {S : FiniteGrp.{0}} [IsSimpleGroup S]
    (hnoncomm : ¬ IsMulCommutative S) {d p l : ℕ} (hS : Nat.card S = d)
    (hl : l.Prime) (hd : l ∣ d) (hp : p ∈ d.primeFactors) :
    l ≤ sylowNormalizerDegree (d / p ^ d.factorization p) p := by
  classical
  let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  let P : Sylow p S := default
  let H := Subgroup.normalizer (P : Set S)
  have hproper : H ≠ ⊤ := by
    intro htop
    let : P.toSubgroup.Normal := Subgroup.normalizer_eq_top_iff.mp htop
    have hne := P.ne_bot_of_dvd_card (hS ▸ (Nat.mem_primeFactors.mp hp).2.1)
    have hP := (IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup).resolve_left hne
    have hpg : IsPGroup p (⊤ : Subgroup S) := hP ▸ P.isPGroup'
    exact hnoncomm (Subgroup.center_eq_top_iff.mp
      ((IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S)).resolve_left
        (hpg.of_equiv Subgroup.topEquiv).bot_lt_center.ne'))
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    (fun h => hproper (top_le_iff.mp (h ▸ H.normalCore_le)))
  have hPidx : P.index = d / p ^ d.factorization p := by
    rw [P.toSubgroup.index_eq_card_div]
    rw [P.card_eq_multiplicity, hS]
  have hdegree : H.index ≤ sylowNormalizerDegree (d / p ^ d.factorization p) p := by
    rw [← hPidx, ← P.card_eq_index_normalizer]
    apply Finset.le_sup (f := id)
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨P.card_dvd_index, Subgroup.index_ne_zero_of_finite⟩,
      card_sylow_modEq_one p S⟩
  let f := MulAction.toPermHom S (S ⧸ H)
  have hf : Function.Injective f :=
    (MonoidHom.ker_eq_bot_iff f).mp (H.normalCore_eq_ker.symm.trans hcore)
  have hdiv := Subgroup.card_dvd_of_injective f hf
  rw [Nat.card_perm, ← H.index_eq_card, hS] at hdiv
  exact (hl.dvd_factorial.mp (hd.trans hdiv)).trans hdegree

/-- Every faithful Sylow normalizer action contains an element of each prime order
dividing the group order, so every factorial in the census is at least p!. -/
theorem prime_factorial_le_sylowNormalizerSimpleCensus {S : FiniteGrp.{0}} [IsSimpleGroup S]
    (hnoncomm : ¬ IsMulCommutative S) {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card S) :
    p.factorial ≤ sylowNormalizerSimpleCensus (Nat.card S) := by
  let d := Nat.card S
  have hd0 : 0 < d := Nat.card_pos
  have hlen : 0 < d.primeFactorsList.length := List.length_pos_iff.mpr
    ((Nat.primeFactorsList_ne_nil d).mpr (Finite.one_lt_card (α := S)))
  have hfac {k : ℕ} (hk : p ≤ k) : p.factorial ≤ k.factorial ^ d.primeFactorsList.length :=
    (Nat.factorial_le hk).trans ((Nat.le_self_pow hlen.ne' _))
  have hnorm {l : ℕ} (hl : l ∈ d.primeFactors) :=
    prime_le_normalizer_degree hnoncomm (d := d) rfl hp hd hl
  unfold sylowNormalizerSimpleCensus
  apply Finset.le_min'
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · apply Finset.le_min'
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hfac (Nat.le_of_dvd hd0 hd)
    · obtain ⟨l, hl, rfl⟩ := mem_image.mp hx
      exact hfac ((hnorm hl).trans ((sylowNormalizerDegree_le_div_residue _ _).trans (Nat.div_le_self _ _)))
  · obtain ⟨l, hl, rfl⟩ := mem_image.mp hx
    exact hfac (hnorm hl)

private theorem factorization_lt_of_lt_two_pow {d m p : ℕ} (hd : 0 < d) (hlt : d < 2^m)
    (hp : p.Prime) : d.factorization p < m := by
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
  exact ((Nat.pow_le_pow_left hp.two_le _).trans
    (Nat.le_of_dvd hd (Nat.ordProj_dvd d p))).trans_lt hlt

private theorem chiefFactorWeight_le_of_lt_two_pow {d m : ℕ} (hd : 0 < d) (hlt : d < 2^m) :
    chiefFactorWeight d ≤ 2^(m^4) := by
  calc
    _ ≤ ∏ p ∈ d.primeFactors, p^(m^3) := by
      apply prod_le_prod
      intro p h
      have hp := Nat.prime_of_mem_primeFactors h
      have hv := factorization_lt_of_lt_two_pow hd hlt hp
      exact Nat.pow_le_pow_right hp.pos ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hv _))
    _ = (∏ p ∈ d.primeFactors, p)^(m^3) := by rw [Finset.prod_pow]
    _ ≤ (2^m)^(m^3) := Nat.pow_le_pow_left ((Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)).trans hlt.le) _
    _ = _ := by rw [← pow_mul]; ring_nf

private theorem polynomial_le_two_pow {k : ℕ} (hk : 80 ≤ k) :
    2*(8*(k+1))^4+4 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hd : 2*(8*(k+2))^4+4 ≤ 2*(2*(8*(k+1))^4+4) := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      ring_nf
      omega
    exact hd.trans (by simpa [pow_succ, Nat.mul_comm 2] using Nat.mul_le_mul_left 2 ih)

/-- For every sufficiently large prime, the natural projective group is in a binary-light
row beyond the normalizer profile allowance. Its odd part is at least that prime. -/
theorem psl_two_separates_normalizer {p : ℕ} [hp : Fact p.Prime] (hpbig : 2^80 ≤ p) :
    let S := FiniteGrp.of (PSL(2, ZMod p))
    let m := 8*(p.log2+1)
    256 ≤ m ∧ Nat.card S < 2^m ∧ p ≤ oddPart (Nat.card S) ∧
      7*(Nat.card S).factorization 2 ≤ 5*m ∧ IsSimpleGroup S ∧ ¬ IsMulCommutative S ∧
      HasSmallProjectiveRepresentation S ∧
      ¬HasLowCostSocleProfileWith sylowNormalizerSimpleCensus (binaryLightSocleBits m) S := by
  let S := FiniteGrp.of (PSL(2, ZMod p))
  let d := Nat.card S
  let m := 8*(p.log2+1)
  have hp5 : 5 ≤ p := by omega
  have hk := (Nat.le_log2 hp.out.ne_zero).mpr hpbig
  have hm : 256 ≤ m := by dsimp [m]; omega
  have hd0 : 0 < d := Nat.card_pos
  have hcard := card_projective_linear_two_mul_denominator (ZMod p)
  rw [Nat.card_zmod] at hcard
  change d*(1+p%2) = p*(p^2-1) at hcard
  have htwo : 1+p%2 ≤ 2 := by omega
  have hdiv : p ∣ d := by
    have h := hp.out.dvd_mul.mp (hcard.symm ▸ dvd_mul_right p (p^2-1))
    exact h.resolve_right (fun hh => by have := Nat.le_of_dvd (show 0 < 1+p%2 by omega) hh; omega)
  have hpow : 25 ≤ p^2 := Nat.pow_le_pow_left hp5 2
  have hlt : p < d := by
    have h1 := Nat.mul_le_mul_left d htwo
    have h2 := Nat.mul_le_mul_left p (show 3 ≤ p^2-1 by omega)
    omega
  have hcubic : d < p^3 := by
    have h1 : d ≤ d*(1+p%2) := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : p*(p^2-1) < p*p^2 := Nat.mul_lt_mul_of_pos_left (by omega) hp.out.pos
    exact (h1.trans_eq hcard).trans_lt (h2.trans_eq (by ring))
  have hbinary : d < 2^(3*(p.log2+1)) := hcubic.trans
    ((Nat.pow_lt_pow_left Nat.lt_log2_self (by decide : 3 ≠ 0)).trans_eq (by rw [← pow_mul, Nat.mul_comm 3]))
  have hdm : d < 2^m := hbinary.trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [m]; omega))
  have hv := factorization_lt_of_lt_two_pow hd0 hbinary Nat.prime_two
  have hodd : p ≤ oddPart d := by
    have h := hdiv
    rw [← two_pow_mul_oddPart d] at h
    have hh := hp.out.dvd_mul.mp h
    apply Nat.le_of_dvd (odd_oddPart hd0.ne').pos
    exact hh.resolve_left fun h2 => by have := Nat.le_of_dvd (by decide : 0 < 2) (hp.out.dvd_of_dvd_pow h2); omega
  let : IsSimpleGroup S := Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (by rw [Nat.card_zmod]; omega)
  have hnc : ¬IsMulCommutative S := by
    intro hcomm
    have hprime := Group.is_simple_iff_prime_card.mp (inferInstance : IsSimpleGroup S)
    have heq := (Nat.prime_dvd_prime_iff_eq hp.out hprime).mp hdiv
    change p = d at heq
    omega
  refine ⟨hm, hdm, hodd, by change 7*d.factorization 2 ≤ 5*(8*(p.log2+1)); omega,
    inferInstance, hnc, hasSmallProjectiveRepresentation_psl_two hp5, ?_⟩
  intro hold
  have hcost := (prime_factorial_le_sylowNormalizerSimpleCensus hnc hp.out hdiv).trans
    (census_le_budget_of_simple_low_cost_profile _ _ hold)
  have hpoly : 2*m^4+4 ≤ p :=
    (polynomial_le_two_pow hk).trans ((Nat.le_log2 hp.out.ne_zero).mp le_rfl)
  have hb : binaryLightSocleBits m ≤ m^4 := by
    have h := Nat.pow_le_pow_right (show 0 < m by omega) (by decide : 3 ≤ 4)
    unfold binaryLightSocleBits
    omega
  have hceil : 2^binaryLightSocleBits m * chiefFactorWeight d ≤ 2^(2*m^4) :=
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hb) (chiefFactorWeight_le_of_lt_two_pow hd0 hdm)).trans_eq
      (by rw [← pow_add]; congr 1; omega)
  have hfact : 2^(p-1) ≤ p.factorial := by
    have h := @Nat.factorial_mul_pow_le_factorial 1 (p-1)
    simpa [show 1+(p-1)=p by omega] using h
  have hcontra := hfact.trans (hcost.trans hceil)
  have hh := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hcontra
  omega

/-- The two binary-light recognition criteria differ at unbounded odd parts and exponents. -/
theorem exists_large_projective_outside_normalizer (B : ℕ) :
    ∃ (m : ℕ) (S : FiniteGrp.{0}), B < m ∧ 256 ≤ m ∧ Nat.card S < 2^m ∧
      B < oddPart (Nat.card S) ∧ 7*(Nat.card S).factorization 2 ≤ 5*m ∧
      IsSimpleGroup S ∧ ¬IsMulCommutative S ∧ HasSmallProjectiveRepresentation S ∧
      ¬HasLowCostSocleProfileWith sylowNormalizerSimpleCensus (binaryLightSocleBits m) S := by
  obtain ⟨p, hp0, hprime⟩ := Nat.exists_infinite_primes (max (max (B+1) (2^B)) (2^80))
  let : Fact p.Prime := ⟨hprime⟩
  have hk := (Nat.le_log2 hprime.ne_zero).mpr (show 2^B ≤ p by omega)
  obtain ⟨hm, hd, ho, hl, hs, hn, hP, hh⟩ := psl_two_separates_normalizer (p := p) (by omega)
  exact ⟨_, _, by omega, hm, hd, by omega, hl, hs, hn, hP, hh⟩

private theorem simple_not_prime_cofactor_chain {S : FiniteGrp.{0}} [IsSimpleGroup S]
    (hn : ¬IsMulCommutative S) (ho : 1 < oddPart (Nat.card S))
    {a n : ℕ} (h : PrimeCofactorChain a n) (he : n = Nat.card S) : False := by
  cases h with
  | twoPow =>
    have h' := congrArg oddPart he
    rw [oddPart_two_pow] at h'
    omega
  | @step p r hp _ hrp _ =>
    let d := Nat.card S
    change p*r = d at he
    have hdiv : p ∣ d := ⟨r, he.symm⟩
    have hd0 : 0 < d := Nat.card_pos
    have hmem := Nat.mem_primeFactors.mpr ⟨hp, hdiv, hd0.ne'⟩
    have hdeg := (prime_le_normalizer_degree hn rfl hp hdiv hmem).trans
      ((sylowNormalizerDegree_le_div_residue _ _).trans (Nat.div_le_self _ _))
    have hv := hp.factorization_pos_of_dvd hd0.ne' hdiv
    have hle := Nat.le_self_pow hv.ne' p
    have hmul := (Nat.mul_le_mul_right (d / p ^ d.factorization p) hle).trans
      (by simpa only [Nat.mul_comm (p^d.factorization p)] using Nat.div_mul_le_self d (p^d.factorization p))
    have hh := Nat.le_of_mul_le_mul_left (hmul.trans_eq he.symm) hp.pos
    change p ≤ d / p ^ d.factorization p at hdeg
    omega

/-- For each fixed bounded odd-part cutoff the projective count strictly reduces
the summed residual at unbounded exponents and odd parts. -/
theorem exists_unbounded_class_in_normalizer_remainder_outside_projective (Q B : ℕ) :
    ∃ (m : ℕ) (S : FiniteGrp.{0}), B < m ∧ 256 ≤ m ∧
      Nat.card S ∈ Ico 1 (2^m) ∧ max B 17 < oddPart (Nat.card S) ∧
      ¬ (∃ a, PrimeCofactorChain a (Nat.card S)) ∧
      remainingAfterBoundedAndSocleWith sylowNormalizerSimpleCensus Q (binaryLightSocleBits m) m (Nat.card S) S ∧
      ¬ remainingAfterBoundedAndLight (HasNormalizerProfileOrSmallProjectiveQuotient m) Q m (Nat.card S) S := by
  obtain ⟨p, hp0, hp⟩ := Nat.exists_infinite_primes (max (max (max (Q+1) (B+1)) (2^B)) (2^80))
  let : Fact p.Prime := ⟨hp⟩
  have hpbig : 2^80 ≤ p := by omega
  have hk := (Nat.le_log2 hp.ne_zero).mpr (show 2^B ≤ p by omega)
  let S := FiniteGrp.of (PSL(2, ZMod p))
  let d := Nat.card S
  let m := 8*(p.log2+1)
  obtain ⟨hm, hlt, ho, hl, hs, hn, hnew, hold⟩ := psl_two_separates_normalizer hpbig
  let : IsSimpleGroup S := hs
  have ho' : max (max Q 33) B < oddPart d := by change p ≤ oddPart d at ho; omega
  have heven : 2 ∣ d := by
    have hodd := hp.odd_of_ne_two (by omega)
    have hcard := card_projective_linear_two_mul_denominator (ZMod p)
    rw [Nat.card_zmod, Nat.odd_iff.mp hodd] at hcard
    change d*2 = p*(p^2-1) at hcard
    obtain ⟨z, hz⟩ := hodd
    have hsq : p^2 = 4*(z*(z+1))+1 := by rw [hz]; ring
    rw [hsq, Nat.add_sub_cancel] at hcard
    exact ⟨p*(z*(z+1)), by nlinarith only [hcard]⟩
  obtain ⟨_, _, hr, _⟩ := hasProductSocleProfile_singleton_of_simple S hn
  have hbot := hr (solvableRadical S) inferInstance inferInstance
  let V := FiniteGrp.of (S ⧸ solvableRadical S)
  let e : V ≃* S := (QuotientGroup.quotientMulEquivOfEq hbot).trans QuotientGroup.quotientBot
  have hclass : largeOddPartOriginalRemainderClass d S := by
    constructor
    · rintro ⟨N, hN, hsol, hcard⟩
      rw [hr N hN hsol, Subgroup.card_bot] at hcard
      omega
    · rintro ⟨⟨P, hP⟩, _⟩
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hne := P.ne_bot_of_dvd_card heven
      have htop := (IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup).resolve_left hne
      have hpg : IsPGroup 2 (⊤ : Subgroup S) := htop ▸ P.isPGroup'
      exact hn (Subgroup.center_eq_top_iff.mp
        ((IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S)).resolve_left
          (hpg.of_equiv Subgroup.topEquiv).bot_lt_center.ne'))
  refine ⟨m, S, by dsimp [m]; omega, hm, mem_Ico.mpr ⟨Nat.card_pos, hlt⟩, ?_,
    fun ⟨_, hc⟩ => simple_not_prime_cofactor_chain hn (by change 1 < oddPart d; omega) hc rfl,
    ⟨hclass, fun h => ?_, fun h => ?_, fun h => hold ((hasLowCostSocleProfileWith_mulEquiv_iff _ _ V S e).mp h.2)⟩,
    fun h => h.2.2.2 ⟨hl, Or.inr ((hasSmallProjectiveRepresentation_mulEquiv_iff V S e).mpr hnew)⟩⟩
  · change max B 17 < oddPart d
    omega
  · exact (not_le_of_gt (show Q < oddPart d by omega)) h.1
  · exact (not_le_of_gt (show max Q 33 < oddPart d by omega)) h.1

private theorem radicalQuotientEquiv {A B : FiniteGrp.{0}} (u : A ≃* B) :
    Nonempty ((A ⧸ solvableRadical A) ≃* (B ⧸ solvableRadical B)) := by
  have map_le {G H : FiniteGrp.{0}} (e : G ≃* H) :
      (solvableRadical G).map e.toMonoidHom ≤ solvableRadical H := by
    let R := solvableRadical G
    let : (R.map e.toMonoidHom).Normal := (MulEquiv.normal_map_iff (f := e)).mpr (solvableRadical_normal G)
    let : Group.IsSolvable (R.map e.toMonoidHom) :=
      Group.isSolvable_of_surjective (e.toMonoidHom.subgroupMap_surjective R)
    exact le_solvableRadical (R.map e.toMonoidHom)
  have he : (solvableRadical A).map u.toMonoidHom = solvableRadical B := by
    apply le_antisymm (map_le u)
    rw [Subgroup.map_equiv_eq_comap_symm', ← Subgroup.map_le_iff_le_comap]
    exact map_le u.symm
  exact ⟨QuotientGroup.congr _ _ u he⟩

open Classical in
/-- At arbitrarily large exponents the full sum over all surviving orders and
isomorphism classes strictly decreases after the projective count. -/
theorem exists_lt_sum_projective_remainder (Q B : ℕ) :
    ∃ m > B, let s := (Ico 1 (2^m)).filter fun n => 17 ≤ oddPart n ∧ ¬ (∃ a, PrimeCofactorChain a n)
      (∑ n ∈ s, gWith (remainingAfterBoundedAndLight (HasNormalizerProfileOrSmallProjectiveQuotient m) Q m n) n) <
        ∑ n ∈ s, gWith (remainingAfterBoundedAndSocleWith sylowNormalizerSimpleCensus Q (binaryLightSocleBits m) m n) n := by
  classical
  obtain ⟨m, S, hB, _, hmem, ho, hc, hold, hnew⟩ :=
    exists_unbounded_class_in_normalizer_remainder_outside_projective Q B
  let P n := remainingAfterBoundedAndLight (HasNormalizerProfileOrSmallProjectiveQuotient m) Q m n
  let O n := remainingAfterBoundedAndSocleWith sylowNormalizerSimpleCensus Q (binaryLightSocleBits m) m n
  have hsub (n : ℕ) : classesWith (P n) n ⊆ classesWith (O n) n :=
    Set.image_mono fun _ ⟨hcard, h₁, h₂, h₃, h₄⟩ =>
      ⟨hcard, h₁, h₂, h₃, fun h => h₄ ⟨h.1, Or.inl h.2⟩⟩
  have hl : 7*(Nat.card S).factorization 2 ≤ 5*m ∧
      HasSolvableRadicalQuotientIn HasSmallProjectiveRepresentation S := by
    by_contra! h
    apply hnew
    exact ⟨hold.1, hold.2.1, hold.2.2.1, fun ⟨ha, hq⟩ =>
      hq.elim (fun hx => hold.2.2.2 ⟨ha, hx⟩) (h ha)⟩
  have hmissing : cls S ∉ classesWith (P (Nat.card S)) (Nat.card S) := by
    rintro ⟨G, ⟨_, hG⟩, he⟩
    obtain ⟨e⟩ := (cls_eq_iff G S).mp he
    obtain ⟨f⟩ := radicalQuotientEquiv e
    exact hG.2.2.2 ⟨hl.1, Or.inr ((hasSmallProjectiveRepresentation_mulEquiv_iff _ _ f).mpr hl.2)⟩
  have hrow : gWith (P (Nat.card S)) (Nat.card S) < gWith (O (Nat.card S)) (Nat.card S) := by
    apply Set.ncard_lt_ncard _ (classesWith_finite _ _)
    exact ⟨hsub _, fun h => hmissing (h ⟨S, ⟨rfl, hold⟩, rfl⟩)⟩
  refine ⟨m, hB, sum_lt_sum (fun n _ => Set.ncard_le_ncard (hsub n) (classesWith_finite _ _)) ?_⟩
  exact ⟨Nat.card S, mem_filter.mpr ⟨hmem, by omega, hc⟩, hrow⟩

end Erdos1160
