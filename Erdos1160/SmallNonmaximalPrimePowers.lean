module

public import Erdos1160.Classes
public import Erdos1160.SylowCore
public import Erdos1160.OddLeastPrimeTransfer

/-!
# Solvability from the exponents of the smaller prime factors
-/

@[expose] public section

namespace Erdos1160

/-- Every prime factor below the largest prime factor has exponent at most two. -/
def HasSmallNonmaximalPrimePowers (n : ℕ) : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < q → q ∣ n → ¬ p ^ 3 ∣ n

theorem HasSmallNonmaximalPrimePowers.of_dvd {n m : ℕ}
    (hn : HasSmallNonmaximalPrimePowers n) (hm : m ∣ n) :
    HasSmallNonmaximalPrimePowers m := by
  intro p q hp hq hpq hqm hpm
  exact hn p q hp hq hpq (hqm.trans hm) (hpm.trans hm)

private theorem isSolvable_of_card_one (G : FiniteGrp.{0}) (hG : Nat.card G = 1) :
    Group.IsSolvable G := by
  let : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hG).1
  infer_instance

/-- An odd-order group is solvable if every nonmaximal prime factor has exponent
at most two. -/
theorem isSolvable_of_small_nonmaximal_prime_powers
    (G : FiniteGrp.{0}) (hodd : Odd (Nat.card G))
    (hsmall : HasSmallNonmaximalPrimePowers (Nat.card G)) : Group.IsSolvable G := by
  have aux : ∀ n : ℕ, ∀ H : FiniteGrp.{0}, Nat.card H = n →
      Odd n → HasSmallNonmaximalPrimePowers n → Group.IsSolvable H := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro H hH hn hsmall
      by_cases hn1 : n = 1
      · exact isSolvable_of_card_one H (hH.trans hn1)
      have hn0 : n ≠ 0 := by rintro rfl; exact (by decide : ¬ Odd (0 : ℕ)) hn
      let p := n.minFac
      let e := n.factorization p
      let c := ordCompl[p] n
      have hp : p.Prime := Nat.minFac_prime hn1
      let : Fact p.Prime := ⟨hp⟩
      have hprod : p ^ e * c = n := Nat.ordProj_mul_ordCompl_eq_self n p
      by_cases hc1 : c = 1
      · have hHp : IsPGroup p H := IsPGroup.of_card (hH.trans (by simpa only [hc1, mul_one] using hprod.symm))
        let : Group.IsNilpotent H := hHp.isNilpotent
        infer_instance
      let q := c.minFac
      have hq : q.Prime := Nat.minFac_prime hc1
      have hqc : q ∣ c := Nat.minFac_dvd c
      have hcn : c ∣ n := Nat.ordCompl_dvd n p
      have hpc : ¬ p ∣ c := Nat.not_dvd_ordCompl hp hn0
      have hpq : p < q := lt_of_le_of_ne (Nat.minFac_le_of_dvd hq.two_le (hqc.trans hcn)) (by
        intro heq
        exact hpc (heq ▸ hqc))
      have he : e ≤ 2 := by
        by_contra! h
        apply hsmall p q hp hq hpq (hqc.trans hcn)
        exact (pow_dvd_pow p (show 3 ≤ e by omega)).trans (Nat.ordProj_dvd n p)
      have hepos : 0 < e := Nat.Prime.factorization_pos_of_dvd hp hn0 (Nat.minFac_dvd n)
      let P : Sylow p H := default
      obtain ⟨hP, hindex⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (hH.trans hprod.symm) hpc
      have hPsmall : Nat.card P = p ∨ Nat.card P = p ^ 2 := by
        rcases (show e = 1 ∨ e = 2 by omega) with h | h
        · left
          simpa only [h, pow_one] using hP
        · right
          simpa only [h] using hP
      obtain ⟨f, hcomp, _⟩ :=
        exists_least_prime_sylow_normal_complement P (congrArg Nat.minFac hH) (hH.symm ▸ hn) hPsmall
      let K := f.ker
      have hKcard : Nat.card K = c := hcomp.index_eq_card.symm.trans hindex
      have hcpos : 0 < c := Nat.ordCompl_pos p hn0
      have hclt : c < n := calc
        c = 1 * c := (one_mul c).symm
        _ < p ^ e * c := Nat.mul_lt_mul_of_pos_right (Nat.one_lt_pow hepos.ne' hp.one_lt) hcpos
        _ = n := hprod
      let : Group.IsSolvable K := ih c hclt (FiniteGrp.of K) hKcard
        ((Nat.odd_mul.mp (hprod.symm ▸ hn)).2) (hsmall.of_dvd hcn)
      have hquot : Nat.card (H ⧸ K) = p ^ e :=
        K.index_eq_card.symm.trans (hcomp.symm.index_eq_card.trans hP)
      let : Group.IsNilpotent (H ⧸ K) := (IsPGroup.of_card hquot).isNilpotent
      exact Group.isSolvable_of_subgroup_quotient K
  exact aux (Nat.card G) G rfl hodd hsmall

/-- The arithmetic criterion excludes nonsolvable groups from this order. -/
theorem gWith_nonsolvable_eq_zero_of_smallNonmaximalPrimePowers {n : ℕ}
    (hn : Odd n) (hsmall : HasSmallNonmaximalPrimePowers n) :
    gWith (fun G => ¬ Group.IsSolvable G) n = 0 := by
  have hempty : {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ Group.IsSolvable G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG, hnon⟩
    exact hnon (isSolvable_of_small_nonmaximal_prime_powers G (hG.symm ▸ hn) (hG.symm ▸ hsmall))
  simp [gWith, hempty]

end Erdos1160

/-- info: 'Erdos1160.isSolvable_of_small_nonmaximal_prime_powers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.isSolvable_of_small_nonmaximal_prime_powers

/-- info: 'Erdos1160.gWith_nonsolvable_eq_zero_of_smallNonmaximalPrimePowers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_nonsolvable_eq_zero_of_smallNonmaximalPrimePowers
