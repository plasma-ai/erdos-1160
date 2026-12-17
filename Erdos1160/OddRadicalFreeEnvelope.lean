module

public import Erdos1160.FiniteOddNonsolvableCounts
public import Erdos1160.SolvableRadicalChiefFactorRecurrence

import all Erdos1160.OddExtensionFibers
import all Erdos1160.OddOrderRecurrence
import Erdos1160.SolvableChiefFactor

/-!
# The odd-order envelope from groups with trivial solvable radical
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem odd_nonsolvable_chief_factor_count {p r q : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hr : 0 < r) (hq : Odd q) :
    (gWith (HasElementaryChiefFactorWithQuotient (fun G => ¬ Group.IsSolvable G) p r q)
      (p ^ r * q) : ℝ) ≤ (2 : ℝ) ^ oddOrderExtensionCost q p r *
        gWith (fun G => ¬ Group.IsSolvable G) q := by
  let : Fact p.Prime := ⟨hp⟩
  let B := (2 : ℝ) ^ oddOrderExtensionCost q p r
  have h := gWith_elementary_chief_factor_with_quotient_le_of_bound
    (fun G => ¬ Group.IsSolvable G) p r q ⌊B⌋₊ hr (by
      intro Q hQ _
      apply Nat.le_floor
      have hsub : gWith (HasIrreducibleElementaryExtension p r Q) (p ^ r * q) ≤
          gWith (fun E => Nonempty (GroupExtension (ElementaryAbelianCoordinates p r) E Q))
            (p ^ r * q) :=
        Set.ncard_le_ncard (Set.image_mono fun _ ⟨hc, S, _⟩ => ⟨hc, ⟨S⟩⟩) (classesWith_finite _ _)
      have hfiber := gWith_elementary_abelian_extensions_le_relator_exponent (r := r) hp Q
      rw [hQ] at hfiber
      have hsub' : (gWith (HasIrreducibleElementaryExtension p r Q) (p ^ r * q) : ℝ) ≤
          gWith (fun E => Nonempty (GroupExtension (ElementaryAbelianCoordinates p r) E Q))
            (p ^ r * q) := by exact_mod_cast hsub
      exact hsub'.trans (hfiber.trans (oddElementaryRelatorWeight_le_exp hq hp hp2)))
  rw [Nat.mul_comm (gWith (fun G => ¬ Group.IsSolvable G) q) ⌊B⌋₊] at h
  have h' : (gWith (HasElementaryChiefFactorWithQuotient (fun G => ¬ Group.IsSolvable G) p r q)
      (p ^ r * q) : ℝ) ≤ (⌊B⌋₊ : ℝ) * gWith (fun G => ¬ Group.IsSolvable G) q := by exact_mod_cast h
  exact h'.trans (mul_le_mul_of_nonneg_right (Nat.floor_le (by dsimp [B]; positivity)) (by positivity))

private theorem odd_nonsolvable_nontrivial_radical_le {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hprev : ∀ q < n, Odd q → (gWith (fun G => ¬ Group.IsSolvable G) q : ℝ) ≤
      (1 / 40 : ℝ) * (2 : ℝ) ^ oddOrderMassEnvelope q) :
    (gWith (fun G => ¬ Group.IsSolvable G ∧ solvableRadical G ≠ ⊥) n : ℝ) ≤
      (39 / 1600 : ℝ) * (2 : ℝ) ^ oddOrderMassEnvelope n := by
  classical
  let Branch (i j : ℕ) (E : FiniteGrp.{0}) : Prop :=
    let p := 2 * i + 3
    let r := j + 1
    p.Prime ∧ p ^ r ∣ n ∧
      HasElementaryChiefFactorWithQuotient (fun G => ¬ Group.IsSolvable G) p r (n / p ^ r) E
  have hcover : gWith (fun G => ¬ Group.IsSolvable G ∧ solvableRadical G ≠ ⊥) n ≤
      ∑ x : Fin n × Fin n, gWith (Branch x.1 x.2) n := by
    apply gWith_le_sum_of_cover
    rintro E hE ⟨hnon, hrad⟩
    obtain ⟨N, p, r, hN, hNR, _, hmin, hp, hr, hcard, he⟩ :=
      exists_minimal_normal_elementary_abelian (solvableRadical E) hrad
    let : N.Normal := hN
    let : Group.IsSolvable N := Group.isSolvable_of_isSolvable_injective
      (f := Subgroup.inclusion hNR) (Subgroup.inclusion_injective hNR)
    have hnonQ : ¬ Group.IsSolvable (E ⧸ N) := fun hQ => by
      let : Group.IsSolvable (E ⧸ N) := hQ
      exact hnon (Group.isSolvable_of_subgroup_quotient N)
    have hprod : p ^ r * Nat.card (E ⧸ N) = n := by
      rw [← hcard, ← N.index_eq_card, N.card_mul_index, hE]
    have hdvd : p ^ r ∣ n := ⟨_, hprod.symm⟩
    have hpn := (dvd_pow_self p hr.ne').trans hdvd
    have hp_le := Nat.le_of_dvd (by omega : 0 < n) hpn
    have hr_lt : r < n :=
      Nat.lt_two_pow_self.trans_le ((Nat.pow_le_pow_left hp.two_le _).trans (Nat.le_of_dvd (by omega) hdvd))
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (fun h => ho.not_two_dvd_nat (h ▸ hpn))
    have hp2 := hp.two_le
    refine ⟨⟨⟨k - 1, by omega⟩, ⟨r - 1, by omega⟩⟩, ?_⟩
    dsimp only [Branch]
    rw [show 2 * (k - 1) + 3 = p by omega, Nat.sub_add_cancel (by omega : 1 ≤ r)]
    refine ⟨hp, hdvd, N, hN, ?_, hnonQ, he, hmin⟩
    rw [← hprod, Nat.mul_div_cancel_left _ (Nat.pow_pos hp.pos)]
  let A := (1 / 40 : ℝ) * (2 : ℝ) ^ oddOrderMassEnvelope n
  calc
    _ ≤ ∑ x : Fin n × Fin n, (gWith (Branch x.1 x.2) n : ℝ) := by exact_mod_cast hcover
    _ = ∑ i ∈ range n, ∑ j ∈ range n, (gWith (Branch i j) n : ℝ) := by
      rw [Fintype.sum_prod_type]
      rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin n, (gWith (Branch i j) n : ℝ)) n]
      refine sum_congr rfl fun i _ => ?_
      exact Fin.sum_univ_eq_sum_range (fun j => (gWith (Branch i j) n : ℝ)) n
    _ ≤ ∑ i ∈ range n, ∑ j ∈ range n, oddExtensionWeight (2 * i + 3) ^ (j + 1) * A := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      let p := 2 * i + 3
      let r := j + 1
      by_cases hb : p.Prime ∧ p ^ r ∣ n
      · let q := n / p ^ r
        have hprod : p ^ r * q = n := Nat.mul_div_cancel' hb.2
        have hqOdd := (Nat.odd_mul.mp (hprod.symm ▸ ho)).2
        have hq : q ≠ 0 := by intro hz; rw [hz, mul_zero] at hprod; omega
        have hp2 : p ≠ 2 := by dsimp [p]; omega
        have hr : 0 < r := Nat.succ_pos _
        have hlt : q < n := Nat.div_lt_self (by omega) (Nat.one_lt_pow hr.ne' hb.1.one_lt)
        have hcount := odd_nonsolvable_chief_factor_count hb.1 hp2 hr hqOdd
        rw [hprod] at hcount
        have heq (E : FiniteGrp.{0}) : Branch i j E =
            HasElementaryChiefFactorWithQuotient (fun G => ¬ Group.IsSolvable G) p r q E := by
          change (p.Prime ∧ p ^ r ∣ n ∧ _) = _
          simp only [hb.1, hb.2, true_and]
          rfl
        rw [funext heq]
        refine hcount.trans ((mul_le_mul_of_nonneg_left (hprev q hlt hqOdd) (by positivity)).trans ?_)
        have hweight := extension_exp_le_weight_mul (r := r) hq hb.1
        rw [hprod] at hweight
        dsimp only [A]
        change _ ≤ oddExtensionWeight p ^ r * _
        linarith only [hweight]
      · have hnone (E : FiniteGrp.{0}) : ¬ Branch i j E := fun h => hb ⟨h.1, h.2.1⟩
        simp only [gWith, Set.ofPred_false, hnone, and_false, Set.image_empty, Set.ncard_empty, Nat.cast_zero]
        dsimp [A, oddExtensionWeight]
        positivity
    _ = (∑ i ∈ range n, ∑ j ∈ range n, oddExtensionWeight (2 * i + 3) ^ (j + 1)) * A := by
      simp only [sum_mul]
    _ ≤ (39 / 40 : ℝ) * A := mul_le_mul_of_nonneg_right (sum_oddExtensionWeight_pow_le n n)
      (by dsimp [A]; positivity)
    _ = _ := by dsimp [A]; ring

/-- The radical-free terminal count at odd orders below the cutoff suffices for
the nonsolvable part of the finite odd-order envelope. -/
theorem finiteNonsolvableOddCountBound_of_radical_free {T : ℕ}
    (hroot : ∀ n : ℕ, 1 < n → n < 2 ^ T → Odd n → ¬ OddOrderSolvabilityCriterion n →
      (gWith (fun G => solvableRadical G = ⊥) n : ℝ) ≤
        (1 / 1600 : ℝ) * (2 : ℝ) ^ oddOrderMassEnvelope n) :
    FiniteNonsolvableOddCountBound T := by
  classical
  have hall (n : ℕ) (hnT : n < 2 ^ T) (ho : Odd n) :
      (gWith (fun G => ¬ Group.IsSolvable G) n : ℝ) ≤
        (1 / 40 : ℝ) * (2 : ℝ) ^ oddOrderMassEnvelope n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hs : OddOrderSolvabilityCriterion n
      · rw [gWith_nonsolvable_eq_zero_of_oddOrderSolvabilityCriterion ho hs, Nat.cast_zero]
        positivity
      have hn : 1 < n := by
        by_contra! hn
        interval_cases n <;> exact hs (.twoPrimes (by simp))
      let F : Fin 2 → FiniteGrp.{0} → Prop :=
        ![fun G => solvableRadical G = ⊥, fun G => ¬ Group.IsSolvable G ∧ solvableRadical G ≠ ⊥]
      have hsplit : gWith (fun G => ¬ Group.IsSolvable G) n ≤ ∑ i, gWith (F i) n := by
        apply gWith_le_sum_of_cover
        intro E _ hnon
        by_cases hrad : solvableRadical E = ⊥
        · exact ⟨0, hrad⟩
        · exact ⟨1, hnon, hrad⟩
      simp only [F, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Matrix.cons_val_zero,
        Matrix.cons_val_succ] at hsplit
      have hbranch := odd_nonsolvable_nontrivial_radical_le hn ho
        (fun q hq hodd => ih q hq (hq.trans hnT) hodd)
      have h := hroot n hn hnT ho hs
      have hsplit' : (gWith (fun G => ¬ Group.IsSolvable G) n : ℝ) ≤
          (gWith (fun G => solvableRadical G = ⊥) n : ℝ) +
            gWith (fun G => ¬ Group.IsSolvable G ∧ solvableRadical G ≠ ⊥) n := by exact_mod_cast hsplit
      exact hsplit'.trans (by linarith only [h, hbranch])
  exact fun n _ hnT ho _ => hall n hnT ho

end Erdos1160

/-- info: 'Erdos1160.finiteNonsolvableOddCountBound_of_radical_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteNonsolvableOddCountBound_of_radical_free
