module

public import Erdos1160.IntervalChief
public import Erdos1160.SolvableChiefFactorRecurrence

import all Erdos1160.FiniteRangeTransferSieve
import all Erdos1160.SeedFourteenPrimeTransferEnvelope
import all Erdos1160.SolvableRadicalChiefFactorFiniteCount
import Erdos1160.SolvableChiefFactor

/-!
# Tracking Sylow subgroups through a chief series

Suppose a Sylow subgroup is not normal but its image in a quotient is.
The number of Sylow subgroups then divides the order of the kernel.
In a chief series for a solvable group this requires a prime power
with a nontrivial divisor congruent to one modulo the Sylow prime.
Until such a factor occurs we count only quotients in which the Sylow
subgroup is still not normal.
-/

@[expose] public section

open Subgroup Finset

namespace Erdos1160.SylowLift

open SeedThirteen ChiefFactors

variable {p : ℕ} [Fact p.Prime]

theorem card_dvd_kernel {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (h : Subsingleton (Sylow p (G ⧸ N))) : Nat.card (Sylow p G) ∣ Nat.card N := by
  let P : Sylow p G := default
  let H := normalizer (P : Set G)
  let π := QuotientGroup.mk' N
  let Q := P.mapSurjective (QuotientGroup.mk'_surjective N)
  have hsup : (P.toSubgroup ⊔ N).Normal := by
    have hQ : Q.toSubgroup.Normal := Q.normal_of_subsingleton
    have he : Q.toSubgroup.comap π = P.toSubgroup ⊔ N := by
      change (P.toSubgroup.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = _
      rw [comap_map_eq, QuotientGroup.ker_mk']
    rw [← he]
    infer_instance
  have ht : H ⊔ N = ⊤ := by
    have htop : H ⊔ (P.toSubgroup ⊔ N) = ⊤ := P.normalizer_sup_eq_top' le_sup_left
    rwa [← sup_assoc, sup_of_le_left (show P.toSubgroup ≤ H from le_normalizer)] at htop
  have he : N.relIndex H = N.index := by
    rw [← relIndex_sup_right H N, ht, relIndex_top_right]
  have h₁ := relIndex_inf_mul_relIndex H N ⊤
  have h₂ := relIndex_inf_mul_relIndex N H ⊤
  rw [inf_top_eq, relIndex_top_right, relIndex_top_right] at h₁
  rw [inf_top_eq, he, relIndex_top_right, relIndex_top_right, inf_comm, mul_comm] at h₂
  have hindex : H.index = H.relIndex N :=
    Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero N.index_ne_zero_of_finite) (h₂.trans h₁.symm)
  rw [P.card_eq_index_normalizer]
  exact hindex.symm ▸ H.relIndex_dvd_card N

def MayLift (p d : ℕ) : Prop :=
  ∃ k ∈ socleFactoredDivisors d, k ≠ 1 ∧ k ≡ 1 [MOD p]

instance (p d : ℕ) : Decidable (MayLift p d) := by
  unfold MayLift
  infer_instance

def Exceptional (p : ℕ) (G : FiniteGrp.{0}) : Prop :=
  Group.IsSolvable G ∧ ¬ Subsingleton (Sylow p G)

private def Allowed (p t : ℕ) (G : FiniteGrp.{0}) : Prop :=
  MayLift p (t / Nat.card G) ∨ Exceptional p G

private theorem recurrence {t : ℕ} (ht : 1 < t) :
    gWith (Exceptional p) t ≤
      ∑ d ∈ radicalChiefDivisors t, gWith (Allowed p t) (t / d) * chiefWeight t d := by
  have hc := gWith_le_sum_elementary_chief_factors_of_fixed_bounds
    (Exceptional p) (Allowed p t) _ (refined_radical_chief_factor_bounds _) t
    (by omega) (by
      rintro E hE ⟨hs, hm⟩
      let : Nontrivial E := Finite.one_lt_card_iff_nontrivial.mp (hE.symm ▸ ht)
      let : Group.IsSolvable E := hs
      obtain ⟨N, r, a, hN, _, _, hmin, hr, ha, hcard, he⟩ :=
        exists_minimal_normal_elementary_abelian (⊤ : Subgroup E) top_ne_bot
      let : N.Normal := hN
      refine ⟨N, r, a, hN, hr, ha, hcard, he, hmin, ?_⟩
      by_cases h : Subsingleton (Sylow p (E ⧸ N))
      · left
        change MayLift p (t / Nat.card (E ⧸ N))
        rw [← hE, N.card_eq_card_quotient_mul_card_subgroup, Nat.mul_div_cancel_left _
          (Nat.card_pos (α := E ⧸ N))]
        unfold MayLift
        rw [socleFactoredDivisors_eq]
        exact ⟨Nat.card (Sylow p E), Nat.mem_divisors.mpr ⟨card_dvd_kernel N h, Nat.card_pos.ne'⟩,
          fun he => hm (Finite.card_le_one_iff_subsingleton.mp he.le), card_sylow_modEq_one p E⟩
      · exact Or.inr ⟨inferInstanceAs (Group.IsSolvable (E ⧸ N)), h⟩)
  rw [radicalChiefDivisors_eq]
  refine hc.trans (sum_le_sum fun d hd => ?_)
  dsimp only
  rw [Nat.factorization_def (t / d) (Nat.minFac_prime (mem_filter.mp hd).2.one_lt.ne')]
  exact le_rfl

private theorem exceptional_zero {t : ℕ} (h : ¬ p ∣ t) :
    gWith (Exceptional p) t = 0 := by
  change (classesWith (Exceptional p) t).ncard = 0
  rw [Set.ncard_eq_zero (classesWith_finite _ _)]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨G, ⟨hG, _, hx⟩, rfl⟩
  let P : Sylow p G := default
  rcases P.isPGroup'.card_eq_or_dvd with h₁ | hd
  · have hP : P.toSubgroup.Normal := by
      rw [P.toSubgroup.eq_bot_of_card_eq h₁]
      infer_instance
    let := P.unique_of_normal hP
    exact hx inferInstance
  · exact h (hG ▸ hd.trans P.toSubgroup.card_subgroup_dvd_card)

private theorem small {q : ℕ} (h : 0 < q) (h' : q < 1024) : g q ≤ 2 ^ 51 := by
  refine (FiniteRange.preceding_le h (by omega)).trans ?_
  rw [FiniteRange.precedingCap, SeedFourteen.precedingCofactorCap]
  split_ifs <;> omega

/-- At a possible change in normality we use the whole quotient count.
Otherwise the Sylow subgroup still has more than one conjugate. -/
def row (p : ℕ) (C : ℕ → ℕ) (t : ℕ) : ℕ :=
  if p ∣ t then ∑ d ∈ radicalChiefDivisors t,
    (if MayLift p d then 2 ^ 51 else C (t / d)) * chiefWeight t d
  else 0

def SmallQuotients (p n : ℕ) : Prop :=
  ∀ d ∈ radicalChiefDivisors n, MayLift p d → n / d < 1024

instance (p n : ℕ) : Decidable (SmallQuotients p n) := by
  unfold SmallQuotients
  infer_instance

theorem exceptional_le {n : ℕ} (hn : 0 < n) (hsmall : SmallQuotients p n)
    (C : ℕ → ℕ) (hc : ∀ t ∈ socleFactoredDivisors n, row p C t ≤ C t) :
    ∀ t, t ∣ n → gWith (Exceptional p) t ≤ C t := by
  rw [socleFactoredDivisors_eq] at hc
  unfold SmallQuotients at hsmall
  rw [radicalChiefDivisors_eq] at hsmall
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    by_cases hp : p ∣ t
    · have ht₀ := Nat.pos_of_dvd_of_pos ht hn
      have ht₁ := (Fact.out : p.Prime).one_lt.trans_le (Nat.le_of_dvd ht₀ hp)
      refine (recurrence ht₁).trans (le_trans ?_ (hc t (Nat.mem_divisors.mpr ⟨ht, hn.ne'⟩)))
      rw [row, ite_eq_left hp, radicalChiefDivisors_eq]
      refine sum_le_sum fun d hd => Nat.mul_le_mul_right _ ?_
      obtain ⟨hd₁, hd₂⟩ := mem_filter.mp hd
      have hdvd := Nat.dvd_of_mem_divisors hd₁
      split
      · rename_i h
        have hq := hsmall d (mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨hdvd.trans ht, hn.ne'⟩, hd₂⟩) h
        have hle : gWith (Allowed p t) (t / d) ≤ g (t / d) := by
          simpa only [gWith, and_true, g] using
            (Higman.gWith_le_of_order_cover (n := t / d) (P := Allowed p t)
              (Q := fun _ => True) (fun _ _ _ => trivial))
        exact hle.trans (small (Nat.div_pos (Nat.le_of_dvd ht₀ hdvd) hd₂.pos)
          ((Nat.div_le_div_right (Nat.le_of_dvd hn ht)).trans_lt hq))
      · rename_i h
        refine le_trans (Higman.gWith_le_of_order_cover ?_)
          (ih (t / d) (Nat.div_lt_self ht₀ hd₂.one_lt) ((Nat.div_dvd_of_dvd hdvd).trans ht))
        intro G hG ha
        refine ha.resolve_left ?_
        rw [hG, Nat.div_div_self hdvd ht₀.ne']
        exact h
    · rw [exceptional_zero hp]
      exact Nat.zero_le _

end Erdos1160.SylowLift

/-- info: 'Erdos1160.SylowLift.exceptional_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SylowLift.exceptional_le
