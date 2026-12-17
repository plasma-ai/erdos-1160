module

public import Erdos1160.SocleProfileCount
public import Erdos1160.TerminalExcess
public import Erdos1160.RefinedBounds

import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.SmallValues
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-!
# Removing cheap radical quotient profiles from the original large odd-part remainder

The original class sum splits according to its terminal socle profile.
-/

@[expose] public section

open Finset

namespace Erdos1160

abbrev socleProfileFactorOrder {d : ℕ} {j : ℕ} (s : Fin (j+1) → Fin d) (i : Fin (j+1)) := (s i).val + 1

/-- The profile is represented at order d by a positive list of length at most Ω(d). -/
def HasLowCostSocleProfileAtWith (T : ℕ → ℕ) (b d : ℕ) (E : FiniteGrp.{0}) : Prop :=
  ∃ j : Fin d.primeFactorsList.length, ∃ s : Fin (j.val+1) → Fin d,
    socleTupleCostWith T (socleProfileFactorOrder s) d ≤ 2 ^ b * chiefFactorWeight d ∧
      HasProductSocleProfile (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) (socleProfileFactorOrder s) E

/-- Use isomorphism classes so that the radical recurrence can transport the terminal condition. -/
def HasLowCostSocleProfileWith (T : ℕ → ℕ) (b : ℕ) (E : FiniteGrp.{0}) : Prop :=
  ∃ G : FiniteGrp.{0}, Nonempty (E ≃* G) ∧
    (Nat.card G = 1 ∨ HasLowCostSocleProfileAtWith T b (Nat.card G) G)

theorem hasLowCostSocleProfileWith_mulEquiv_iff (T : ℕ → ℕ) (b : ℕ) (E F : FiniteGrp.{0}) (e : E ≃* F) :
    HasLowCostSocleProfileWith T b E ↔ HasLowCostSocleProfileWith T b F := by
  constructor
  · rintro ⟨G, ⟨u⟩, h⟩
    exact ⟨G, ⟨e.symm.trans u⟩, h⟩
  · rintro ⟨G, ⟨u⟩, h⟩
    exact ⟨G, ⟨e.trans u⟩, h⟩

/-- All affordable profiles together use one envelope and its specified terminal excess. -/
theorem gWith_low_cost_radical_free_le_with (T : ℕ → ℕ)
    (hT : ∀ r, gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) r ≤ T r) (b d : ℕ) (hd : 0 < d) :
    gWith (fun E => solvableRadical E = ⊥ ∧ HasLowCostSocleProfileWith T b E) d ≤
      2 ^ b * chiefFactorEnvelope d := by
  classical
  by_cases hd1 : d = 1
  · subst d
    have h : gWith (fun E => solvableRadical E = ⊥ ∧ HasLowCostSocleProfileWith T b E) 1 ≤ g 1 :=
      Set.ncard_le_ncard (Set.image_mono fun _ hg => hg.1) (classes_finite 1)
    rw [g_one] at h
    exact h.trans (Nat.mul_pos (Nat.two_pow_pos b) (chiefFactorEnvelope_pos (by decide : 0 < 1)))
  let w := d.primeFactorsList.length
  let B := 2 ^ b * chiefFactorWeight d
  let I := Σ j : Fin w, Fin (j.val+1) → Fin d
  let R (i : I) (E : FiniteGrp.{0}) :=
    socleTupleCostWith T (socleProfileFactorOrder i.2) d ≤ B ∧
      HasProductSocleProfile (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) (socleProfileFactorOrder i.2) E
  have hraw : gWith (fun E => solvableRadical E = ⊥ ∧ HasLowCostSocleProfileWith T b E) d ≤
      gWith (HasLowCostSocleProfileAtWith T b d) d := by
    apply Set.ncard_le_ncard _ (classesWith_finite _ _)
    rintro _ ⟨E, ⟨hE, _, G, ⟨u⟩, h⟩, rfl⟩
    have hG : Nat.card G = d := (Nat.card_congr u.toEquiv).symm.trans hE
    rw [hG] at h
    exact ⟨G, ⟨hG, h.resolve_left hd1⟩, ((cls_eq_iff E G).mpr ⟨u⟩).symm⟩
  have hclasses : gWith (HasLowCostSocleProfileAtWith T b d) d ≤ ∑ i : I, gWith (R i) d := by
    apply Higman.gWith_le_sum_of_order_cover R
    rintro _ _ ⟨j, s, h⟩
    exact ⟨⟨j, s⟩, h⟩
  have hterm (i : I) : gWith (R i) d ≤ B := by
    by_cases h : socleTupleCostWith T (socleProfileFactorOrder i.2) d ≤ B
    · exact (Higman.gWith_le_of_order_cover (fun _ _ (hG : R i _) => hG.2)).trans
        ((gWith_product_socle_profile_le_tuple_cost_with (socleProfileFactorOrder i.2) T hT).trans h)
    · have hz : gWith (R i) d = 0 := by
        change (classesWith (R i) d).ncard = 0
        rw [Set.ncard_eq_zero (classesWith_finite _ _)]
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro _ ⟨G, ⟨_, hG⟩, _⟩
        exact h hG.1
      rw [hz]
      exact Nat.zero_le _
  have hw : 0 < w := List.length_pos_of_ne_nil ((Nat.primeFactorsList_ne_nil d).mpr (by omega))
  have hwd : w ≤ d := Nat.lt_two_pow_self.le.trans (two_pow_primeFactorsList_length_le hd.ne')
  have hcount : Fintype.card I ≤ d ^ (2*w) := by
    calc
      _ = ∑ j : Fin w, d ^ (j.val+1) := by simp [I, Fintype.card_sigma]
      _ ≤ ∑ _ : Fin w, d ^ w := sum_le_sum fun j _ => Nat.pow_le_pow_right hd j.isLt
      _ = w * d ^ w := by simp
      _ ≤ d * d ^ w := Nat.mul_le_mul_right _ hwd
      _ = d ^ (w+1) := (pow_succ' d w).symm
      _ ≤ _ := Nat.pow_le_pow_right hd (by omega)
  calc
    _ ≤ ∑ i : I, gWith (R i) d := hraw.trans hclasses
    _ ≤ ∑ _ : I, B := sum_le_sum fun i _ => hterm i
    _ = Fintype.card I * B := by simp
    _ ≤ d ^ (2*w) * B := Nat.mul_le_mul_right _ hcount
    _ = 2 ^ b * chiefFactorEnvelope d := by
      unfold chiefFactorEnvelope
      dsimp [B, w]
      ring

/-- The profile is represented at order d by a positive list of length at most Ω(d). -/
def HasLowCostSocleProfileAt (b d : ℕ) (E : FiniteGrp.{0}) : Prop :=
  HasLowCostSocleProfileAtWith (fun r => r.factorial ^ r.primeFactorsList.length) b d E

/-- Use isomorphism classes so that the radical recurrence can transport the terminal condition. -/
def HasLowCostSocleProfile (b : ℕ) (E : FiniteGrp.{0}) : Prop :=
  HasLowCostSocleProfileWith (fun r => r.factorial ^ r.primeFactorsList.length) b E

private theorem hasLowCostSocleProfile_mulEquiv_iff (b : ℕ) (E F : FiniteGrp.{0}) (e : E ≃* F) :
    HasLowCostSocleProfile b E ↔ HasLowCostSocleProfile b F :=
  hasLowCostSocleProfileWith_mulEquiv_iff _ b E F e

/-- All affordable profiles together use one envelope and its specified terminal excess. -/
theorem gWith_low_cost_radical_free_le (b d : ℕ) (hd : 0 < d) :
    gWith (fun E => solvableRadical E = ⊥ ∧ HasLowCostSocleProfile b E) d ≤
      2 ^ b * chiefFactorEnvelope d :=
  gWith_low_cost_radical_free_le_with _ (gWith_le_regular_perm_tuples _) b d hd

/-- This counted family uses one sixty-fourth at the original strict light cutoff. -/
theorem mul_sum_binary_light_low_cost_socle_le {m b : ℕ} (hm : 256 ≤ m)
    (hb : 135*b + 240*m^2 + 240*m + 1080 ≤ m^3) :
    64 * (∑ n ∈ Ico 1 (2^m) with 17 ≤ oddPart n ∧ 7*n.factorization 2 ≤ 5*m,
      gWith (HasSolvableRadicalQuotientIn (HasLowCostSocleProfile b)) n) ≤ g (2^m) := by
  apply mul_sum_binary_light_radical_quotient_in_le_of_terminal_excess hm hb
    (HasLowCostSocleProfile b) (hasLowCostSocleProfile_mulEquiv_iff b)
  intro n hn _ _ _ d hd
  exact gWith_low_cost_radical_free_le b d (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hn)

abbrev largeOddPartOriginalRemainderClass (n : ℕ) (G : FiniteGrp.{0}) :=
  ¬ HasNormalSolvable (oddPart n) G ∧ ¬ HasNormalSylowTwoWithNilpotentComplement (oddPart n) G

open Classical in
def LargeOddPartAfterLowCostSocleAt (b m : ℕ) : Prop :=
  64 * (∑ n ∈ Ico 1 (2^m) with 17 ≤ oddPart n ∧ ¬ (∃ a, PrimeCofactorChain a n),
    gWith (fun G => largeOddPartOriginalRemainderClass n G ∧
      ¬ (7*n.factorization 2 ≤ 5*m ∧
        HasSolvableRadicalQuotientIn (HasLowCostSocleProfile b) G)) n) ≤ 7*g (2^m)

/-- This implication returns the original remainder directly and uses no cumulative comparison. -/
theorem largeOddPartRemainderBound_of_low_cost_socle {T : ℕ} (b : ℕ → ℕ) (hT : 256 ≤ T)
    (hbudget : ∀ m, T ≤ m → 135*b m + 240*m^2 + 240*m + 1080 ≤ m^3)
    (hother : ∀ m, T ≤ m → LargeOddPartAfterLowCostSocleAt (b m) m) :
    LargeOddPartRemainderBound T := by
  classical
  intro m hm
  let s := (Ico 1 (2^m)).filter fun n => 17 ≤ oddPart n ∧ ¬ (∃ a, PrimeCofactorChain a n)
  let P := HasSolvableRadicalQuotientIn (HasLowCostSocleProfile (b m))
  let R (n : ℕ) (G : FiniteGrp.{0}) :=
    largeOddPartOriginalRemainderClass n G ∧ ¬ (7*n.factorization 2 ≤ 5*m ∧ P G)
  let f (n : ℕ) := if 7*n.factorization 2 ≤ 5*m then gWith P n else 0
  have hrow (n : ℕ) : gWith (largeOddPartOriginalRemainderClass n) n ≤ gWith (R n) n + f n := by
    by_cases hl : 7*n.factorization 2 ≤ 5*m
    · let A : Fin 2 → FiniteGrp.{0} → Prop := ![R n, P]
      have h := Higman.gWith_le_sum_of_order_cover A (n := n)
        (P := largeOddPartOriginalRemainderClass n) (by
          intro G _ hG
          by_cases hP : P G
          · exact ⟨1, hP⟩
          · exact ⟨0, hG, fun h => hP h.2⟩)
      simpa [A, Fin.sum_univ_two, f, hl] using h
    · have h := Higman.gWith_le_of_order_cover (n := n)
        (P := largeOddPartOriginalRemainderClass n) (Q := R n)
        (fun _ _ hG => ⟨hG, fun h => hl h.1⟩)
      simpa [f, hl] using h
  have hsum : (∑ n ∈ s, gWith (largeOddPartOriginalRemainderClass n) n) ≤
      (∑ n ∈ s, gWith (R n) n) + ∑ n ∈ s, f n := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun n _ => hrow n
  have hsub : (s.filter fun n => 7*n.factorization 2 ≤ 5*m) ⊆
      ((Ico 1 (2^m)).filter fun n => 17 ≤ oddPart n ∧ 7*n.factorization 2 ≤ 5*m) := by
    intro n hn
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hn
    obtain ⟨hr, ho⟩ := mem_filter.mp h₁
    exact mem_filter.mpr ⟨hr, ho.1, h₂⟩
  have hf : 64 * (∑ n ∈ s, f n) ≤ g (2^m) := by
    have h := sum_le_sum_of_subset hsub (f := gWith P)
    rw [sum_filter] at h
    exact (Nat.mul_le_mul_left _ h).trans (mul_sum_binary_light_low_cost_socle_le (hT.trans hm) (hbudget m hm))
  have hr := hother m hm
  change 64 * (∑ n ∈ s, gWith (R n) n) ≤ 7 * g (2^m) at hr
  change 8 * (∑ n ∈ s, gWith (largeOddPartOriginalRemainderClass n) n) ≤ g (2^m)
  omega

end Erdos1160
