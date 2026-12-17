module

public import Erdos1160.RadicalFreeTerminalCount
public import Erdos1160.PrescribedSylowChiefRecurrence

import Erdos1160.NormalSylowTwoNilpotentComplementTail
import Erdos1160.PrescribedSylowProfiles
import Erdos1160.SmallValues

/-! # Prescribed Sylow counts from the radical-free quotient census -/

public section

set_option autoImplicit false

open Finset

namespace Erdos1160

/-- The number of radical-free groups of a given order is at most the order
raised to twice its number of prime factors counted with multiplicity. -/
@[expose] def RadicalFreeGroupCountBound : Prop :=
  ∀ d : ℕ, 1 < d →
    gWith (fun G => solvableRadical G = ⊥) d ≤ d ^ (2 * d.primeFactorsList.length)

private theorem radicalMarkedTerminal_le {J : Type} [Fintype J] {d r : ℕ}
    {P : J → FiniteGrp.{0}} (prime : J → ℕ) (hprime : Function.Injective prime)
    (hp : ∀ j, (prime j).Prime) (valid : PrescribedSylowSizes prime d P)
    (hsize : d < 2 ^ r) (hcensus : RadicalFreeGroupCountBound) :
    Finite (RadicalMarkedClass d d P) ∧
      Nat.card (RadicalMarkedClass d d P) ≤ 2 ^ (3 * r ^ 2) := by
  have hcount : gWith (fun G => solvableRadical G = ⊥) d ≤
      d ^ (2 * d.primeFactorsList.length) := by
    by_cases hd : 1 < d
    · exact hcensus d hd
    · have he : d = 1 := by have := valid.positive; omega
      subst d
      have hsub : classesWith (fun G => solvableRadical G = ⊥) 1 ⊆
          cls '' {G : FiniteGrp.{0} | Nat.card G = 1} := Set.image_mono fun _ h => h.1
      simpa only [one_pow, g_one] using
        (show gWith (fun G => solvableRadical G = ⊥) 1 ≤ g 1 from
          Set.ncard_le_ncard hsub (classes_finite 1))
  have hbot (M : RadicalMarked d d P) : solvableRadical M.group = ⊥ := by
    let R := solvableRadical M.group
    have hquot : Nat.card (M.group ⧸ R) = d := M.property
    have hprod := R.card_eq_card_quotient_mul_card_subgroup
    have hcard : Nat.card R = 1 := by
      apply Nat.eq_of_mul_eq_mul_left valid.positive
      calc
        d * Nat.card R = Nat.card (M.group ⧸ R) * Nat.card R :=
          congrArg (fun a => a * Nat.card R) hquot.symm
        _ = Nat.card M.group := hprod.symm
        _ = d * 1 := M.card_eq.trans (Nat.mul_one d).symm
    exact R.eq_bot_of_card_eq hcard
  let realize (M : RadicalMarked d d P) :
      GroupWithMarks (fun G => solvableRadical G = ⊥) d (fun j => (P j : Type)) :=
    ⟨M.group, M.card_eq, hbot M, M.mark⟩
  let code : RadicalMarkedClass d d P →
      GroupWithMarksClass (fun G => solvableRadical G = ⊥) d (fun j => (P j : Type)) :=
    Quotient.map realize (fun _ _ h => h)
  have hcode : Function.Injective code := by
    intro x y
    induction x, y using Quotient.inductionOn₂ with
    | _ U V =>
      intro h
      change Quotient.mk _ (realize U) = Quotient.mk _ (realize V) at h
      have he : (groupWithMarksSetoid (fun G => solvableRadical G = ⊥) d
          (fun j => (P j : Type))).r (realize U) (realize V) := Quotient.exact h
      exact Quotient.sound he
  obtain ⟨finite, count⟩ := finite_and_card_marked_radical_free_terminal_le_of_census
    prime hprime hp valid.size valid.positive le_rfl hsize.le hcount
  let : Finite
      (GroupWithMarksClass (fun G => solvableRadical G = ⊥) d (fun j => (P j : Type))) := finite
  exact ⟨Finite.of_injective code hcode, (Nat.card_le_card_of_injective code hcode).trans count⟩

/-- Sum the fixed-terminal marked bounds over the possible quotient orders. -/
theorem finite_and_card_marked_le_of_radical_free_census {J : Type} [Fintype J] [DecidableEq J]
    {n r : ℕ} {P : J → FiniteGrp.{0}} (prime : J → ℕ) (hprime : Function.Injective prime)
    (hp : ∀ j, (prime j).Prime) (valid : PrescribedSylowSizes prime n P)
    (hsize : n < 2 ^ r) (hJ : Fintype.card J ≤ r) (hcensus : RadicalFreeGroupCountBound) :
    Finite (InjectivelyMarkedGroupClass (fun _ => True) n (fun j => (P j : Type))) ∧
      Nat.card (InjectivelyMarkedGroupClass (fun _ => True) n (fun j => (P j : Type))) ≤
        2 ^ (14 * (r + 1) ^ 2) := by
  classical
  let D := (Icc 1 n : Finset ℕ)
  let M (d : D) := RadicalMarkedClass n d.val P
  let T := 2 ^ (3 * r ^ 2)
  let W := 2 ^ (10 * r * Nat.log 2 n)
  have hcounts (d : D) : Finite (M d) ∧ Nat.card (M d) ≤ T * W :=
    radicalMarked_recursive_bound prime hp hprime r hJ d.val T
      (fun _ valid' hsize' => radicalMarkedTerminal_le prime hprime hp valid' hsize' hcensus)
      n P valid hsize (mem_Icc.mp d.property).2
  let (d : D) : Finite (M d) := (hcounts d).1
  let X := InjectivelyMarkedGroupClass (fun _ => True) n (fun j => (P j : Type))
  let realize (d : D) (G : RadicalMarked n d.val P) :
      InjectivelyMarkedGroup (fun _ => True) n (fun j => (P j : Type)) :=
    { group := G.group
      card_eq := G.card_eq
      property := trivial
      mark := G.mark
      mark_injective := G.mark_injective }
  let f (x : Σ d : D, M d) : X := Quotient.map (realize x.1) (fun _ _ h => h) x.2
  have hf : Function.Surjective f := by
    intro x
    induction x using Quotient.inductionOn with
    | _ G =>
      let R := solvableRadical G.group
      have hdpos : 1 ≤ Nat.card (G.group ⧸ R) := Nat.card_pos
      have hdn : Nat.card (G.group ⧸ R) ≤ n := by
        have hprod := R.card_eq_card_quotient_mul_card_subgroup
        rw [G.card_eq] at hprod
        exact (Nat.le_mul_of_pos_right _ (Nat.card_pos (α := R))).trans_eq hprod.symm
      let d : D := ⟨Nat.card (G.group ⧸ R), mem_Icc.mpr ⟨hdpos, hdn⟩⟩
      let H : RadicalMarked n d.val P :=
        { group := G.group
          card_eq := G.card_eq
          property := rfl
          mark := G.mark
          mark_injective := G.mark_injective }
      exact ⟨⟨d, Quotient.mk _ H⟩, Quotient.sound ⟨MulEquiv.refl _, fun _ _ => rfl⟩⟩
  refine ⟨Finite.of_surjective f hf, ?_⟩
  have hlog : Nat.log 2 n ≤ r := (Nat.log_lt_of_lt_pow valid.positive.ne' hsize).le
  have hexp : r + (3 * r ^ 2 + 10 * r * Nat.log 2 n) ≤ 14 * (r + 1) ^ 2 := by
    nlinarith only [Nat.mul_le_mul_left (10 * r) hlog, Nat.zero_le r, Nat.zero_le (r ^ 2)]
  calc
    _ ≤ Nat.card (Σ d : D, M d) := Nat.card_le_card_of_surjective f hf
    _ = ∑ d : D, Nat.card (M d) := Nat.card_sigma
    _ ≤ ∑ _ : D, T * W := Finset.sum_le_sum fun d _ => (hcounts d).2
    _ = n * (T * W) := by simp [D, Nat.card_Icc]
    _ ≤ 2 ^ r * (T * W) := Nat.mul_le_mul_right _ hsize.le
    _ = 2 ^ (r + (3 * r ^ 2 + 10 * r * Nat.log 2 n)) := by simp [T, W, pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hexp

/-- The radical-free census bounds the number of groups with prescribed
Sylow isomorphism types by a quadratic exponent in the binary logarithm. -/
theorem g_le_mul_sylow_profiles_of_radical_free_census
    (hcensus : RadicalFreeGroupCountBound) {n r : ℕ} (hn : 0 < n) (hsize : n < 2 ^ r) :
    g n ≤ 2 ^ (14 * (r + 1) ^ 2) * ∏ p ∈ n.primeFactors, g (p ^ n.factorization p) := by
  classical
  have hprimeCard : 2 ^ n.primeFactors.card ≤ n :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by simpa [Nat.toFinset_factors] using
      n.primeFactorsList.toFinset_card_le)).trans
      (two_pow_primeFactorsList_length_le hn.ne')
  have hJ : Fintype.card n.primeFactors ≤ r := by
    rw [Fintype.card_coe]
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hprimeCard.trans hsize.le)
  suffices hmain : gWith (fun _ => True) n ≤
      2 ^ (14 * (r + 1) ^ 2) * ∏ p ∈ n.primeFactors, g (p ^ n.factorization p) by
    simpa [gWith, g] using hmain
  apply gWith_le_mul_sylow_profiles_of_marked
  intro profile
  let P (j : n.primeFactors) := sylowProfileRepresentative (profile j)
  let prime (j : n.primeFactors) := j.val
  have valid : PrescribedSylowSizes prime n P :=
    ⟨hn, fun j => sylowProfileRepresentative_card (profile j), fun p hp hdiv =>
      ⟨⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdiv, hn.ne'⟩⟩, rfl⟩⟩
  exact finite_and_card_marked_le_of_radical_free_census prime Subtype.val_injective
    (fun j => Nat.prime_of_mem_primeFactors j.property) valid hsize hJ hcensus

end Erdos1160

/-- info: 'Erdos1160.g_le_mul_sylow_profiles_of_radical_free_census' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_le_mul_sylow_profiles_of_radical_free_census
