module

public import Erdos1160.SolvablePrimeIndexCyclic

import all Erdos1160.CyclicRelativeActionRepresentatives
import all Erdos1160.NilpotentActionRepresentatives

/-!
# Action representatives for solvable groups of odd order
-/

@[expose] public section

namespace Erdos1160

/-- A finite solvable group of odd order has a bounded family of homomorphisms
up to target conjugation when odd prime-power subgroups of the target have
bounded order. Each prime-index step contributes one Sylow-sized factor. -/
theorem exists_solvable_odd_hom_representatives
    (Q A : Type) [Group Q] [Finite Q] [Group.IsSolvable Q] [Group A] [Finite A]
    (hodd : Odd (Nat.card Q)) (B : ℕ)
    (hB : ∀ (p : ℕ) (S : Subgroup A), p.Prime → p ≠ 2 → IsPGroup p S → Nat.card S ≤ B) :
    ∃ I : Type, ∃ _ : Finite I, ∃ ψ : I → (Q →* A),
      Nat.card I ≤ B ^ (Nat.card Q).primeFactorsList.length ∧
        ∀ φ : Q →* A, ∃ i : I, ∃ u : A, (MulAut.conj u).toMonoidHom.comp φ = ψ i := by
  change HasConjugateHomRepresentatives Q A (B ^ (Nat.card Q).primeFactorsList.length)
  induction hn : Nat.card Q using Nat.strong_induction_on generalizing Q with
  | h n ih =>
    by_cases h1 : n = 1
    · have hQ : Nat.card Q = 1 := hn.trans h1
      let : Subsingleton Q := Finite.card_le_one_iff_subsingleton.mp hQ.le
      refine ⟨PUnit, inferInstance, fun _ => 1, by simp [h1], fun φ => ⟨PUnit.unit, 1, ?_⟩⟩
      ext x
      rw [Subsingleton.elim x 1]
      simp
    · let : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by
        have hpos : 0 < Nat.card Q := Nat.card_pos
        omega)
      obtain ⟨p, R, hp, hpodd, hRn, hidx, x, hx, hgen⟩ := exists_normal_prime_index_with_p_generator hodd
      let : R.Normal := hRn
      let : Fact p.Prime := ⟨hp⟩
      have hprod : Nat.card R * p = Nat.card Q := hidx ▸ R.card_mul_index
      have hRlt : Nat.card R < n := by
        simpa only [one_mul, mul_one, hprod, hn] using
          Nat.mul_lt_mul_of_pos_left hp.one_lt (Nat.card_pos (α := R))
      have hRodd : Odd (Nat.card R) := hodd.of_dvd_nat R.card_subgroup_dvd_card
      have hRcover := ih (Nat.card R) hRlt R hRodd rfl
      have hp2 : p ≠ 2 := by
        intro h
        rw [h] at hpodd
        exact hpodd.not_two_dvd_nat dvd_rfl
      have hsum := (Nat.perm_primeFactorsList_mul (Nat.card_pos (α := R)).ne' hp.ne_zero).length_eq
      rw [hprod, List.length_append, Nat.primeFactorsList_prime hp, List.length_singleton] at hsum
      rw [← hn, hsum, pow_succ]
      exact HasConjugateHomRepresentatives.extend_cyclic R (Subgroup.zpowers x) hx hgen
        hRcover (fun T => hB p T hp hp2 T.isPGroup')

end Erdos1160

/-- info: 'Erdos1160.exists_solvable_odd_hom_representatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_solvable_odd_hom_representatives
