module

public import Erdos1160.NormalPrimeTail

/-!
# Separate the normal prime Sylow contribution

At each order the groups whose odd part is prime and whose Sylow subgroup
at that prime is normal form an isomorphism-invariant family. Its count
and that of its complement can be estimated separately.
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- At order `n`, the normal prime Sylow family and its complement partition the classes. -/
theorem g_eq_normal_odd_prime_add_other (n : ℕ) :
    g n = gWith (fun G => (oddPart n).Prime ∧ HasNormalPrime (oddPart n) G) n +
      gWith (fun G => ¬ ((oddPart n).Prime ∧ HasNormalPrime (oddPart n) G)) n := by
  apply g_eq_gWith_add_gWith
  rintro G H ⟨e⟩ ⟨hp, N, hN, hcard⟩
  refine ⟨hp, N.map e.toMonoidHom, hN.map e.toMonoidHom e.surjective, ?_⟩
  exact (Nat.card_congr (e.subgroupMap N).symm.toEquiv).trans hcard

/-- Each of the two families can use half the large odd-part budget. -/
theorem largeOddPartBound_of_normal_odd_prime_and_other {M : ℕ}
    (hnormal : ∀ m, M ≤ m →
      8 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n,
        gWith (fun G => (oddPart n).Prime ∧ HasNormalPrime (oddPart n) G) n) ≤ g (2 ^ m))
    (hother : ∀ m, M ≤ m →
      8 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n,
        gWith (fun G => ¬ ((oddPart n).Prime ∧ HasNormalPrime (oddPart n) G)) n) ≤ g (2 ^ m)) :
    LargeOddPartBound M := by
  intro m hm
  have hsplit :
      (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n, g n) =
        (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n,
          gWith (fun G => (oddPart n).Prime ∧ HasNormalPrime (oddPart n) G) n) +
        (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n,
          gWith (fun G => ¬ ((oddPart n).Prime ∧ HasNormalPrime (oddPart n) G)) n) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun n _ => g_eq_normal_odd_prime_add_other n
  rw [hsplit]
  have hp := hnormal m hm
  have hq := hother m hm
  omega

/-- info: 'Erdos1160.g_eq_normal_odd_prime_add_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_eq_normal_odd_prime_add_other

/-- info: 'Erdos1160.largeOddPartBound_of_normal_odd_prime_and_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms largeOddPartBound_of_normal_odd_prime_and_other

end Erdos1160
