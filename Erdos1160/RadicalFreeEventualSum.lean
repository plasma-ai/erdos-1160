module

public import Erdos1160.ConditionalEventualSum
public import Erdos1160.AllGroupPrescribedSylow

/-! # The eventual sum from the radical-free quotient census -/

public section

set_option autoImplicit false

open Filter Finset

namespace Erdos1160

/-- The radical-free census supplies the prescribed-Sylow estimate with
quadratic coefficient 14. -/
theorem nonsolvablePrescribedSylowBound_of_radical_free_census
    (hcensus : RadicalFreeGroupCountBound) : NonsolvablePrescribedSylowBound := by
  refine ⟨14, fun n r hn hsize => ?_⟩
  have hsub : classesWith (fun G => ¬ Group.IsSolvable G) n ⊆
      cls '' {G : FiniteGrp.{0} | Nat.card G = n} :=
    Set.image_mono fun _ h => h.1
  exact (Set.ncard_le_ncard hsub (classes_finite n)).trans
    (g_le_mul_sylow_profiles_of_radical_free_census hcensus hn hsize)

/-- The radical-free quotient count suffices for the eventual sum in Erdős
Problem 1160. -/
theorem erdos_1160_variants_sum_of_radical_free_census
    (hcensus : RadicalFreeGroupCountBound) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n ≤ g (2 ^ m) :=
  erdos_1160_variants_sum_of_nonsolvablePrescribedSylowBound
    (nonsolvablePrescribedSylowBound_of_radical_free_census hcensus)

end Erdos1160

/-- info: 'Erdos1160.erdos_1160_variants_sum_of_radical_free_census' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_variants_sum_of_radical_free_census
