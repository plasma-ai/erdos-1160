module

public import Erdos1160.PrimeSquareSylowLocalIndices

public section

namespace Erdos1160

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Two distinct Sylow sevens in a proper centralizer would give at least 36 such
subgroups there. Trivial intersections would force the ambient count to be one. -/
theorem false_of_order15876_simple {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hg : Nat.card G = 15876) : False := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hs : ¬ Group.IsSolvable G := by
    intro hsolv
    let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr hsolv)
    have hp : (Nat.card G).Prime := IsSimpleGroup.prime_card
    have h := (Nat.dvd_prime hp).mp (show 2 ∣ Nat.card G by rw [hg]; decide)
    omega
  exact false_of_prime_square_local_indices (p := 7) (m := 324) (k := 13) (b := 1764)
    hg (by decide) hs (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem gWith_order15876_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 15876 = 0 := by
  have he : classesWith (fun G => IsSimpleGroup G) 15876 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨G, ⟨hg, hi⟩, _⟩
    let : IsSimpleGroup G := hi
    exact false_of_order15876_simple hg
  simp [gWith, he]

end Erdos1160

/-- info: 'Erdos1160.gWith_order15876_simple_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order15876_simple_eq_zero
