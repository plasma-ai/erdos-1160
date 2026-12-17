module

public import Erdos1160.SmallDegree

/-!
# Excluding the simple orders 17600 and 21840

The Sylow subgroups of orders eleven and thirteen are self-centralizing.
Their rows force degrees five and three, respectively. The remaining
degrees cannot account for the other 24 or 8 dimensions in the
endomorphism representation.
-/

@[expose] public section

open Finset Erdos1160.CharacterRows

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem simple_count_zero_of_false {n : ℕ} (hn : 2 < n) (heven : 2 ∣ n)
    (hf : ∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G],
      Nat.card G = n → ¬ Group.IsSolvable G → False) :
    gWith (fun G => IsSimpleGroup G) n = 0 := by
  classical
  change (classesWith (fun G => IsSimpleGroup G) n).ncard = 0
  rw [Set.ncard_eq_zero (classesWith_finite _ _)]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨G, ⟨hG, hi⟩, rfl⟩
  let : IsSimpleGroup G := hi
  let : Fintype G := Fintype.ofFinite G
  apply hf G hG
  intro h
  let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h)
  have hp := IsSimpleGroup.prime_card (α := G)
  rw [hG] at hp
  have := (Nat.dvd_prime hp).mp heven
  omega

private theorem eleven_self : ForcesSelf 17600 11 1600 5 := by decide +kernel
private theorem thirteen_self : ForcesSelf 21840 13 1680 3 := by decide +kernel
private theorem no_five : forbidsSmall 17600 11 5 2 5 11 5 := by decide +kernel
private theorem no_three : forbidsSmall 21840 13 3 4 3 3 3 := by decide +kernel

theorem simple_17600_eq_zero : gWith (fun G => IsSimpleGroup G) 17600 = 0 := by
  apply simple_count_zero_of_false (by decide) (by decide)
  intro G _ _ _ hG hns
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact small_degree_obstruction hG hns (by decide) (by decide) rfl (by decide)
    eleven_self (by decide) rfl (by decide) (by decide) no_five (by intro x y; omega)

theorem simple_21840_eq_zero : gWith (fun G => IsSimpleGroup G) 21840 = 0 := by
  apply simple_count_zero_of_false (by decide) (by decide)
  intro G _ _ _ hG hns
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact small_degree_obstruction hG hns (by decide) (by decide) rfl (by decide)
    thirteen_self (by decide) rfl (by decide) (by decide) no_three (by intro x y; omega)

end Erdos1160.SeedFifteen
