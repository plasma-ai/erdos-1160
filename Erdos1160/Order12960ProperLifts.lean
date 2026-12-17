module

public import Erdos1160.Order6480Automorphisms
public import Erdos1160.SeedFourteenSingleSocleLiftCount
import all Erdos1160.SeedFourteenSingleSocleLiftCount
import all Erdos1160.SeedThirteenPrimeSocleCost
import all Erdos1160.SeedFourteenProperCatalogue
import all Erdos1160.SeedFourteenTwoSocleRows
import all Erdos1160.SeedFourteenSmallSocleRows
import all Erdos1160.SeedFourteenAffineSocleRows
import Erdos1160.Order4320SimpleCount
import Erdos1160.Order6480SimpleCount

/-! # Proper simple socles at order 12960 -/

@[expose] public section

open Finset Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

attribute [local instance_reducible] extraDecidable
attribute [local instance] extraDecidable

private def properSocles12960 : Finset ℕ := {60, 120, 360, 480, 720, 1080, 1440, 1620, 2160, 3240, 6480}

private noncomputable def aut12960 (s : ℕ) := if s = 6480 then 557256278016 else catalogueAut s

private noncomputable def simple12960 (s : ℕ) :=
  if s = 6480 then 65601161591939568337526784 else catalogueCap s

private theorem proper_lifts_12960 :
    gWith (fun G => ¬ Group.IsSolvable G) 12960 ≤ gWith (fun G => IsSimpleGroup G) 12960 +
      singleSocleLiftCharge properSocles12960 12960 8 aut12960 simple12960 := by
  have hSingle : gWith (fun G => ¬ Group.IsSolvable G) 12960 ≤ gWith HasSimpleRadicalSocle 12960 := by
    apply Higman.gWith_le_of_order_cover
    intro G hG hns
    rcases terminal_cases hG (by decide) hns with h | h | ⟨_, hd, h1, _, _⟩
    · exact h
    · exact ((by decide : ¬ 10080 ∣ 12960) (hG ▸ mixed_order_dvd h)).elim
    · exact ((by decide : ¬ 3600 ∣ 12960) (h1.trans hd)).elim
  have hmem : ∀ s ∈ properSocles12960, s = 6480 ∨ s ∈ catalogueOrders := by decide +kernel
  have hclass : ∀ s ∈ socleFactoredDivisors 12960,
      s = 12960 ∨ s ∈ properSocles12960 ∨ s = 4320 ∨ extraExcluded s := by decide +kernel
  apply hSingle.trans
  apply single_radical_socle_lift_bound (by decide) properSocles12960 aut12960 simple12960 _ _ _
    (by decide +kernel)
  · intro H hi hns hd
    let : IsSimpleGroup H := hi
    rcases hclass _ (socleFactoredDivisors_eq 12960 ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩) with
      h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (false_of_simple_order4320 h).elim
    · exact (extraExcluded_false H hns h).elim
  · intro H hi hna hm
    let : IsSimpleGroup H := hi
    by_cases h : Nat.card H = 6480
    · have hns : ¬ Group.IsSolvable H := fun hs =>
        hna (isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr hs))
      rw [h, aut12960, ite_eq_left rfl]
      exact Order12960.card_automorphisms_of_simple_order6480 H h hns
    · rw [aut12960, ite_eq_right h]
      exact catalogueAut_le H hi hna ((hmem _ hm).resolve_left h)
  · intro s hs
    by_cases h : s = 6480
    · subst s
      rw [simple12960, ite_eq_left rfl]
      exact (Higman.gWith_le_of_order_cover (fun _ _ h => h.1)).trans gWith_order6480_simple_le
    · rw [simple12960, ite_eq_right h]
      exact catalogueCap_le ((hmem _ hs).resolve_left h)

theorem nonsolvable_order12960_le_simple_add :
    gWith (fun G => ¬ Group.IsSolvable G) 12960 ≤ gWith (fun G => IsSimpleGroup G) 12960 +
      5694972696705235316749532483314651 := by
  have h := proper_lifts_12960
  rwa [show singleSocleLiftCharge properSocles12960 12960 8 aut12960 simple12960 =
      5694972696705235316749532483314651 by decide +kernel] at h

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.nonsolvable_order12960_le_simple_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.nonsolvable_order12960_le_simple_add
