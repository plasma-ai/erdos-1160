module

public import Erdos1160.Order6600SimpleObstruction
public import Erdos1160.SeedFourteenTwoSocleCatalogue
import all Erdos1160.SeedFourteenSmallSylowActionCaps
import all Erdos1160.SeedFourteenTwoSocleRows
import all Erdos1160.SeedFourteenFourSimpleFactors
import all Erdos1160.SeedFourteenProperCatalogue
import all Erdos1160.SeedFourteenSingleSocleLiftCount
import all Erdos1160.SeedFourteenSmallSocleRows
import all Erdos1160.SeedFourteenAffineSocleRows

public section

open Finset Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

attribute [local instance_reducible] extraDecidable
attribute [local instance] extraDecidable

theorem nonsolvable_catalogue_13200 :
    gWith (fun G => ¬ Group.IsSolvable G) 13200 ≤ gWith (fun G => IsSimpleGroup G) 13200 + 669791922064496 := by
  let S : Finset ℕ := {60,660,1320}
  have hsingle : gWith (fun G => ¬ Group.IsSolvable G) 13200 ≤ gWith HasSimpleRadicalSocle 13200 := by
    apply Higman.gWith_le_of_order_cover
    intro G hG hns
    rcases terminal_cases hG (by decide) hns with h | h | ⟨_,hd,h1,_,_⟩
    · exact h
    · exact (show ¬10080 ∣ 13200 by decide) (hG ▸ mixed_order_dvd h) |>.elim
    · exact (show ¬3600 ∣ 13200 by decide) (h1.trans hd) |>.elim
  have hs : S ⊆ catalogueOrders ∪ extraOrders := by decide +kernel
  have h := single_radical_socle_lift_bound (n := 13200) (fuel := 8) (by decide) S markedAut markedCap
    (fun H hi hns hd => by
      let : IsSimpleGroup H := hi
      have ht : ∀ s ∈ socleFactoredDivisors 13200, s = 13200 ∨ s ∈ S ∨ extraExcluded s ∨ s = 6600 := by decide +kernel
      rcases ht _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hd,by decide⟩) with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (extraExcluded_false H hns h).elim
      · exact (false_of_simple_order6600 H h).elim)
    (fun H hi hn h => markedAut_sound H hi hn (hs h)) (fun _ h => markedCap_sound (hs h))
    (by decide +kernel)
  rw [show singleSocleLiftCharge S 13200 8 markedAut markedCap = 669791922064496 by decide +kernel] at h
  exact hsingle.trans h

end Erdos1160.SeedFourteen
