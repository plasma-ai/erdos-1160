module

public import Erdos1160.Order14112LineExclusion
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

theorem nonsolvable_catalogue_14112 :
    gWith (fun G => ¬ Group.IsSolvable G) 14112 ≤ 279345220324268008 := by
  let S : Finset ℕ := {168,336,504,1008,2016}
  have hsingle : gWith (fun G => ¬ Group.IsSolvable G) 14112 ≤ gWith HasSimpleRadicalSocle 14112 := by
    apply Higman.gWith_le_of_order_cover
    intro G hG hns
    rcases terminal_cases hG (by decide) hns with h | h | ⟨_,hd,h1,_,_⟩
    · exact h
    · exact (show ¬10080 ∣ 14112 by decide) (hG ▸ mixed_order_dvd h) |>.elim
    · exact (show ¬3600 ∣ 14112 by decide) (h1.trans hd) |>.elim
  have hs : S ⊆ catalogueOrders ∪ extraOrders := by decide +kernel
  have h := single_radical_socle_lift_bound (n := 14112) (fuel := 7) (by decide) S markedAut markedCap
    (fun H hi hns hd => by
      let : IsSimpleGroup H := hi
      have ht : ∀ s ∈ socleFactoredDivisors 14112, s = 14112 ∨ s ∈ S ∨ extraExcluded s ∨ s = 7056 := by decide +kernel
      rcases ht _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hd,by decide⟩) with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (extraExcluded_false H hns h).elim
      · exact (false_of_order7056_simple h hns).elim)
    (fun H hi hn h => markedAut_sound H hi hn (hs h)) (fun _ h => markedCap_sound (hs h))
    (by decide +kernel)
  have he : classesWith (fun G => IsSimpleGroup G) 14112 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨G,⟨hG,hi⟩,rfl⟩
    let : IsSimpleGroup G := hi
    exact false_of_order14112_simple hG
      (nonsolvable_of_simple_composite_even G (hG ▸ (by decide)) (hG ▸ (by decide)))
  have hz : gWith (fun G => IsSimpleGroup G) 14112 = 0 := by
    change (classesWith _ _).ncard = 0
    rw [he,Set.ncard_empty]
  rw [hz,zero_add,show singleSocleLiftCharge S 14112 7 markedAut markedCap = 279345220324268008 by decide +kernel] at h
  exact hsingle.trans h

end Erdos1160.SeedFourteen
