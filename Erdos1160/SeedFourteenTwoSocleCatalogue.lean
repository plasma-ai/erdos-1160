module

public import Erdos1160.SeedFourteenFourSimpleFactors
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

private theorem single_socle_marked_cost {n fuel : ℕ} (hn : 0 < n) (S : Finset ℕ)
    (hs : S ⊆ catalogueOrders ∪ extraOrders)
    (hc : ∀ m ∈ socleFactoredDivisors n, m = n ∨ m ∈ S ∨ extraExcluded m)
    (hf : ∀ s ∈ S, n ≤ 2 ^ fuel * s) :
    gWith HasSimpleRadicalSocle n ≤ gWith (fun G => IsSimpleGroup G) n +
      singleSocleLiftCharge S n fuel markedAut markedCap := by
  apply single_radical_socle_lift_bound hn S markedAut markedCap _
    (fun H hi hna h => markedAut_sound H hi hna (hs h)) (fun _ h => markedCap_sound (hs h)) hf
  intro H hi hns hd
  let : IsSimpleGroup H := hi
  exact (hc _ (socleFactoredDivisors_eq n ▸ Nat.mem_divisors.mpr ⟨hd,hn.ne'⟩)).imp_right
    fun hh => hh.resolve_right (extraExcluded_false H hns)

theorem nonsolvable_two_socle_catalogue_10080 :
    gWith (fun G => ¬ Group.IsSolvable G) 10080 ≤ gWith (fun G => IsSimpleGroup G) 10080 +
      325500362385942085913996992222189 := by
  let S : Finset ℕ := {60,168,336,360,504,720,1008,1680,2016,2520,3360,5040}
  have h := single_socle_marked_cost (fuel := 8) (by decide : 0 < 10080) S
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hcost : singleSocleLiftCharge S 10080 8 markedAut markedCap = 325500362385942085913996992219389 := by decide +kernel
  rw [hcost] at h
  exact (nonsolvable_order10080_le_single_socle).trans ((Nat.add_le_add_right h _).trans_eq (Nat.add_assoc _ _ _))

theorem nonsolvable_two_socle_catalogue_10800 :
    gWith (fun G => ¬ Group.IsSolvable G) 10800 ≤ gWith (fun G => IsSimpleGroup G) 10800 +
      45949739384615572891498137473473417 := by
  let S : Finset ℕ := {60,360,720,1080,2160,5400}
  have h := single_socle_marked_cost (fuel := 8) (by decide : 0 < 10800) S
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hcost : singleSocleLiftCharge S 10800 8 markedAut markedCap = 45949739384615572891498137473472985 := by decide +kernel
  rw [hcost] at h
  exact (nonsolvable_order10800_le_single_socle).trans ((Nat.add_le_add_right h _).trans_eq (Nat.add_assoc _ _ _))

theorem nonsolvable_two_socle_catalogue_14400 :
    gWith (fun G => ¬ Group.IsSolvable G) 14400 ≤ gWith (fun G => IsSimpleGroup G) 14400 +
      47065722353030281738691137064251 := by
  let S : Finset ℕ := {60,360,720,4800,7200}
  have h := single_socle_marked_cost (fuel := 8) (by decide : 0 < 14400) S
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hcost : singleSocleLiftCharge S 14400 8 markedAut markedCap = 47065722353030281738687328374011 := by decide +kernel
  rw [hcost] at h
  exact (nonsolvable_order14400_le_single_socle).trans ((Nat.add_le_add_right h _).trans_eq (Nat.add_assoc _ _ _))

end Erdos1160.SeedFourteen
