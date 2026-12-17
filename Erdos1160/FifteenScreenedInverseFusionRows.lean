module

public import Erdos1160.SeedThirteenInverseFusionRows
import all Erdos1160.SeedFourteenExcludedSylowRows
import all Erdos1160.SeedThirteenInverseFusionRows
import all Erdos1160.PrimeSylowNormalizerIncidence
import Erdos1160.CyclicSylowInverseFusion

/-! # Two inverse-fusion exclusions using Sylow incidence tests -/

public section

open Erdos1160.SeedThirteen
namespace Erdos1160.SeedFifteen

private theorem screened_inverse_nonsolvable_zero {n p k a source fiber cutoff : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hpk : p = 2 * k + 1)
    (hn : 2 < n) (he : n = p * a) (hna : ¬ p ∣ a)
    (ht : ∀ r ∈ socleFactoredDivisors a, primeSylowIncidenceConditions cutoff n p r → n / r = 2 * p)
    (hc : SeedThirteen.edgeTest n p k source fiber)
    (hproper : ∀ m ∈ socleFactoredDivisors n, m ≠ n → SeedFourteen.excludedProper m) :
    gWith (fun G => ¬ Group.IsSolvable G) n = 0 := by
  apply SeedFourteen.zero_of_divisor_test (by omega) hproper
  intro G hi hG hns
  let : IsSimpleGroup G := hi
  let : Fact p.Prime := ⟨hp⟩
  let : Fintype G := Fintype.ofFinite G
  let P : Sylow p G := default
  obtain ⟨hP, hN, hr, hcond⟩ := actual_incidence_conditions cutoff hn hG he hna hns P
  obtain ⟨x, hx, hcent, hfusion⟩ := exists_generator_with_inverse_sylow_fusion hns P hP
    (hN.trans (ht _ (socleFactoredDivisors_eq _ ▸ hr) hcond))
  exact PairedPrime.false_of_power_fusion (SeedThirteen.obstructionOfTest (by omega) hc)
    hp2 hpk hG x hx hcent hfusion

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem inverseFusion_zero_17556 : gWith (fun G => ¬ Group.IsSolvable G) 17556 = 0 :=
  screened_inverse_nonsolvable_zero (n := 17556) (p := 7) (k := 3) (a := 2508) (source := 3) (fiber := 2) (cutoff := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem inverseFusion_zero_26496 : gWith (fun G => ¬ Group.IsSolvable G) 26496 = 0 :=
  screened_inverse_nonsolvable_zero (n := 26496) (p := 23) (k := 11) (a := 1152) (source := 3) (fiber := 10) (cutoff := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Erdos1160.SeedFifteen
