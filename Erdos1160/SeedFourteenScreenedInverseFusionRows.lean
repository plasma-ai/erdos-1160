module

public import Erdos1160.Definitions
public import Mathlib.GroupTheory.Subgroup.Simple
import all Erdos1160.SeedThirteenInverseFusionRows
import all Erdos1160.PrimeSylowNormalizerIncidence
import Erdos1160.CyclicSylowInverseFusion

@[expose] public section

namespace Erdos1160.SeedFourteen

private theorem screened_inverse_zero {n p k a s f : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hpk : p = 2 * k + 1)
    (hn : 2 < n) (h2 : 2 ∣ n) (he : n = p * a) (hna : ¬ p ∣ a)
    (ht : ∀ r ∈ a.divisors, primeSylowIncidenceConditions 3 n p r → n / r = 2 * p)
    (hc : SeedThirteen.edgeTest n p k s f) : gWith (fun G => IsSimpleGroup G) n = 0 := by
  have hempty : {G : FiniteGrp.{0} | Nat.card G = n ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG,hs⟩
    let : IsSimpleGroup G := hs
    let : Fact p.Prime := ⟨hp⟩
    let : Fintype G := Fintype.ofFinite G
    have hns : ¬ Group.IsSolvable G := by
      intro h
      let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h)
      have h := (Nat.dvd_prime (IsSimpleGroup.prime_card (α := G))).mp (hG ▸ h2)
      rw [hG] at h
      omega
    let P : Sylow p G := default
    obtain ⟨hP,hN,hr,hcond⟩ := actual_incidence_conditions 3 hn hG he hna hns P
    obtain ⟨x,hx,hcent,hfusion⟩ := exists_generator_with_inverse_sylow_fusion hns P hP
      (hN.trans (ht _ hr hcond))
    exact PairedPrime.false_of_power_fusion (SeedThirteen.obstructionOfTest (by omega) hc)
      hp2 hpk hG x hx hcent hfusion
  simp [gWith,hempty]

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem gWith_order11016_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 11016 = 0 :=
  screened_inverse_zero (p := 17) (k := 8) (a := 648) (s := 3) (f := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem gWith_order15200_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 15200 = 0 :=
  screened_inverse_zero (p := 19) (k := 9) (a := 800) (s := 0) (f := 10)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

end Erdos1160.SeedFourteen
