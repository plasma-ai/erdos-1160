module

public import Erdos1160.SylowPermutationChiefRecurrence
import Erdos1160.SeedFourteenChiefRowBounds
import Erdos1160.Order4608CoreCount
import Erdos1160.Order7680Count

/-!
# Solvable groups of order 23040

The Sylow permutation module bounds the binary chief-factor action census.
The three rows use that bound successively at orders 5760, 11520 and 23040.
-/

public section

open Erdos1160.SeedThirteen Erdos1160.SeedFourteen.ChiefQuotients

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192

private theorem solvable_5760_sylow_le :
    gWith (fun G => Group.IsSolvable G) 5760 ≤ 85172079521330885640922 :=
  solvable_le_of_sylow_chief_edges
    [(2, 30420317935346906), (4, 442378266938), (8, 21055210), (16, 285194), (32, 201), (64, 10), (128, 2),
      (3, 37979840541296), (9, 83239908), (5, 12711350332128)] (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 3, 3, 5]
      (by decide) (by decide +kernel) (by decide +kernel))
    ⟨Or.inr quotient2880_le, Or.inr quotient1440_le, Or.inr quotient720_le, Or.inr quotient360_le,
      Or.inr quotient180_le, Or.inr quotient90_le, Or.inr quotient45_le, Or.inr quotient1920_le,
      Or.inr quotient640_le, Or.inr quotient1152_le, trivial⟩ (by decide +kernel)

private theorem solvable_11520_sylow_le :
    gWith (fun G => Group.IsSolvable G) 11520 ≤ 28884455592442096255665551023962 :=
  solvable_le_of_sylow_chief_edges
    [(2, 85172079521330885640922), (4, 30420317935346906), (8, 442378266938), (16, 21055210), (32, 285194),
      (64, 201), (128, 10), (256, 2), (3, 7014273153336432767), (9, 2809546419547),
      (5, 161834531424564049706)] (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5]
      (by decide) (by decide +kernel) (by decide +kernel))
    ⟨Or.inr solvable_5760_sylow_le, Or.inr quotient2880_le, Or.inr quotient1440_le, Or.inr quotient720_le,
      Or.inr quotient360_le, Or.inr quotient180_le, Or.inr quotient90_le, Or.inr quotient45_le,
      Or.inr quotient3840_le, Or.inr quotient1280_le, Or.inr quotient2304_le, trivial⟩ (by decide +kernel)

/-- At order 23040 the solvable classes contribute less than two to the power 141. -/
theorem solvable_23040_sylow_le :
    gWith (fun G => Group.IsSolvable G) 23040 ≤ 2261115580974048487478947541121551978054234 :=
  solvable_le_of_sylow_chief_edges
    [(2, 28884455592442096255665551023962), (4, 85172079521330885640922), (8, 30420317935346906),
      (16, 442378266938), (32, 21055210), (64, 285194), (128, 201), (256, 10), (512, 2),
      (3, 4541357581749242531151872), (9, 453911467444404224), (5, 35098644776886993734860800)] (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5]
      (by decide) (by decide +kernel) (by decide +kernel))
    ⟨Or.inr solvable_11520_sylow_le, Or.inr solvable_5760_sylow_le, Or.inr quotient2880_le,
      Or.inr quotient1440_le, Or.inr quotient720_le, Or.inr quotient360_le, Or.inr quotient180_le,
      Or.inr quotient90_le, Or.inr quotient45_le, Or.inr gWith_order7680_solvable_le,
      Or.inr quotient2560_le, Or.inr order4608_solvable_count_le, trivial⟩ (by decide +kernel)

end Erdos1160.SeedFifteen

/--
info: 'Erdos1160.SeedFifteen.solvable_23040_sylow_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFifteen.solvable_23040_sylow_le
