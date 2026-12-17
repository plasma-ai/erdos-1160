module

public import Erdos1160.OddSixtyThreeBinaryChief
public import Erdos1160.SeedFourteenChiefRowBounds

@[expose] public section
open Erdos1160.SeedThirteen Erdos1160.SeedFourteen
namespace Erdos1160.SeedFifteen.Order32256

set_option maxRecDepth 4096

theorem solvable1008_le : gWith (fun G => Group.IsSolvable G) 1008 ≤ 16755582 :=
  solvable_le_of_sylow_chief_edges [(2, 70598), (4, 1800), (8, 34), (16, 18), (3, 93864), (9, 70), (7, 3112)] (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 3, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨Or.inr ChiefQuotients.quotient504_le, Or.inr ChiefQuotients.quotient252_le, Or.inr ChiefQuotients.quotient126_le, Or.inr ChiefQuotients.quotient63_le, Or.inr ChiefQuotients.quotient336_le, Or.inr ChiefQuotients.quotient112_le, Or.inr ChiefQuotients.quotient144_le, trivial⟩ (by decide +kernel)

theorem solvable2016_le : gWith (fun G => Group.IsSolvable G) 2016 ≤ 58050339822 :=
  solvable_le_of_sylow_chief_edges [(2, 16755582), (4, 70598), (8, 1800), (16, 34), (32, 18), (3, 233897440), (9, 297), (7, 564702)] (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 3, 3, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨Or.inr solvable1008_le, Or.inr ChiefQuotients.quotient504_le, Or.inr ChiefQuotients.quotient252_le, Or.inr ChiefQuotients.quotient126_le, Or.inr ChiefQuotients.quotient63_le, Or.inr ChiefQuotients.quotient672_le, Or.inr ChiefQuotients.quotient224_le, Or.inr ChiefQuotients.quotient288_le, trivial⟩ (by decide +kernel)

theorem solvable4032_le : gWith (fun G => Group.IsSolvable G) 4032 ≤ 3010238503424046 := by
  apply solvable_le_binary_chief_of_odd_sixty_three (a := 6) (by decide) (by decide)
    ![58050339822, 16755582, 70598, 1800, 34, 18]
  · intro i
    fin_cases i
    · exact solvable2016_le
    · exact solvable1008_le
    · exact ChiefQuotients.quotient504_le
    · exact ChiefQuotients.quotient252_le
    · exact ChiefQuotients.quotient126_le
    · exact ChiefQuotients.quotient63_le
  · decide +kernel

theorem solvable8064_le : gWith (fun G => Group.IsSolvable G) 8064 ≤ 10240919115364845886446 := by
  apply solvable_le_binary_chief_of_odd_sixty_three (a := 7) (by decide) (by decide)
    ![3010238503424046, 58050339822, 16755582, 70598, 1800, 34, 18]
  · intro i
    fin_cases i
    · exact solvable4032_le
    · exact solvable2016_le
    · exact solvable1008_le
    · exact ChiefQuotients.quotient504_le
    · exact ChiefQuotients.quotient252_le
    · exact ChiefQuotients.quotient126_le
    · exact ChiefQuotients.quotient63_le
  · decide +kernel

theorem solvable16128_le : gWith (fun G => Group.IsSolvable G) 16128 ≤ 3583222112729597725884926931822 := by
  apply solvable_le_binary_chief_of_odd_sixty_three (a := 8) (by decide) (by decide)
    ![10240919115364845886446, 3010238503424046, 58050339822, 16755582, 70598, 1800, 34, 18]
  · intro i
    fin_cases i
    · exact solvable8064_le
    · exact solvable4032_le
    · exact solvable2016_le
    · exact solvable1008_le
    · exact ChiefQuotients.quotient504_le
    · exact ChiefQuotients.quotient252_le
    · exact ChiefQuotients.quotient126_le
    · exact ChiefQuotients.quotient63_le
  · decide +kernel

theorem solvable32256_le : gWith (fun G => Group.IsSolvable G) 32256 ≤ 292728865294469525611418931954740141515374 := by
  apply solvable_le_binary_chief_of_odd_sixty_three (a := 9) (by decide) (by decide)
    ![3583222112729597725884926931822, 10240919115364845886446, 3010238503424046, 58050339822, 16755582, 70598, 1800, 34, 18]
  · intro i
    fin_cases i
    · exact solvable16128_le
    · exact solvable8064_le
    · exact solvable4032_le
    · exact solvable2016_le
    · exact solvable1008_le
    · exact ChiefQuotients.quotient504_le
    · exact ChiefQuotients.quotient252_le
    · exact ChiefQuotients.quotient126_le
    · exact ChiefQuotients.quotient63_le
  · decide +kernel

end Erdos1160.SeedFifteen.Order32256

namespace Erdos1160

theorem gWith_order32256_solvable_le : gWith (fun G => Group.IsSolvable G) 32256 ≤ 2^138 :=
  SeedFifteen.Order32256.solvable32256_le.trans (by decide +kernel)

end Erdos1160
