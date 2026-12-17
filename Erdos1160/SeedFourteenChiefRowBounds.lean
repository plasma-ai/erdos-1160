module

public import Erdos1160.SeedFourteenChiefQuotients

public section

open Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen.ChiefQuotients

set_option maxRecDepth 4096

theorem quotient504_le : gWith (fun G => Group.IsSolvable G) 504 ≤ 70598 :=
  solvable_le_of_chief_edges [(2, 1800), (4, 34), (8, 18), (3, 1400), (9, 13), (7, 50)] (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨Or.inr quotient252_le, Or.inr quotient126_le, Or.inr quotient63_le, Or.inr quotient168_le,
      Or.inr quotient56_le, Or.inr quotient72_le, trivial⟩ (by decide +kernel)

theorem quotient720_le : gWith (fun G => Group.IsSolvable G) 720 ≤ 21055210 :=
  solvable_le_of_chief_edges [(2, 285194), (4, 201), (8, 10), (16, 2), (3, 577), (9, 52), (5, 3112)] (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 3, 5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨Or.inr quotient360_le, Or.inr quotient180_le, Or.inr quotient90_le, Or.inr quotient45_le,
      Or.inr quotient240_le, Or.inr quotient80_le, Or.inr quotient144_le, trivial⟩ (by decide +kernel)

theorem quotient1008_le : gWith (fun G => Group.IsSolvable G) 1008 ≤ 38545518 :=
  solvable_le_of_chief_edges [(2, 70598), (4, 1800), (8, 34), (16, 18), (3, 93864), (9, 70), (7, 3112)] (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 3, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨Or.inr quotient504_le, Or.inr quotient252_le, Or.inr quotient126_le, Or.inr quotient63_le,
      Or.inr quotient336_le, Or.inr quotient112_le, Or.inr quotient144_le, trivial⟩ (by decide +kernel)

theorem quotient1440_le : gWith (fun G => Group.IsSolvable G) 1440 ≤ 442378266938 :=
  solvable_le_of_chief_edges [(2, 21055210), (4, 285194), (8, 201), (16, 10), (32, 2), (3, 1047827), (9, 1894), (5, 564702)] (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 3, 3, 5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨Or.inr quotient720_le, Or.inr quotient360_le, Or.inr quotient180_le, Or.inr quotient90_le,
      Or.inr quotient45_le, Or.inr quotient480_le, Or.inr quotient160_le, Or.inr quotient288_le,
      trivial⟩ (by decide +kernel)

theorem quotient2016_le : gWith (fun G => Group.IsSolvable G) 2016 ≤ 208061159886 :=
  solvable_le_of_chief_edges [(2, 38545518), (4, 70598), (8, 1800), (16, 34), (32, 18), (3, 233897440), (9, 297), (7, 564702)] (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 3, 3, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨Or.inr quotient1008_le, Or.inr quotient504_le, Or.inr quotient252_le, Or.inr quotient126_le,
      Or.inr quotient63_le, Or.inr quotient672_le, Or.inr quotient224_le, Or.inr quotient288_le,
      trivial⟩ (by decide +kernel)

theorem quotient2816_le : gWith (fun G => Group.IsSolvable G) 2816 ≤ 113706793713215045789779234048 :=
  solvable_le_of_chief_edges [(2, 423590815489050169611), (4, 0), (8, 0), (16, 0), (32, 0), (64, 0), (128, 0), (256, 0), (11, 1966301197)] (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨Or.inr quotient1408_le, Or.inl (by decide +kernel), Or.inl (by decide +kernel),
      Or.inl (by decide +kernel), Or.inl (by decide +kernel), Or.inl (by decide +kernel),
      Or.inl (by decide +kernel), Or.inl (by decide +kernel), Or.inr quotient256_le, trivial⟩ (by decide +kernel)

theorem quotient2880_le : gWith (fun G => Group.IsSolvable G) 2880 ≤ 30420317935346906 :=
  solvable_le_of_chief_edges [(2, 442378266938), (4, 21055210), (8, 285194), (16, 201), (32, 10), (64, 2), (3, 3052624128), (9, 83288), (5, 1415015256)] (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 3, 3, 5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨Or.inr quotient1440_le, Or.inr quotient720_le, Or.inr quotient360_le, Or.inr quotient180_le,
      Or.inr quotient90_le, Or.inr quotient45_le, Or.inr quotient960_le, Or.inr quotient320_le,
      Or.inr quotient576_le, trivial⟩ (by decide +kernel)

theorem quotient3968_le : gWith (fun G => Group.IsSolvable G) 3968 ≤ 148032551199 :=
  solvable_le_of_chief_edges [(2, 70488), (4, 0), (8, 0), (16, 0), (32, 49), (64, 3), (128, 1), (31, 73365)] (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨Or.inr quotient1984_le, Or.inl (by decide +kernel), Or.inl (by decide +kernel),
      Or.inl (by decide +kernel), Or.inr quotient124_le, Or.inr quotient62_le, Or.inr quotient31_le,
      Or.inr quotient128_le, trivial⟩ (by decide +kernel)

theorem quotient4032_le : gWith (fun G => Group.IsSolvable G) 4032 ≤ 51278940495808494 :=
  solvable_le_of_chief_edges [(2, 208061159886), (4, 38545518), (8, 70598), (16, 1800), (32, 34), (64, 18), (3, 19321873413612), (9, 77964), (7, 1415015256)] (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 3, 3, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨Or.inr quotient2016_le, Or.inr quotient1008_le, Or.inr quotient504_le, Or.inr quotient252_le,
      Or.inr quotient126_le, Or.inr quotient63_le, Or.inr quotient1344_le, Or.inr quotient448_le,
      Or.inr quotient576_le, trivial⟩ (by decide +kernel)

theorem quotient5760_le : gWith (fun G => Group.IsSolvable G) 5760 ≤ 747812407233508902253402 :=
  solvable_le_of_chief_edges [(2, 30420317935346906), (4, 442378266938), (8, 21055210), (16, 285194), (32, 201), (64, 10), (128, 2), (3, 37979840541296), (9, 83239908), (5, 12711350332128)] (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 3, 3, 5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨Or.inr quotient2880_le, Or.inr quotient1440_le, Or.inr quotient720_le, Or.inr quotient360_le,
      Or.inr quotient180_le, Or.inr quotient90_le, Or.inr quotient45_le, Or.inr quotient1920_le,
      Or.inr quotient640_le, Or.inr quotient1152_le, trivial⟩ (by decide +kernel)

theorem quotient7936_le : gWith (fun G => Group.IsSolvable G) 7936 ≤ 39737566947001264671 :=
  solvable_le_of_chief_edges [(2, 148032551199), (4, 0), (8, 0), (16, 0), (32, 1431), (64, 49), (128, 3), (256, 1), (31, 1966301197)] (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨Or.inr quotient3968_le, Or.inl (by decide +kernel), Or.inl (by decide +kernel),
      Or.inl (by decide +kernel), Or.inr quotient248_le, Or.inr quotient124_le, Or.inr quotient62_le,
      Or.inr quotient31_le, Or.inr quotient256_le, trivial⟩ (by decide +kernel)

theorem quotient8064_le : gWith (fun G => Group.IsSolvable G) 8064 ≤ 582795128458395033407726 :=
  solvable_le_of_chief_edges [(2, 51278940495808494), (4, 208061159886), (8, 38545518), (16, 70598), (32, 1800), (64, 34), (128, 18), (3, 64664738052206876735), (9, 826518130), (7, 12711350332128)] (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 3, 3, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨Or.inr quotient4032_le, Or.inr quotient2016_le, Or.inr quotient1008_le, Or.inr quotient504_le,
      Or.inr quotient252_le, Or.inr quotient126_le, Or.inr quotient63_le, Or.inr quotient2688_le,
      Or.inr quotient896_le, Or.inr quotient1152_le, trivial⟩ (by decide +kernel)

theorem quotient8704_le : gWith (fun G => Group.IsSolvable G) 8704 ≤ 36888774811344529548817 :=
  solvable_le_of_chief_edges [(2, 536800226781), (4, 0), (8, 0), (16, 0), (32, 0), (64, 0), (128, 0), (256, 3), (512, 1), (17, 281474976710656)] (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 2, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨Or.inr quotient4352_le, Or.inl (by decide +kernel), Or.inl (by decide +kernel),
      Or.inl (by decide +kernel), Or.inl (by decide +kernel), Or.inl (by decide +kernel),
      Or.inl (by decide +kernel), Or.inr quotient34_le, Or.inr quotient17_le, Or.inr quotient512_le,
      trivial⟩ (by decide +kernel)

theorem quotient8748_le : gWith (fun G => Group.IsSolvable G) 8748 ≤ 10784788378234009746090144877 :=
  solvable_le_of_chief_edges [(2, 805693732956229019850793), (4, 386732176451115705), (3, 254169340067070650), (9, 741329133), (27, 187311), (81, 99), (243, 50), (729, 7), (2187, 2)] (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 3, 3, 3, 3, 3] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨Or.inr quotient4374_le, Or.inr quotient2187_le, Or.inr quotient2916_le, Or.inr quotient972_le,
      Or.inr quotient324_le, Or.inr quotient108_le, Or.inr quotient36_le, Or.inr quotient12_le,
      Or.inr quotient4_le, trivial⟩ (by decide +kernel)

theorem quotient8960_le : gWith (fun G => Group.IsSolvable G) 8960 ≤ 228502416401488254902197544912559 :=
  solvable_le_of_chief_edges [(2, 851237834954680902902948), (4, 0), (8, 278400), (16, 8064), (32, 2850), (64, 160), (128, 4), (256, 5), (5, 5040746655093), (7, 2809546419547)] (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 5, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨Or.inr quotient4480_le, Or.inl (by decide +kernel), Or.inr quotient1120_le,
      Or.inr quotient560_le, Or.inr quotient280_le, Or.inr quotient140_le, Or.inr quotient70_le,
      Or.inr quotient35_le, Or.inr quotient1792_le, Or.inr quotient1280_le, trivial⟩ (by decide +kernel)

theorem quotient11520_le : gWith (fun G => Group.IsSolvable G) 11520 ≤ 586076900954549342831375570337882 :=
  solvable_le_of_chief_edges [(2, 747812407233508902253402), (4, 30420317935346906), (8, 442378266938), (16, 21055210), (32, 285194), (64, 201), (128, 10), (256, 2), (3, 7014273153336432767), (9, 2809546419547), (5, 161834531424564049706)] (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨Or.inr quotient5760_le, Or.inr quotient2880_le, Or.inr quotient1440_le, Or.inr quotient720_le,
      Or.inr quotient360_le, Or.inr quotient180_le, Or.inr quotient90_le, Or.inr quotient45_le,
      Or.inr quotient3840_le, Or.inr quotient1280_le, Or.inr quotient2304_le, trivial⟩ (by decide +kernel)

theorem quotient12544_le : gWith (fun G => Group.IsSolvable G) 12544 ≤ 1362570463345801441247380454616407 :=
  solvable_le_of_chief_edges [(2, 5075970430004322927088274), (4, 0), (8, 476711488), (16, 29388352), (32, 76266), (64, 712), (128, 346), (256, 7), (7, 5040746655093), (49, 1966301197)] (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 7, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨Or.inr quotient6272_le, Or.inl (by decide +kernel), Or.inr quotient1568_le,
      Or.inr quotient784_le, Or.inr quotient392_le, Or.inr quotient196_le, Or.inr quotient98_le,
      Or.inr quotient49_le, Or.inr quotient1792_le, Or.inr quotient256_le, trivial⟩ (by decide +kernel)

theorem quotient12800_le : gWith (fun G => Group.IsSolvable G) 12800 ≤ 93005942851545027913111451765635709 :=
  solvable_le_of_chief_edges [(2, 1353414303767014025358642), (4, 0), (8, 0), (16, 21781184), (32, 124160), (64, 768), (128, 16), (256, 5), (512, 5), (5, 453911467444404224), (25, 281474976710656)] (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨Or.inr quotient6400_le, Or.inl (by decide +kernel), Or.inl (by decide +kernel),
      Or.inr quotient800_le, Or.inr quotient400_le, Or.inr quotient200_le, Or.inr quotient100_le,
      Or.inr quotient50_le, Or.inr quotient25_le, Or.inr quotient2560_le, Or.inr quotient512_le,
      trivial⟩ (by decide +kernel)

theorem quotient14080_le : gWith (fun G => Group.IsSolvable G) 14080 ≤ 933642485777207869473936214973040 :=
  solvable_le_of_chief_edges [(2, 2285257557752932184478832), (4, 0), (8, 0), (16, 90887056), (32, 1600), (64, 2840), (128, 112), (256, 16), (5, 113706793713215045789779234048), (11, 2809546419547)] (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 5, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨Or.inr quotient7040_le, Or.inl (by decide +kernel), Or.inl (by decide +kernel),
      Or.inr quotient880_le, Or.inr quotient440_le, Or.inr quotient220_le, Or.inr quotient110_le,
      Or.inr quotient55_le, Or.inr quotient2816_le, Or.inr quotient1280_le, trivial⟩ (by decide +kernel)

theorem quotient15872_le : gWith (fun G => Group.IsSolvable G) 15872 ≤ 2730745102397683645501222730271 :=
  solvable_le_of_chief_edges [(2, 39737566947001264671), (4, 0), (8, 0), (16, 0), (32, 528319), (64, 1431), (128, 49), (256, 3), (512, 1), (31, 281474976710656)] (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 2, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨Or.inr quotient7936_le, Or.inl (by decide +kernel), Or.inl (by decide +kernel),
      Or.inl (by decide +kernel), Or.inr quotient496_le, Or.inr quotient248_le, Or.inr quotient124_le,
      Or.inr quotient62_le, Or.inr quotient31_le, Or.inr quotient512_le, trivial⟩ (by decide +kernel)

theorem quotient16128_le : gWith (fun G => Group.IsSolvable G) 16128 ≤ 1065783338667916750315771145949038 :=
  solvable_le_of_chief_edges [(2, 582795128458395033407726), (4, 51278940495808494), (8, 208061159886), (16, 38545518), (32, 70598), (64, 1800), (128, 34), (256, 18), (3, 225788756684675691315200), (9, 5040746655093), (7, 161834531424564049706)] (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨Or.inr quotient8064_le, Or.inr quotient4032_le, Or.inr quotient2016_le, Or.inr quotient1008_le,
      Or.inr quotient504_le, Or.inr quotient252_le, Or.inr quotient126_le, Or.inr quotient63_le,
      Or.inr quotient5376_le, Or.inr quotient1792_le, Or.inr quotient2304_le, trivial⟩ (by decide +kernel)

end Erdos1160.SeedFourteen.ChiefQuotients
