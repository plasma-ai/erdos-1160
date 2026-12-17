module

public import Erdos1160.SeedFourteenSolvableChiefRecurrence
import all Erdos1160.SolvableChiefCostCertificate
import Erdos1160.CumulativeElevenHeavyEvenCounts
import all Erdos1160.CumulativeElevenSolvableChiefFactorCounts
import Erdos1160.IndexTwoPrimeActions
import Erdos1160.Order1152Count
import Erdos1160.Order12288Count
import Erdos1160.Order1344Count
import Erdos1160.Order1920Count
import Erdos1160.Order2187Count
import all Erdos1160.Order2240Count
import Erdos1160.Order2304FaithfulNineCount
import Erdos1160.Order2560Count
import Erdos1160.Order256RankBudget
import Erdos1160.Order2688Count
import Erdos1160.Order2688SmallQuotientCounts
import Erdos1160.Order2916Count
import all Erdos1160.Order3080Count
import all Erdos1160.Order3584Count
import Erdos1160.Order3840Count
import Erdos1160.Order5376Count
import Erdos1160.Order6400ChiefCount
import Erdos1160.Order640Count
import Erdos1160.Order896Count
import Erdos1160.Order960Count
import Erdos1160.Order972Count
import Erdos1160.OrderEightHundred
import Erdos1160.OrderEightMixedPrimeBounds
import Erdos1160.OrderEightyTight
import Erdos1160.OrderFiveHundredSeventySix
import Erdos1160.OrderFiveHundredSixty
import Erdos1160.OrderFortyFive
import Erdos1160.OrderFourHundredEightySharp
import Erdos1160.OrderFourHundredFortyEightSharp
import Erdos1160.OrderFourHundredSharp
import Erdos1160.OrderHundredSharp
import Erdos1160.OrderNineteenEightyFour
import Erdos1160.OrderOneHundredEightSharp
import Erdos1160.OrderOneHundredEighty
import Erdos1160.OrderOneHundredFortyFourSharp
import Erdos1160.OrderOneHundredNinetySixSharp
import Erdos1160.OrderOneHundredSixtyEight
import Erdos1160.OrderOneHundredSixtySharp
import Erdos1160.OrderOneHundredTwelve
import Erdos1160.OrderOneHundredTwentySix
import Erdos1160.OrderOneThousandFiveHundredSixtyEight
import Erdos1160.OrderOneThousandOneHundredTwenty
import Erdos1160.OrderSevenHundredEightyFour
import Erdos1160.OrderSeventyTwoFifty
import Erdos1160.OrderThirtySix
import Erdos1160.OrderThreeHundredEightyFourRankFiveSharp
import Erdos1160.OrderThreeHundredNinetyTwoRankBound
import Erdos1160.OrderThreeHundredSixtySharp
import Erdos1160.OrderThreeHundredThirtySix
import Erdos1160.OrderThreeHundredTwentyFourCubeOneBound
import Erdos1160.OrderThreeHundredTwentySharp
import Erdos1160.OrderTwelve
import Erdos1160.OrderTwicePrimeSquare
import Erdos1160.OrderTwoHundredEighty
import Erdos1160.OrderTwoHundredEightyEightOddKernelSharp
import Erdos1160.OrderTwoHundredFiftyTwo
import all Erdos1160.OrderTwoHundredFortyRestricted
import Erdos1160.OrderTwoHundredSharp
import Erdos1160.OrderTwoHundredTwentyFourMarked
import all Erdos1160.PointwiseSixArithmetic
import Erdos1160.PrimeGroupCode
import Erdos1160.SeedFourteenPrimePowerCofactorRows
import Erdos1160.SeedThirteenSolvableBinaryRows
import Erdos1160.SeedThirteenSolvableLargeCofactorRows
import Erdos1160.SeedThirteenSolvablePrimeRows
import Erdos1160.SolvableChiefBounds0
import Erdos1160.SolvableChiefBounds1
import Erdos1160.SolvableChiefBounds12
import Erdos1160.SolvableChiefBounds14
import Erdos1160.SolvableChiefBounds2
import Erdos1160.SolvableChiefBounds4
import Erdos1160.SolvableChiefBounds5
import Erdos1160.SolvableChiefBounds7

public section

namespace Erdos1160.SeedFourteen.ChiefQuotients

private theorem of_group_bound {n z : ℕ} (h : g n ≤ z) :
    gWith (fun G => Group.IsSolvable G) n ≤ z :=
  (Set.ncard_le_ncard (Set.image_mono fun _ hG => hG.1) (classes_finite n)).trans h

private theorem of_table_bound {n z : ℕ} (h : SeedThirteen.ChiefCostBound n z)
    (hn : 0 < n) (hu : n ≤ 2 ^ 13) : gWith (fun G => Group.IsSolvable G) n ≤ z :=
  (gWith_solvable_le_chief_count_table refinedChiefActionCount
    gWith_solvable_le_sum_refined_chief_factors 13 n hn hu).trans (h 13)

theorem quotient4_le : gWith (fun G => Group.IsSolvable G) 4 ≤ 2 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact of_group_bound (PrimePresentation.g_prime_pow_le (p := 2) (n := 2))

theorem quotient12_le : gWith (fun G => Group.IsSolvable G) 12 ≤ 7 :=
  of_group_bound Erdos1160.g_twelve_le_seven

theorem quotient17_le : gWith (fun G => Group.IsSolvable G) 17 ≤ 1 :=
  of_table_bound SeedThirteen.chiefBound17 (by decide) (by decide)

theorem quotient25_le : gWith (fun G => Group.IsSolvable G) 25 ≤ 5 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact of_group_bound (PrimePresentation.g_prime_pow_le (p := 5) (n := 2))

theorem quotient31_le : gWith (fun G => Group.IsSolvable G) 31 ≤ 1 :=
  of_table_bound SeedThirteen.chiefBound31 (by decide) (by decide)

theorem quotient34_le : gWith (fun G => Group.IsSolvable G) 34 ≤ 3 :=
  of_table_bound SeedThirteen.chiefBound34 (by decide) (by decide)

theorem quotient35_le : gWith (fun G => Group.IsSolvable G) 35 ≤ 5 :=
  of_group_bound Erdos1160.quotient35_le

theorem quotient36_le : gWith (fun G => Group.IsSolvable G) 36 ≤ 50 :=
  of_group_bound Erdos1160.g_thirty_six_le_fifty

theorem quotient45_le : gWith (fun G => Group.IsSolvable G) 45 ≤ 2 :=
  of_group_bound Erdos1160.g_forty_five_le_two

theorem quotient49_le : gWith (fun G => Group.IsSolvable G) 49 ≤ 7 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact of_group_bound (PrimePresentation.g_prime_pow_le (p := 7) (n := 2))

theorem quotient50_le : gWith (fun G => Group.IsSolvable G) 50 ≤ 5 :=
  of_group_bound Erdos1160.g_fifty_le_five

theorem quotient55_le : gWith (fun G => Group.IsSolvable G) 55 ≤ 16 :=
  of_table_bound SeedThirteen.chiefBound55 (by decide) (by decide)

theorem quotient56_le : gWith (fun G => Group.IsSolvable G) 56 ≤ 13 :=
  of_group_bound Erdos1160.g_fifty_six_le_thirteen

theorem quotient62_le : gWith (fun G => Group.IsSolvable G) 62 ≤ 3 :=
  of_table_bound SeedThirteen.chiefBound62 (by decide) (by decide)

theorem quotient63_le : gWith (fun G => Group.IsSolvable G) 63 ≤ 18 :=
  of_group_bound g_sixty_three_le_eighteen

theorem quotient70_le : gWith (fun G => Group.IsSolvable G) 70 ≤ 4 :=
  of_group_bound Erdos1160.g_seventy_le_four

theorem quotient72_le : gWith (fun G => Group.IsSolvable G) 72 ≤ 50 :=
  of_group_bound Erdos1160.g_seventy_two_le_fifty

theorem quotient80_le : gWith (fun G => Group.IsSolvable G) 80 ≤ 52 :=
  of_group_bound Erdos1160.g_eighty_le_fifty_two

theorem quotient90_le : gWith (fun G => Group.IsSolvable G) 90 ≤ 10 :=
  of_group_bound Erdos1160.g_ninety_le_ten

theorem quotient98_le : gWith (fun G => Group.IsSolvable G) 98 ≤ 346 :=
  of_table_bound SeedThirteen.chiefBound98 (by decide) (by decide)

theorem quotient100_le : gWith (fun G => Group.IsSolvable G) 100 ≤ 16 :=
  of_group_bound Erdos1160.g_hundred_le_sixteen

theorem quotient108_le : gWith (fun G => Group.IsSolvable G) 108 ≤ 99 :=
  of_group_bound Erdos1160.g_one_hundred_eight_le_99

theorem quotient110_le : gWith (fun G => Group.IsSolvable G) 110 ≤ 112 :=
  of_table_bound SeedThirteen.chiefBound110 (by decide) (by decide)

theorem quotient112_le : gWith (fun G => Group.IsSolvable G) 112 ≤ 70 :=
  of_group_bound Erdos1160.g_one_hundred_twelve_le_seventy

theorem quotient124_le : gWith (fun G => Group.IsSolvable G) 124 ≤ 49 :=
  of_table_bound SeedThirteen.chiefBound124 (by decide) (by decide)

theorem quotient126_le : gWith (fun G => Group.IsSolvable G) 126 ≤ 34 :=
  of_group_bound Erdos1160.g_one_hundred_twenty_six_le

theorem quotient128_le : gWith (fun G => Group.IsSolvable G) 128 ≤ 73365 :=
  of_group_bound Erdos1160.g_one_hundred_twenty_eight_le_73365

theorem quotient140_le : gWith (fun G => Group.IsSolvable G) 140 ≤ 160 :=
  of_group_bound Erdos1160.quotient140_le

theorem quotient144_le : gWith (fun G => Group.IsSolvable G) 144 ≤ 3112 :=
  of_group_bound Erdos1160.g_one_hundred_forty_four_le_3112

theorem quotient160_le : gWith (fun G => Group.IsSolvable G) 160 ≤ 1894 :=
  of_group_bound Erdos1160.g_one_hundred_sixty_le_1894

theorem quotient168_le : gWith (fun G => Group.IsSolvable G) 168 ≤ 1400 :=
  of_group_bound Erdos1160.g_one_hundred_sixty_eight_le_1400

theorem quotient180_le : gWith (fun G => Group.IsSolvable G) 180 ≤ 201 :=
  of_group_bound Erdos1160.g_one_hundred_eighty_le

theorem quotient196_le : gWith (fun G => Group.IsSolvable G) 196 ≤ 712 :=
  of_group_bound Erdos1160.g_one_hundred_ninety_six_le_712

theorem quotient200_le : gWith (fun G => Group.IsSolvable G) 200 ≤ 768 :=
  of_group_bound Erdos1160.g_two_hundred_le_768

theorem quotient220_le : gWith (fun G => Group.IsSolvable G) 220 ≤ 2840 :=
  of_table_bound SeedThirteen.chiefBound220 (by decide) (by decide)

theorem quotient224_le : gWith (fun G => Group.IsSolvable G) 224 ≤ 297 :=
  of_group_bound Erdos1160.g_two_hundred_twenty_four_le_297

theorem quotient240_le : gWith (fun G => Group.IsSolvable G) 240 ≤ 577 :=
  solvable_order_two_hundred_forty_charged_le

theorem quotient248_le : gWith (fun G => Group.IsSolvable G) 248 ≤ 1431 :=
  of_table_bound SeedThirteen.chiefBound248 (by decide) (by decide)

theorem quotient252_le : gWith (fun G => Group.IsSolvable G) 252 ≤ 1800 :=
  of_group_bound Erdos1160.g_two_hundred_fifty_two_le

theorem quotient256_le : gWith (fun G => Group.IsSolvable G) 256 ≤ 1966301197 :=
  of_group_bound Erdos1160.order256_count_le_1966301197

theorem quotient280_le : gWith (fun G => Group.IsSolvable G) 280 ≤ 2850 :=
  of_group_bound Erdos1160.g_two_hundred_eighty_le

theorem quotient288_le : gWith (fun G => Group.IsSolvable G) 288 ≤ 564702 :=
  of_group_bound Erdos1160.g_two_hundred_eighty_eight_le_564702

theorem quotient320_le : gWith (fun G => Group.IsSolvable G) 320 ≤ 83288 :=
  of_group_bound Erdos1160.g_three_hundred_twenty_le_83288

theorem quotient324_le : gWith (fun G => Group.IsSolvable G) 324 ≤ 187311 :=
  of_group_bound Erdos1160.g_three_hundred_twenty_four_le_187311

theorem quotient336_le : gWith (fun G => Group.IsSolvable G) 336 ≤ 93864 :=
  of_group_bound Erdos1160.g_three_hundred_thirty_six_le_93864

theorem quotient360_le : gWith (fun G => Group.IsSolvable G) 360 ≤ 285194 :=
  of_group_bound Erdos1160.g_three_hundred_sixty_le_285194

theorem quotient392_le : gWith (fun G => Group.IsSolvable G) 392 ≤ 76266 :=
  of_group_bound Erdos1160.g_three_hundred_ninety_two_le_of_complement_rank

theorem quotient400_le : gWith (fun G => Group.IsSolvable G) 400 ≤ 124160 :=
  of_group_bound Erdos1160.g_four_hundred_le_124160

theorem quotient440_le : gWith (fun G => Group.IsSolvable G) 440 ≤ 1600 :=
  of_group_bound Erdos1160.quotient440_le

theorem quotient448_le : gWith (fun G => Group.IsSolvable G) 448 ≤ 77964 :=
  of_group_bound Erdos1160.g_four_hundred_forty_eight_le_77964

theorem quotient480_le : gWith (fun G => Group.IsSolvable G) 480 ≤ 1047827 :=
  Erdos1160.solvable_four_hundred_eighty_classes_le_1047827

theorem quotient496_le : gWith (fun G => Group.IsSolvable G) 496 ≤ 528319 :=
  of_table_bound SeedThirteen.chiefBound496 (by decide) (by decide)

theorem quotient512_le : gWith (fun G => Group.IsSolvable G) 512 ≤ 281474976710656 :=
  of_group_bound order512_le_two_pow48

theorem quotient560_le : gWith (fun G => Group.IsSolvable G) 560 ≤ 8064 :=
  of_group_bound Erdos1160.g_five_hundred_sixty_le

theorem quotient576_le : gWith (fun G => Group.IsSolvable G) 576 ≤ 1415015256 :=
  of_group_bound Erdos1160.g_order576_le

theorem quotient640_le : gWith (fun G => Group.IsSolvable G) 640 ≤ 83239908 :=
  of_group_bound Erdos1160.order640_le

theorem quotient672_le : gWith (fun G => Group.IsSolvable G) 672 ≤ 233897440 :=
  of_group_bound Erdos1160.g_order672_le_233897440

theorem quotient784_le : gWith (fun G => Group.IsSolvable G) 784 ≤ 29388352 :=
  of_group_bound Erdos1160.g_seven_hundred_eighty_four_le

theorem quotient800_le : gWith (fun G => Group.IsSolvable G) 800 ≤ 21781184 :=
  of_group_bound Erdos1160.g_eight_hundred_le_21781184

theorem quotient880_le : gWith (fun G => Group.IsSolvable G) 880 ≤ 90887056 :=
  of_table_bound SeedThirteen.chiefBound880 (by decide) (by decide)

theorem quotient896_le : gWith (fun G => Group.IsSolvable G) 896 ≤ 826518130 :=
  of_group_bound Erdos1160.order896_le

theorem quotient960_le : gWith (fun G => Group.IsSolvable G) 960 ≤ 3052624128 :=
  Erdos1160.gWith_order960_solvable_le

theorem quotient972_le : gWith (fun G => Group.IsSolvable G) 972 ≤ 741329133 :=
  of_group_bound Erdos1160.g_order972_le

theorem quotient1120_le : gWith (fun G => Group.IsSolvable G) 1120 ≤ 278400 :=
  of_group_bound Erdos1160.g_one_thousand_one_hundred_twenty_le

theorem quotient1152_le : gWith (fun G => Group.IsSolvable G) 1152 ≤ 12711350332128 :=
  of_group_bound Erdos1160.g_order1152_le

theorem quotient1280_le : gWith (fun G => Group.IsSolvable G) 1280 ≤ 2809546419547 :=
  of_group_bound Erdos1160.order1280_count_le

theorem quotient1344_le : gWith (fun G => Group.IsSolvable G) 1344 ≤ 19321873413612 :=
  of_group_bound Erdos1160.g_order1344_le_19321873413612

theorem quotient1408_le : gWith (fun G => Group.IsSolvable G) 1408 ≤ 423590815489050169611 :=
  of_table_bound SeedThirteen.chiefBound1408 (by decide) (by decide)

theorem quotient1568_le : gWith (fun G => Group.IsSolvable G) 1568 ≤ 476711488 :=
  of_group_bound Erdos1160.g_one_thousand_five_hundred_sixty_eight_le

theorem quotient1792_le : gWith (fun G => Group.IsSolvable G) 1792 ≤ 5040746655093 :=
  of_group_bound Erdos1160.order1792_count_le

theorem quotient1920_le : gWith (fun G => Group.IsSolvable G) 1920 ≤ 37979840541296 :=
  of_group_bound Erdos1160.g_order1920_le

theorem quotient1984_le : gWith (fun G => Group.IsSolvable G) 1984 ≤ 70488 :=
  of_group_bound Erdos1160.g_order1984_le

theorem quotient2187_le : gWith (fun G => Group.IsSolvable G) 2187 ≤ 386732176451115705 :=
  of_group_bound Erdos1160.g_order2187_le

theorem quotient2304_le : gWith (fun G => Group.IsSolvable G) 2304 ≤ 161834531424564049706 :=
  of_group_bound Erdos1160.g_order2304_le_sharp

theorem quotient2560_le : gWith (fun G => Group.IsSolvable G) 2560 ≤ 453911467444404224 :=
  of_group_bound Erdos1160.order2560_le

theorem quotient2688_le : gWith (fun G => Group.IsSolvable G) 2688 ≤ 64664738052206876735 :=
  of_group_bound Erdos1160.order2688_le

theorem quotient2916_le : gWith (fun G => Group.IsSolvable G) 2916 ≤ 254169340067070650 :=
  of_group_bound Erdos1160.g_order2916_le

theorem quotient3840_le : gWith (fun G => Group.IsSolvable G) 3840 ≤ 7014273153336432767 :=
  of_group_bound Erdos1160.g_order3840_le

theorem quotient4352_le : gWith (fun G => Group.IsSolvable G) 4352 ≤ 536800226781 :=
  Erdos1160.SeedThirteen.solvable_4352

theorem quotient4374_le : gWith (fun G => Group.IsSolvable G) 4374 ≤ 805693732956229019850793 :=
  Erdos1160.SeedThirteen.solvable_4374

theorem quotient4480_le : gWith (fun G => Group.IsSolvable G) 4480 ≤ 851237834954680902902948 :=
  of_table_bound SeedThirteen.chiefBound4480 (by decide) (by decide)

theorem quotient5376_le : gWith (fun G => Group.IsSolvable G) 5376 ≤ 225788756684675691315200 :=
  Erdos1160.gWith_order5376_solvable_le

theorem quotient6272_le : gWith (fun G => Group.IsSolvable G) 6272 ≤ 5075970430004322927088274 :=
  Erdos1160.SeedThirteen.solvable_6272

theorem quotient6400_le : gWith (fun G => Group.IsSolvable G) 6400 ≤ 1353414303767014025358642 :=
  Erdos1160.SeedThirteen.solvable_6400

theorem quotient7040_le : gWith (fun G => Group.IsSolvable G) 7040 ≤ 2285257557752932184478832 :=
  of_table_bound SeedThirteen.chiefBound7040 (by decide) (by decide)

theorem quotient12288_le : gWith (fun G => Group.IsSolvable G) 12288 ≤ 1981471986697721940277116833451999232 :=
  of_group_bound Erdos1160.order12288_count_le

theorem quotient15625_le : gWith (fun G => Group.IsSolvable G) 15625 ≤ 2910383045673370361328125 :=
  of_group_bound Erdos1160.SeedFourteen.order15625_count_le

end Erdos1160.SeedFourteen.ChiefQuotients
