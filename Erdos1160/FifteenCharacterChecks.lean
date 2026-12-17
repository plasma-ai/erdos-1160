module

public import Erdos1160.SimpleCharacterTest

/-! # Simple group exclusions below the fifteenth cutoff -/

@[expose] public section

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem simple_16416_eq_zero : gWith (fun G => IsSimpleGroup G) 16416 = 0 :=
  simple_zero_of_character_test (p := 19) (a := 864) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_16848_eq_zero : gWith (fun G => IsSimpleGroup G) 16848 = 0 :=
  simple_zero_of_character_test (p := 13) (a := 1296) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_17160_eq_zero : gWith (fun G => IsSimpleGroup G) 17160 = 0 :=
  simple_zero_of_character_test (p := 13) (a := 1320) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_17280_eq_zero : gWith (fun G => IsSimpleGroup G) 17280 = 0 :=
  simple_zero_of_character_test (p := 5) (a := 3456) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_17952_eq_zero : gWith (fun G => IsSimpleGroup G) 17952 = 0 :=
  simple_zero_of_character_test (p := 11) (a := 1632) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_18240_eq_zero : gWith (fun G => IsSimpleGroup G) 18240 = 0 :=
  simple_zero_of_character_test (p := 19) (a := 960) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_18480_eq_zero : gWith (fun G => IsSimpleGroup G) 18480 = 0 :=
  simple_zero_of_character_test (p := 11) (a := 1680) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_19008_eq_zero : gWith (fun G => IsSimpleGroup G) 19008 = 0 :=
  simple_zero_of_character_test (p := 11) (a := 1728) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_19200_eq_zero : gWith (fun G => IsSimpleGroup G) 19200 = 0 :=
  simple_zero_of_character_test (p := 3) (a := 6400) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_19344_eq_zero : gWith (fun G => IsSimpleGroup G) 19344 = 0 :=
  simple_zero_of_character_test (p := 31) (a := 624) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_19404_eq_zero : gWith (fun G => IsSimpleGroup G) 19404 = 0 :=
  simple_zero_of_character_test (p := 11) (a := 1764) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_19800_eq_zero : gWith (fun G => IsSimpleGroup G) 19800 = 0 :=
  simple_zero_of_character_test (p := 11) (a := 1800) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_20592_eq_zero : gWith (fun G => IsSimpleGroup G) 20592 = 0 :=
  simple_zero_of_character_test (p := 13) (a := 1584) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_21420_eq_zero : gWith (fun G => IsSimpleGroup G) 21420 = 0 :=
  simple_zero_of_two_character_tests (p := 17) (a := 1260) (q := 5) (b := 4284)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem simple_21924_eq_zero : gWith (fun G => IsSimpleGroup G) 21924 = 0 :=
  simple_zero_of_two_character_tests (p := 29) (a := 756) (q := 7) (b := 3132)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem simple_22000_eq_zero : gWith (fun G => IsSimpleGroup G) 22000 = 0 :=
  simple_zero_of_character_test (p := 11) (a := 2000) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_22032_eq_zero : gWith (fun G => IsSimpleGroup G) 22032 = 0 :=
  simple_zero_of_character_test (p := 17) (a := 1296) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_22800_eq_zero : gWith (fun G => IsSimpleGroup G) 22800 = 0 :=
  simple_zero_of_character_test (p := 19) (a := 1200) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_23040_eq_zero : gWith (fun G => IsSimpleGroup G) 23040 = 0 :=
  simple_zero_of_character_test (p := 5) (a := 4608) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_23256_eq_zero : gWith (fun G => IsSimpleGroup G) 23256 = 0 :=
  simple_zero_of_character_test (p := 19) (a := 1224) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_23760_eq_zero : gWith (fun G => IsSimpleGroup G) 23760 = 0 :=
  simple_zero_of_character_test (p := 11) (a := 2160) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_24024_eq_zero : gWith (fun G => IsSimpleGroup G) 24024 = 0 :=
  simple_zero_of_character_test (p := 11) (a := 2184) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_24480_eq_zero : gWith (fun G => IsSimpleGroup G) 24480 = 0 :=
  simple_zero_of_character_test (p := 17) (a := 1440) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_24624_eq_zero : gWith (fun G => IsSimpleGroup G) 24624 = 0 :=
  simple_zero_of_character_test (p := 19) (a := 1296) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_25480_eq_zero : gWith (fun G => IsSimpleGroup G) 25480 = 0 :=
  simple_zero_of_character_test (p := 13) (a := 1960) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_25740_eq_zero : gWith (fun G => IsSimpleGroup G) 25740 = 0 :=
  simple_zero_of_character_test (p := 13) (a := 1980) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_26040_eq_zero : gWith (fun G => IsSimpleGroup G) 26040 = 0 :=
  simple_zero_of_character_test (p := 31) (a := 840) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_26400_eq_zero : gWith (fun G => IsSimpleGroup G) 26400 = 0 :=
  simple_zero_of_character_test (p := 11) (a := 2400) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_27144_eq_zero : gWith (fun G => IsSimpleGroup G) 27144 = 0 :=
  simple_zero_of_character_test (p := 29) (a := 936) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_27300_eq_zero : gWith (fun G => IsSimpleGroup G) 27300 = 0 :=
  simple_zero_of_character_test (p := 13) (a := 2100) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_27600_eq_zero : gWith (fun G => IsSimpleGroup G) 27600 = 0 :=
  simple_zero_of_character_test (p := 23) (a := 1200) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_27720_eq_zero : gWith (fun G => IsSimpleGroup G) 27720 = 0 :=
  simple_zero_of_character_test (p := 11) (a := 2520) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_27864_eq_zero : gWith (fun G => IsSimpleGroup G) 27864 = 0 :=
  simple_zero_of_character_test (p := 43) (a := 648) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_28080_eq_zero : gWith (fun G => IsSimpleGroup G) 28080 = 0 :=
  simple_zero_of_character_test (p := 13) (a := 2160) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_28512_eq_zero : gWith (fun G => IsSimpleGroup G) 28512 = 0 :=
  simple_zero_of_character_test (p := 11) (a := 2592) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_28560_eq_zero : gWith (fun G => IsSimpleGroup G) 28560 = 0 :=
  simple_zero_of_character_test (p := 17) (a := 1680) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_28704_eq_zero : gWith (fun G => IsSimpleGroup G) 28704 = 0 :=
  simple_zero_of_character_test (p := 23) (a := 1248) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_29016_eq_zero : gWith (fun G => IsSimpleGroup G) 29016 = 0 :=
  simple_zero_of_character_test (p := 13) (a := 2232) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_29568_eq_zero : gWith (fun G => IsSimpleGroup G) 29568 = 0 :=
  simple_zero_of_character_test (p := 11) (a := 2688) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_29808_eq_zero : gWith (fun G => IsSimpleGroup G) 29808 = 0 :=
  simple_zero_of_character_test (p := 23) (a := 1296) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_29952_eq_zero : gWith (fun G => IsSimpleGroup G) 29952 = 0 :=
  simple_zero_of_character_test (p := 13) (a := 2304) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_30400_eq_zero : gWith (fun G => IsSimpleGroup G) 30400 = 0 :=
  simple_zero_of_character_test (p := 19) (a := 1600) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_30800_eq_zero : gWith (fun G => IsSimpleGroup G) 30800 = 0 :=
  simple_zero_of_character_test (p := 7) (a := 4400) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_30888_eq_zero : gWith (fun G => IsSimpleGroup G) 30888 = 0 :=
  simple_zero_of_character_test (p := 11) (a := 2808) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_31200_eq_zero : gWith (fun G => IsSimpleGroup G) 31200 = 0 :=
  simple_zero_of_character_test (p := 13) (a := 2400) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_31920_eq_zero : gWith (fun G => IsSimpleGroup G) 31920 = 0 :=
  simple_zero_of_character_test (p := 19) (a := 1680) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem simple_32640_eq_zero : gWith (fun G => IsSimpleGroup G) 32640 = 0 :=
  simple_zero_of_character_test (p := 17) (a := 1920) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

end Erdos1160.SeedFifteen
