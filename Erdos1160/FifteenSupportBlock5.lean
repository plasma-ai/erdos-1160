module

public import Erdos1160.FifteenCandidateOrders
public import Erdos1160.FifteenSupportCertificate
import all Erdos1160.FifteenSupportCertificate
import all Erdos1160.FifteenSupportSmallDivisors
import all Erdos1160.FiniteRangeTransferSieve
import all Erdos1160.CumulativeFourteenStructuralResidual
import all Erdos1160.CumulativeTwelveSimpleDivisorSolvability
import all Erdos1160.CumulativeElevenSolvableChiefFactorCounts
import all Erdos1160.SeedFourteenPrimeTransferEnvelope
import all Erdos1160.SeedThirteenPrimeSocleDivisors

@[expose] public section

open Finset

namespace Erdos1160.FiniteRange

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def witnesses0_0 : List ℕ := [23, 10753, 107, 283, 157, 239, 439, 2689, 101, 347, 331, 163, 21517, 53, 797, 269]

private theorem subinterval0_0 {n : ℕ} (hl : 21505 ≤ n) (hu : n < 21521)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21505 witnesses0_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_16 : List ℕ := [21521, 211, 21523, 5381, 41, 229, 103, 23, 21529, 2153, 7177, 769, 353, 97, 73, 673]

private theorem subinterval0_16 {n : ℕ} (hl : 21521 ≤ n) (hu : n < 21537)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21521 witnesses0_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_32 : List ℕ := [2393, 89, 181, 359, 1657, 10771, 167, 2693, 139, 19, 743, 5387, 653, 431, 937, 449]

private theorem subinterval0_32 {n : ℕ} (hl : 21537 ≤ n) (hu : n < 21553)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21537 witnesses0_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_48 : List ℕ := [3079, 829, 479, 317, 21557, 3593, 21559, 0, 7187, 10781, 21563, 599, 227, 263, 79, 337]

private theorem subinterval0_48 {n : ℕ} (hl : 21553 ≤ n) (hu : n < 21569)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21553 witnesses0_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval0 {n : ℕ} (hl : 21505 ≤ n) (hu : n < 21569)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 21521
  · exact subinterval0_0 (by omega) h0 hs
  by_cases h16 : n < 21537
  · exact subinterval0_16 (by omega) h16 hs
  by_cases h32 : n < 21553
  · exact subinterval0_32 (by omega) h32 hs
  exact subinterval0_48 (by omega) hu hs

private def witnesses1_0 : List ℕ := [21569, 719, 53, 5393, 47, 67, 863, 31, 21577, 10789, 7193, 83, 3083, 109, 191, 71]

private theorem subinterval1_0 {n : ℕ} (hl : 21569 ≤ n) (hu : n < 21585)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21569 witnesses1_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_16 : List ℕ := [1439, 251, 21587, 257, 21589, 127, 2399, 2699, 151, 61, 617, 5399, 313, 10799, 21599, 0]

private theorem subinterval1_16 {n : ℕ} (hl : 21585 ≤ n) (hu : n < 21601)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21585 witnesses1_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_32 : List ℕ := [21601, 1543, 379, 491, 149, 277, 41, 37, 1, 2161, 21611, 1801, 21613, 107, 131, 193]

private theorem subinterval1_32 {n : ℕ} (hl : 21601 ≤ n) (hu : n < 21617)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21601 witnesses1_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_48 : List ℕ := [21617, 1201, 1663, 47, 7207, 569, 3089, 53, 173, 983, 89, 5407, 503, 103, 223, 1]

private theorem subinterval1_48 {n : ℕ} (hl : 21617 ≤ n) (hu : n < 21633)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21617 witnesses1_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval1 {n : ℕ} (hl : 21569 ≤ n) (hu : n < 21633)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 21585
  · exact subinterval1_0 (by omega) h0 hs
  by_cases h16 : n < 21601
  · exact subinterval1_16 (by omega) h16 hs
  by_cases h32 : n < 21617
  · exact subinterval1_32 (by omega) h32 hs
  exact subinterval1_48 (by omega) hu hs

private def witnesses2_0 : List ℕ := [7211, 373, 4327, 601, 281, 349, 7213, 541, 67, 3607, 941, 773, 37, 137, 21647, 41]

private theorem subinterval2_0 {n : ℕ} (hl : 21633 ≤ n) (hu : n < 21649)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21633 witnesses2_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_16 : List ℕ := [21649, 433, 1031, 5413, 367, 401, 71, 2707, 7219, 17, 179, 0, 21661, 10831, 83, 677]

private theorem subinterval2_16 {n : ℕ} (hl : 21649 ≤ n) (hu : n < 21665)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21649 witnesses2_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_32 : List ℕ := [619, 157, 461, 5417, 233, 197, 1667, 43, 21673, 10837, 3, 5419, 409, 3613, 163, 271]

private theorem subinterval2_32 {n : ℕ} (hl : 21665 ≤ n) (hu : n < 21681)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21665 witnesses2_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_48 : List ℕ := [73, 293, 21683, 139, 4337, 1549, 7229, 2711, 41, 241, 199, 29, 1033, 10847, 4339, 113]

private theorem subinterval2_48 {n : ℕ} (hl : 21681 ≤ n) (hu : n < 21697)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21681 witnesses2_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval2 {n : ℕ} (hl : 21633 ≤ n) (hu : n < 21697)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 21649
  · exact subinterval2_0 (by omega) h0 hs
  by_cases h16 : n < 21665
  · exact subinterval2_16 (by omega) h16 hs
  by_cases h32 : n < 21681
  · exact subinterval2_32 (by omega) h32 hs
  exact subinterval2_48 (by omega) hu hs

private def witnesses3_0 : List ℕ := [1669, 571, 2411, 31, 21701, 3617, 1973, 2713, 1447, 10853, 443, 67, 1277, 167, 7237, 59]

private theorem subinterval3_0 {n : ℕ} (hl : 21697 ≤ n) (hu : n < 21713)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21697 witnesses3_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_16 : List ℕ := [21713, 47, 101, 89, 127, 10859, 587, 181, 107, 10861, 557, 5431, 79, 71, 21727, 97]

private theorem subinterval3_16 {n : ℕ} (hl : 21713 ≤ n) (hu : n < 21729)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21713 witnesses3_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_32 : List ℕ := [7243, 53, 701, 1811, 211, 10867, 23, 11, 21737, 3623, 21739, 1087, 7247, 1553, 1279, 151]

private theorem subinterval3_32 {n : ℕ} (hl : 21729 ≤ n) (hu : n < 21745)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21729 witnesses3_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_48 : List ℕ := [4349, 131, 659, 5437, 239, 29, 21751, 2719, 2417, 149, 229, 37, 21757, 43, 7253, 17]

private theorem subinterval3_48 {n : ℕ} (hl : 21745 ≤ n) (hu : n < 21761)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21745 witnesses3_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval3 {n : ℕ} (hl : 21697 ≤ n) (hu : n < 21761)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 21713
  · exact subinterval3_0 (by omega) h0 hs
  by_cases h16 : n < 21729
  · exact subinterval3_16 (by omega) h16 hs
  by_cases h32 : n < 21745
  · exact subinterval3_32 (by omega) h32 hs
  exact subinterval3_48 (by omega) hu hs

private def witnesses4_0 : List ℕ := [463, 31, 3109, 5441, 1451, 10883, 21767, 907, 1979, 311, 59, 5443, 21773, 191, 67, 1361]

private theorem subinterval4_0 {n : ℕ} (hl : 21761 ≤ n) (hu : n < 21777)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21761 witnesses4_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_16 : List ℕ := [61, 10889, 751, 0, 947, 10891, 137, 389, 4357, 3631, 21787, 419, 269, 2179, 283, 227]

private theorem subinterval4_16 {n : ℕ} (hl : 21777 ≤ n) (hu : n < 21793)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21777 witnesses4_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_32 : List ℕ := [37, 641, 1453, 5449, 307, 173, 21799, 109, 43, 991, 21803, 79, 89, 10903, 2423, 47]

private theorem subinterval4_32 {n : ℕ} (hl : 21793 ≤ n) (hu : n < 21809)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21793 witnesses4_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_48 : List ℕ := [193, 727, 1283, 41, 661, 839, 4363, 101, 21817, 10909, 1039, 1091, 21821, 3637, 157, 1]

private theorem subinterval4_48 {n : ℕ} (hl : 21809 ≤ n) (hu : n < 21825)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21809 witnesses4_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval4 {n : ℕ} (hl : 21761 ≤ n) (hu : n < 21825)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 21777
  · exact subinterval4_0 (by omega) h0 hs
  by_cases h16 : n < 21793
  · exact subinterval4_16 (by omega) h16 hs
  by_cases h32 : n < 21809
  · exact subinterval4_32 (by omega) h32 hs
  exact subinterval4_48 (by omega) hu hs

private def witnesses5_0 : List ℕ := [97, 1559, 73, 107, 263, 59, 383, 2729, 3119, 1213, 397, 103, 251, 179, 21839, 0]

private theorem subinterval5_0 {n : ℕ} (hl : 21825 ≤ n) (hu : n < 21841)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21825 witnesses5_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_16 : List ℕ := [21841, 163, 809, 127, 257, 331, 3121, 2731, 7283, 23, 21851, 607, 13, 223, 47, 683]

private theorem subinterval5_16 {n : ℕ} (hl : 21841 ≤ n) (hu : n < 21857)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21841 witnesses5_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_32 : List ℕ := [1987, 3643, 21859, 1093, 347, 643, 21863, 911, 4373, 13, 197, 71, 1151, 2, 21871, 1367]

private theorem subinterval5_32 {n : ℕ} (hl : 21857 ≤ n) (hu : n < 21873)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21857 witnesses5_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_48 : List ℕ := [317, 10937, 7, 1823, 167, 10939, 17, 547, 21881, 521, 277, 5471, 1459, 353, 509, 0]

private theorem subinterval5_48 {n : ℕ} (hl : 21873 ≤ n) (hu : n < 21889)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21873 witnesses5_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval5 {n : ℕ} (hl : 21825 ≤ n) (hu : n < 21889)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 21841
  · exact subinterval5_0 (by omega) h0 hs
  by_cases h16 : n < 21857
  · exact subinterval5_16 (by omega) h16 hs
  by_cases h32 : n < 21873
  · exact subinterval5_32 (by omega) h32 hs
  exact subinterval5_48 (by omega) hu hs

private def witnesses6_0 : List ℕ := [59, 199, 7297, 421, 21893, 89, 151, 23, 811, 10949, 359, 73, 181, 233, 149, 1]

private theorem subinterval6_0 {n : ℕ} (hl : 21889 ≤ n) (hu : n < 21905)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21889 witnesses6_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_16 : List ℕ := [337, 1217, 1153, 5477, 109, 313, 21911, 83, 1289, 10957, 487, 5479, 101, 281, 953, 137]

private theorem subinterval6_16 {n : ℕ} (hl : 21905 ≤ n) (hu : n < 21921)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21905 witnesses6_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_32 : List ℕ := [7307, 113, 1993, 0, 877, 577, 7309, 2741, 21929, 43, 241, 5483, 2437, 997, 107, 457]

private theorem subinterval6_32 {n : ℕ} (hl : 21921 ≤ n) (hu : n < 21937)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21921 witnesses6_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_48 : List ℕ := [21937, 1567, 103, 1097, 593, 53, 21943, 211, 7, 10973, 1291, 59, 467, 439, 271, 1]

private theorem subinterval6_48 {n : ℕ} (hl : 21937 ≤ n) (hu : n < 21953)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21937 witnesses6_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval6 {n : ℕ} (hl : 21889 ≤ n) (hu : n < 21953)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 21905
  · exact subinterval6_0 (by omega) h0 hs
  by_cases h16 : n < 21921
  · exact subinterval6_16 (by omega) h16 hs
  by_cases h32 : n < 21937
  · exact subinterval6_32 (by omega) h32 hs
  exact subinterval6_48 (by omega) hu hs

private def witnesses7_0 : List ℕ := [757, 3659, 4391, 499, 563, 10979, 3137, 61, 21961, 139, 7321, 19, 191, 523, 1997, 1373]

private theorem subinterval7_0 {n : ℕ} (hl : 21953 ≤ n) (hu : n < 21969)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21953 witnesses7_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_16 : List ℕ := [2441, 5, 173, 1831, 73, 10987, 293, 67, 21977, 2, 709, 157, 431, 379, 89, 229]

private theorem subinterval7_16 {n : ℕ} (hl : 21969 ≤ n) (hu : n < 21985)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21969 witnesses7_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_32 : List ℕ := [4397, 10993, 349, 239, 1999, 733, 21991, 2749, 7331, 1571, 83, 47, 21997, 647, 7333, 0]

private theorem subinterval7_32 {n : ℕ} (hl : 21985 ≤ n) (hu : n < 22001)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 21985 witnesses7_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_48 : List ℕ := [449, 193, 22003, 5501, 163, 11003, 373, 131, 1693, 71, 29, 5503, 22013, 1223, 37, 43]

private theorem subinterval7_48 {n : ℕ} (hl : 22001 ≤ n) (hu : n < 22017)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22001 witnesses7_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval7 {n : ℕ} (hl : 21953 ≤ n) (hu : n < 22017)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 21969
  · exact subinterval7_0 (by omega) h0 hs
  by_cases h16 : n < 21985
  · exact subinterval7_16 (by omega) h16 hs
  by_cases h32 : n < 22001
  · exact subinterval7_32 (by omega) h32 hs
  exact subinterval7_48 (by omega) hu hs

private def witnesses8_0 : List ℕ := [179, 109, 227, 367, 61, 13, 2447, 2753, 881, 3671, 22027, 5507, 1049, 2203, 22031, 0]

private theorem subinterval8_0 {n : ℕ} (hl : 22017 ≤ n) (hu : n < 22033)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22017 witnesses8_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_16 : List ℕ := [2003, 479, 113, 787, 22037, 3673, 22039, 29, 79, 107, 67, 167, 4409, 151, 7349, 53]

private theorem subinterval8_16 {n : ℕ} (hl : 22033 ≤ n) (hu : n < 22049)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22033 witnesses8_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_32 : List ℕ := [1297, 2, 22051, 149, 7351, 11027, 401, 919, 137, 269, 43, 1103, 1697, 3677, 22063, 197]

private theorem subinterval8_32 {n : ℕ} (hl : 22049 ≤ n) (hu : n < 22065)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22049 witnesses8_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_48 : List ℕ := [1471, 59, 22067, 613, 761, 2207, 1051, 89, 22073, 283, 883, 5519, 223, 83, 22079, 0]

private theorem subinterval8_48 {n : ℕ} (hl : 22065 ≤ n) (hu : n < 22081)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22065 witnesses8_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval8 {n : ℕ} (hl : 22017 ≤ n) (hu : n < 22081)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 22033
  · exact subinterval8_0 (by omega) h0 hs
  by_cases h16 : n < 22049
  · exact subinterval8_16 (by omega) h16 hs
  by_cases h32 : n < 22065
  · exact subinterval8_32 (by omega) h32 hs
  exact subinterval8_48 (by omega) hu hs

private def witnesses9_0 : List ℕ := [311, 181, 433, 5521, 631, 409, 1699, 251, 199, 5, 22091, 263, 22093, 11047, 491, 1381]

private theorem subinterval9_0 {n : ℕ} (hl : 22081 ≤ n) (hu : n < 22097)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22081 witnesses9_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_16 : List ℕ := [1163, 127, 41, 17, 139, 257, 23, 307, 4421, 1579, 7369, 5527, 22109, 67, 22111, 691]

private theorem subinterval9_16 {n : ℕ} (hl : 22097 ≤ n) (hu : n < 22113)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22097 witnesses9_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_32 : List ℕ := [1, 11057, 4423, 97, 1301, 11059, 101, 79, 2011, 1229, 22123, 5531, 59, 37, 109, 461]

private theorem subinterval9_32 {n : ℕ} (hl : 22113 ≤ n) (hu : n < 22129)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22113 witnesses9_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_48 : List ℕ := [22129, 2213, 2459, 503, 22133, 31, 233, 2767, 157, 11069, 131, 41, 3163, 11071, 61, 173]

private theorem subinterval9_48 {n : ℕ} (hl : 22129 ≤ n) (hu : n < 22145)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22129 witnesses9_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval9 {n : ℕ} (hl : 22081 ≤ n) (hu : n < 22145)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 22097
  · exact subinterval9_0 (by omega) h0 hs
  by_cases h16 : n < 22113
  · exact subinterval9_16 (by omega) h16 hs
  by_cases h32 : n < 22129
  · exact subinterval9_32 (by omega) h32 hs
  exact subinterval9_48 (by omega) hu hs

private def witnesses10_0 : List ℕ := [103, 3691, 22147, 113, 107, 443, 1303, 71, 22153, 53, 211, 191, 22157, 1231, 22159, 277]

private theorem subinterval10_0 {n : ℕ} (hl : 22145 ≤ n) (hu : n < 22161)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22145 witnesses10_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_16 : List ℕ := [89, 1583, 599, 1847, 31, 11083, 821, 163, 3167, 739, 22171, 241, 389, 11087, 887, 0]

private theorem subinterval10_16 {n : ℕ} (hl : 22161 ≤ n) (hu : n < 22177)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22161 witnesses10_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_32 : List ℕ := [331, 853, 7393, 1109, 541, 3697, 3169, 59, 29, 11093, 2017, 1, 22189, 317, 569, 73]

private theorem subinterval10_32 {n : ℕ} (hl : 22177 ≤ n) (hu : n < 22193)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22177 witnesses10_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_48 : List ℕ := [22193, 137, 193, 179, 151, 1009, 281, 0, 1, 653, 2467, 61, 4441, 3701, 419, 347]

private theorem subinterval10_48 {n : ℕ} (hl : 22193 ≤ n) (hu : n < 22209)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22193 witnesses10_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval10 {n : ℕ} (hl : 22145 ≤ n) (hu : n < 22209)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 22161
  · exact subinterval10_0 (by omega) h0 hs
  by_cases h16 : n < 22177
  · exact subinterval10_16 (by omega) h16 hs
  by_cases h32 : n < 22193
  · exact subinterval10_32 (by omega) h32 hs
  exact subinterval10_48 (by omega) hu hs

private def witnesses11_0 : List ℕ := [673, 2221, 167, 617, 229, 383, 1481, 2777, 1709, 2, 1307, 101, 823, 271, 313, 463]

private theorem subinterval11_0 {n : ℕ} (hl : 22209 ≤ n) (hu : n < 22225)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22209 witnesses11_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_16 : List ℕ := [127, 11113, 239, 5557, 22229, 13, 47, 397, 7411, 11117, 4447, 109, 601, 11119, 353, 139]

private theorem subinterval11_16 {n : ℕ} (hl : 22225 ≤ n) (hu : n < 22241)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22225 witnesses11_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_32 : List ℕ := [967, 337, 59, 83, 1483, 227, 22247, 103, 1171, 89, 7417, 5563, 11, 3709, 4451, 107]

private theorem subinterval11_32 {n : ℕ} (hl : 22241 ≤ n) (hu : n < 22257)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22241 witnesses11_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_48 : List ℕ := [2473, 359, 22259, 53, 197, 11131, 181, 0, 73, 1237, 3181, 293, 571, 131, 22271, 29]

private theorem subinterval11_48 {n : ℕ} (hl : 22257 ≤ n) (hu : n < 22273)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22257 witnesses11_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval11 {n : ℕ} (hl : 22209 ≤ n) (hu : n < 22273)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 22225
  · exact subinterval11_0 (by omega) h0 hs
  by_cases h16 : n < 22241
  · exact subinterval11_16 (by omega) h16 hs
  by_cases h32 : n < 22257
  · exact subinterval11_32 (by omega) h32 hs
  exact subinterval11_48 (by omega) hu hs

private def witnesses12_0 : List ℕ := [22273, 37, 1, 5569, 22277, 79, 22279, 557, 1061, 857, 22283, 619, 4457, 1013, 23, 199]

private theorem subinterval12_0 {n : ℕ} (hl : 22273 ≤ n) (hu : n < 22289)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22273 witnesses12_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_16 : List ℕ := [719, 743, 22291, 5573, 2477, 157, 13, 929, 2027, 11149, 7433, 223, 769, 59, 22303, 41]

private theorem subinterval12_16 {n : ℕ} (hl : 22289 ≤ n) (hu : n < 22305)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22289 witnesses12_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_32 : List ℕ := [1487, 587, 22307, 0, 3187, 97, 67, 2789, 421, 3719, 4463, 797, 173, 11159, 2029, 31]

private theorem subinterval12_32 {n : ℕ} (hl : 22305 ≤ n) (hu : n < 22321)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22305 witnesses12_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_48 : List ℕ := [101, 11161, 1063, 5581, 47, 2, 269, 2791, 827, 29, 163, 1861, 971, 859, 1489, 349]

private theorem subinterval12_48 {n : ℕ} (hl : 22321 ≤ n) (hu : n < 22337)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22321 witnesses12_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval12 {n : ℕ} (hl : 22273 ≤ n) (hu : n < 22337)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 22289
  · exact subinterval12_0 (by omega) h0 hs
  by_cases h16 : n < 22305
  · exact subinterval12_16 (by omega) h16 hs
  by_cases h32 : n < 22321
  · exact subinterval12_32 (by omega) h32 hs
  exact subinterval12_48 (by omega) hu hs

private def witnesses13_0 : List ℕ := [3191, 73, 251, 1117, 677, 11171, 22343, 19, 109, 11173, 191, 151, 22349, 149, 103, 127]

private theorem subinterval13_0 {n : ℕ} (hl : 22337 ≤ n) (hu : n < 22353)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22337 witnesses13_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_16 : List ℕ := [7451, 11177, 263, 0, 283, 1597, 257, 0, 379, 3727, 107, 5591, 71, 211, 22367, 233]

private theorem subinterval13_16 {n : ℕ} (hl : 22353 ≤ n) (hu : n < 22369)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22353 witnesses13_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_32 : List ℕ := [22369, 2237, 7457, 47, 1721, 113, 179, 2797, 7459, 167, 139, 373, 22381, 31, 829, 1399]

private theorem subinterval13_32 {n : ℕ} (hl : 22369 ≤ n) (hu : n < 22385)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22369 witnesses13_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_48 : List ℕ := [37, 41, 367, 193, 439, 2239, 22391, 311, 457, 11197, 1493, 509, 22397, 3733, 1723, 0]

private theorem subinterval13_48 {n : ℕ} (hl : 22385 ≤ n) (hu : n < 22401)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22385 witnesses13_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval13 {n : ℕ} (hl : 22337 ≤ n) (hu : n < 22401)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 22353
  · exact subinterval13_0 (by omega) h0 hs
  by_cases h16 : n < 22369
  · exact subinterval13_16 (by omega) h16 hs
  by_cases h32 : n < 22385
  · exact subinterval13_32 (by omega) h32 hs
  exact subinterval13_48 (by omega) hu hs

private def witnesses14_0 : List ℕ := [131, 487, 521, 1867, 4481, 659, 97, 2801, 22409, 83, 307, 431, 241, 1601, 4483, 467]

private theorem subinterval14_0 {n : ℕ} (hl : 22401 ≤ n) (hu : n < 22417)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22401 witnesses14_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_16 : List ℕ := [773, 1019, 53, 59, 3203, 101, 1319, 2803, 23, 11213, 547, 89, 2039, 2243, 7477, 701]

private theorem subinterval14_16 {n : ℕ} (hl : 22417 ≤ n) (hu : n < 22433)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22417 witnesses14_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_32 : List ℕ := [22433, 3739, 641, 79, 277, 863, 1181, 17, 22441, 229, 7481, 181, 5, 29, 22447, 23]

private theorem subinterval14_32 {n : ℕ} (hl : 22433 ≤ n) (hu : n < 22449)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22433 witnesses14_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_48 : List ℕ := [1069, 449, 157, 1871, 22453, 109, 499, 401, 1321, 197, 607, 1123, 7487, 1021, 3209, 0]

private theorem subinterval14_48 {n : ℕ} (hl : 22449 ≤ n) (hu : n < 22465)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22449 witnesses14_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval14 {n : ℕ} (hl : 22401 ≤ n) (hu : n < 22465)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 22417
  · exact subinterval14_0 (by omega) h0 hs
  by_cases h16 : n < 22433
  · exact subinterval14_16 (by omega) h16 hs
  by_cases h32 : n < 22449
  · exact subinterval14_32 (by omega) h32 hs
  exact subinterval14_48 (by omega) hu hs

private def witnesses15_0 : List ℕ := [4493, 239, 7489, 137, 22469, 107, 977, 1, 227, 661, 31, 1873, 19, 11239, 127, 281]

private theorem subinterval15_0 {n : ℕ} (hl : 22465 ≤ n) (hu : n < 22481)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22465 witnesses15_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_16 : List ℕ := [22481, 1249, 22483, 73, 1499, 11243, 199, 937, 523, 173, 17, 5623, 271, 163, 409, 19]

private theorem subinterval15_16 {n : ℕ} (hl : 22481 ≤ n) (hu : n < 22497)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22481 witnesses15_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_32 : List ℕ := [7499, 1607, 151, 0, 22501, 11251, 577, 97, 643, 31, 317, 331, 41, 2251, 22511, 67]

private theorem subinterval15_32 {n : ℕ} (hl : 22497 ≤ n) (hu : n < 22513)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22497 witnesses15_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_48 : List ℕ := [479, 11257, 79, 433, 89, 139, 3217, 563, 7507, 11261, 223, 1877, 53, 1609, 2503, 0]

private theorem subinterval15_48 {n : ℕ} (hl : 22513 ≤ n) (hu : n < 22529)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22513 witnesses15_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval15 {n : ℕ} (hl : 22465 ≤ n) (hu : n < 22529)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 22481
  · exact subinterval15_0 (by omega) h0 hs
  by_cases h16 : n < 22497
  · exact subinterval15_16 (by omega) h16 hs
  by_cases h32 : n < 22513
  · exact subinterval15_32 (by omega) h32 hs
  exact subinterval15_48 (by omega) hu hs

theorem fifteen_support_block_5 {n : ℕ} (hl : 21505 ≤ n) (hu : n < 22529)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 21569
  · exact interval0 (by omega) h0 hs
  by_cases h1 : n < 21633
  · exact interval1 (by omega) h1 hs
  by_cases h2 : n < 21697
  · exact interval2 (by omega) h2 hs
  by_cases h3 : n < 21761
  · exact interval3 (by omega) h3 hs
  by_cases h4 : n < 21825
  · exact interval4 (by omega) h4 hs
  by_cases h5 : n < 21889
  · exact interval5 (by omega) h5 hs
  by_cases h6 : n < 21953
  · exact interval6 (by omega) h6 hs
  by_cases h7 : n < 22017
  · exact interval7 (by omega) h7 hs
  by_cases h8 : n < 22081
  · exact interval8 (by omega) h8 hs
  by_cases h9 : n < 22145
  · exact interval9 (by omega) h9 hs
  by_cases h10 : n < 22209
  · exact interval10 (by omega) h10 hs
  by_cases h11 : n < 22273
  · exact interval11 (by omega) h11 hs
  by_cases h12 : n < 22337
  · exact interval12 (by omega) h12 hs
  by_cases h13 : n < 22401
  · exact interval13 (by omega) h13 hs
  by_cases h14 : n < 22465
  · exact interval14 (by omega) h14 hs
  exact interval15 (by omega) hu hs

end Erdos1160.FiniteRange
