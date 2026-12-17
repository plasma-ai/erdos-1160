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

private def witnesses0_0 : List ℕ := [2617, 11777, 673, 151, 23557, 11779, 7853, 31, 23561, 17, 23563, 137, 1571, 11783, 23567, 491]

private theorem subinterval0_0 {n : ℕ} (hl : 23553 ≤ n) (hu : n < 23569)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23553 witnesses0_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_16 : List ℕ := [37, 2357, 97, 83, 2143, 3929, 41, 421, 271, 11789, 73, 131, 23581, 907, 1123, 67]

private theorem subinterval0_16 {n : ℕ} (hl : 23569 ≤ n) (hu : n < 23585)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23569 witnesses0_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_32 : List ℕ := [89, 3931, 229, 5897, 2621, 337, 761, 983, 23593, 251, 13, 347, 3371, 23, 23599, 59]

private theorem subinterval0_32 {n : ℕ} (hl : 23585 ≤ n) (hu : n < 23601)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23585 witnesses0_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_48 : List ℕ := [7867, 11801, 23603, 281, 4721, 37, 61, 227, 23609, 787, 3373, 5903, 463, 11807, 4723, 0]

private theorem subinterval0_48 {n : ℕ} (hl : 23601 ≤ n) (hu : n < 23617)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23601 witnesses0_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval0 {n : ℕ} (hl : 23553 ≤ n) (hu : n < 23617)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 23569
  · exact subinterval0_0 (by omega) h0 hs
  by_cases h16 : n < 23585
  · exact subinterval0_16 (by omega) h16 hs
  by_cases h32 : n < 23601
  · exact subinterval0_32 (by omega) h32 hs
  exact subinterval0_48 (by omega) hu hs

private def witnesses1_0 : List ℕ := [113, 241, 7873, 1181, 79, 127, 23623, 2953, 1, 11813, 23627, 179, 23629, 139, 7877, 211]

private theorem subinterval1_0 {n : ℕ} (hl : 23617 ≤ n) (hu : n < 23633)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23617 witnesses1_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_16 : List ℕ := [23633, 101, 163, 311, 7879, 223, 307, 197, 503, 11821, 71, 257, 4729, 563, 107, 739]

private theorem subinterval1_16 {n : ℕ} (hl : 23633 ≤ n) (hu : n < 23649)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23633 witnesses1_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_32 : List ℕ := [7883, 43, 353, 73, 109, 11827, 83, 2957, 577, 3943, 401, 1, 239, 11831, 23663, 17]

private theorem subinterval1_32 {n : ℕ} (hl : 23649 ≤ n) (hu : n < 23665)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23649 witnesses1_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_48 : List ℕ := [4733, 11833, 23, 97, 23669, 263, 23671, 269, 607, 89, 947, 1973, 23677, 11839, 877, 37]

private theorem subinterval1_48 {n : ℕ} (hl : 23665 ≤ n) (hu : n < 23681)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23665 witnesses1_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval1 {n : ℕ} (hl : 23617 ≤ n) (hu : n < 23681)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 23633
  · exact subinterval1_0 (by omega) h0 hs
  by_cases h16 : n < 23649
  · exact subinterval1_16 (by omega) h16 hs
  by_cases h32 : n < 23665
  · exact subinterval1_32 (by omega) h32 hs
  exact subinterval1_48 (by omega) hu hs

private def witnesses2_0 : List ℕ := [199, 3947, 2153, 191, 1579, 911, 23687, 47, 23689, 103, 149, 5923, 43, 359, 677, 1481]

private theorem subinterval2_0 {n : ℕ} (hl : 23681 ≤ n) (hu : n < 23697)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23681 witnesses2_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_16 : List ℕ := [2633, 41, 1823, 79, 173, 1693, 7901, 2963, 431, 439, 157, 5927, 1129, 2371, 181, 0]

private theorem subinterval2_16 {n : ℕ} (hl : 23697 ≤ n) (hu : n < 23713)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23697 witnesses2_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_32 : List ℕ := [1031, 167, 31, 1, 641, 67, 23719, 593, 7907, 409, 3389, 659, 73, 11863, 719, 1483]

private theorem subinterval2_32 {n : ℕ} (hl : 23713 ≤ n) (hu : n < 23729)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23713 witnesses2_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_48 : List ℕ := [389, 113, 1249, 349, 293, 11867, 101, 43, 3391, 83, 193, 1187, 23741, 1319, 23743, 53]

private theorem subinterval2_48 {n : ℕ} (hl : 23729 ≤ n) (hu : n < 23745)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23729 witnesses2_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval2 {n : ℕ} (hl : 23681 ≤ n) (hu : n < 23745)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 23697
  · exact subinterval2_0 (by omega) h0 hs
  by_cases h16 : n < 23713
  · exact subinterval2_16 (by omega) h16 hs
  by_cases h32 : n < 23729
  · exact subinterval2_32 (by omega) h32 hs
  exact subinterval2_48 (by omega) hu hs

private def witnesses3_0 : List ℕ := [1583, 383, 23747, 1979, 127, 19, 13, 2969, 23753, 107, 4751, 5939, 7919, 1697, 1033, 0]

private theorem subinterval3_0 {n : ℕ} (hl : 23745 ≤ n) (hu : n < 23761)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23745 witnesses3_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_16 : List ℕ := [23761, 2, 3, 457, 97, 233, 23767, 2971, 139, 2377, 2161, 283, 23773, 11887, 317, 743]

private theorem subinterval3_16 {n : ℕ} (hl : 23761 ≤ n) (hu : n < 23777)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23761 witnesses3_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_32 : List ℕ := [59, 1321, 79, 41, 7927, 47, 1399, 991, 71, 1699, 881, 313, 23789, 61, 643, 1487]

private theorem subinterval3_32 {n : ℕ} (hl : 23777 ≤ n) (hu : n < 23793)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23777 witnesses3_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_48 : List ℕ := [103, 11897, 4759, 661, 449, 163, 7933, 0, 23801, 3967, 1831, 541, 5, 11903, 179, 0]

private theorem subinterval3_48 {n : ℕ} (hl : 23793 ≤ n) (hu : n < 23809)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23793 witnesses3_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval3 {n : ℕ} (hl : 23745 ≤ n) (hu : n < 23809)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 23761
  · exact subinterval3_0 (by omega) h0 hs
  by_cases h16 : n < 23777
  · exact subinterval3_16 (by omega) h16 hs
  by_cases h32 : n < 23793
  · exact subinterval3_32 (by omega) h32 hs
  exact subinterval3_48 (by omega) hu hs

private def witnesses4_0 : List ℕ := [821, 2381, 7937, 5953, 23813, 2, 433, 229, 467, 11909, 23819, 397, 83, 277, 2647, 1489]

private theorem subinterval4_0 {n : ℕ} (hl : 23809 ≤ n) (hu : n < 23825)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23809 witnesses4_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_16 : List ℕ := [953, 11, 23827, 37, 47, 2383, 23831, 331, 23833, 701, 227, 101, 197, 137, 769, 149]

private theorem subinterval4_16 {n : ℕ} (hl : 23825 ≤ n) (hu : n < 23841)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23825 witnesses4_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_32 : List ℕ := [883, 131, 211, 1987, 251, 11923, 7949, 271, 3407, 53, 61, 89, 7951, 11927, 367, 71]

private theorem subinterval4_32 {n : ℕ} (hl : 23841 ≤ n) (hu : n < 23857)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23841 witnesses4_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_48 : List ℕ := [23857, 151, 241, 1193, 223, 97, 487, 157, 43, 11933, 823, 0, 23869, 31, 109, 373]

private theorem subinterval4_48 {n : ℕ} (hl : 23857 ≤ n) (hu : n < 23873)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23857 witnesses4_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval4 {n : ℕ} (hl : 23809 ≤ n) (hu : n < 23873)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 23825
  · exact subinterval4_0 (by omega) h0 hs
  by_cases h16 : n < 23841
  · exact subinterval4_16 (by omega) h16 hs
  by_cases h32 : n < 23857
  · exact subinterval4_32 (by omega) h32 hs
  exact subinterval4_48 (by omega) hu hs

private def witnesses5_0 : List ℕ := [23873, 173, 191, 127, 379, 11939, 23879, 199, 167, 11941, 419, 853, 281, 1327, 23887, 1493]

private theorem subinterval5_0 {n : ℕ} (hl : 23873 ≤ n) (hu : n < 23889)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23873 witnesses5_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_16 : List ℕ := [7963, 2389, 3413, 181, 23893, 919, 59, 103, 1039, 569, 23899, 239, 257, 37, 53, 83]

private theorem subinterval5_16 {n : ℕ} (hl : 23889 ≤ n) (hu : n < 23905)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23889 witnesses5_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_32 : List ℕ := [683, 11953, 613, 139, 23909, 797, 23911, 61, 2657, 1087, 4783, 1993, 23917, 11959, 67, 23]

private theorem subinterval5_32 {n : ℕ} (hl : 23905 ≤ n) (hu : n < 23921)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23905 witnesses5_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_48 : List ℕ := [1259, 443, 509, 5981, 29, 1709, 337, 997, 23929, 2393, 2659, 193, 263, 3989, 4787, 17]

private theorem subinterval5_48 {n : ℕ} (hl : 23921 ≤ n) (hu : n < 23937)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23921 witnesses5_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval5 {n : ℕ} (hl : 23873 ≤ n) (hu : n < 23937)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 23889
  · exact subinterval5_0 (by omega) h0 hs
  by_cases h16 : n < 23905
  · exact subinterval5_16 (by omega) h16 hs
  by_cases h32 : n < 23921
  · exact subinterval5_32 (by omega) h32 hs
  exact subinterval5_48 (by omega) hu hs

private def witnesses6_0 : List ℕ := [101, 11969, 647, 0, 269, 11971, 347, 73, 4789, 307, 311, 5987, 887, 479, 557, 499]

private theorem subinterval6_0 {n : ℕ} (hl : 23937 ≤ n) (hu : n < 23953)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23937 witnesses6_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_16 : List ℕ := [1409, 59, 1597, 113, 23957, 2, 97, 599, 163, 11981, 773, 1997, 4793, 521, 2663, 107]

private theorem subinterval6_16 {n : ℕ} (hl : 23953 ≤ n) (hu : n < 23969)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23953 witnesses6_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_32 : List ℕ := [2179, 47, 23971, 461, 131, 11987, 137, 37, 23977, 631, 7993, 1, 23981, 571, 827, 1499]

private theorem subinterval6_32 {n : ℕ} (hl : 23969 ≤ n) (hu : n < 23985)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23969 witnesses6_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_48 : List ℕ := [41, 179, 83, 1999, 149, 2399, 727, 2999, 23993, 43, 4799, 857, 421, 71, 233, 0]

private theorem subinterval6_48 {n : ℕ} (hl : 23985 ≤ n) (hu : n < 24001)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23985 witnesses6_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval6 {n : ℕ} (hl : 23937 ≤ n) (hu : n < 24001)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 23953
  · exact subinterval6_0 (by omega) h0 hs
  by_cases h16 : n < 23969
  · exact subinterval6_16 (by omega) h16 hs
  by_cases h32 : n < 23985
  · exact subinterval6_32 (by omega) h32 hs
  exact subinterval6_48 (by omega) hu hs

private def witnesses7_0 : List ℕ := [24001, 1091, 127, 353, 4801, 4001, 24007, 3001, 151, 2, 1847, 29, 59, 12007, 1601, 79]

private theorem subinterval7_0 {n : ℕ} (hl : 24001 ≤ n) (hu : n < 24017)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24001 witnesses7_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_16 : List ℕ := [73, 4003, 24019, 1201, 157, 12011, 24023, 0, 1, 293, 8009, 6007, 24029, 89, 3433, 751]

private theorem subinterval7_16 {n : ℕ} (hl : 24017 ≤ n) (hu : n < 24033)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24017 witnesses7_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_32 : List ℕ := [8011, 197, 23, 2003, 13, 101, 2671, 601, 829, 4007, 24043, 6011, 229, 1093, 173, 167]

private theorem subinterval7_32 {n : ℕ} (hl : 24033 ≤ n) (hu : n < 24049)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24033 witnesses7_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_48 : List ℕ := [24049, 37, 8017, 859, 359, 211, 283, 97, 11, 523, 491, 401, 24061, 227, 617, 47]

private theorem subinterval7_48 {n : ℕ} (hl : 24049 ≤ n) (hu : n < 24065)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24049 witnesses7_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval7 {n : ℕ} (hl : 24001 ≤ n) (hu : n < 24065)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 24017
  · exact subinterval7_0 (by omega) h0 hs
  by_cases h16 : n < 24033
  · exact subinterval7_16 (by omega) h16 hs
  by_cases h32 : n < 24049
  · exact subinterval7_32 (by omega) h32 hs
  exact subinterval7_48 (by omega) hu hs

private def witnesses8_0 : List ℕ := [4813, 191, 587, 547, 113, 83, 24071, 59, 181, 12037, 107, 463, 24077, 4013, 199, 43]

private theorem subinterval8_0 {n : ℕ} (hl : 24065 ≤ n) (hu : n < 24081)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24065 witnesses8_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_16 : List ℕ := [349, 12041, 24083, 223, 4817, 12043, 37, 3011, 109, 73, 24091, 317, 2677, 1721, 79, 251]

private theorem subinterval8_16 {n : ℕ} (hl : 24081 ≤ n) (hu : n < 24097)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24081 witnesses8_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_32 : List ℕ := [24097, 12049, 277, 241, 313, 103, 24103, 131, 1607, 709, 24107, 0, 24109, 2411, 47, 137]

private theorem subinterval8_32 {n : ℕ} (hl : 24097 ≤ n) (hu : n < 24113)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24097 witnesses8_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_48 : List ℕ := [24113, 4019, 53, 6029, 8039, 389, 271, 67, 24121, 1723, 43, 163, 193, 4021, 1049, 29]

private theorem subinterval8_48 {n : ℕ} (hl : 24113 ≤ n) (hu : n < 24129)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24113 witnesses8_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval8 {n : ℕ} (hl : 24065 ≤ n) (hu : n < 24129)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 24081
  · exact subinterval8_0 (by omega) h0 hs
  by_cases h16 : n < 24097
  · exact subinterval8_16 (by omega) h16 hs
  by_cases h32 : n < 24113
  · exact subinterval8_32 (by omega) h32 hs
  exact subinterval8_48 (by omega) hu hs

private def witnesses9_0 : List ℕ := [383, 127, 409, 2011, 24133, 1097, 1609, 431, 24137, 149, 239, 71, 619, 12071, 3449, 503]

private theorem subinterval9_0 {n : ℕ} (hl : 24129 ≤ n) (hu : n < 24145)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24129 witnesses9_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_16 : List ℕ := [439, 12073, 2683, 6037, 41, 23, 24151, 3019, 97, 929, 4831, 61, 29, 257, 8053, 151]

private theorem subinterval9_16 {n : ℕ} (hl : 24145 ≤ n) (hu : n < 24161)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24145 witnesses9_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_32 : List ℕ := [653, 4027, 331, 863, 179, 281, 11, 53, 24169, 2417, 1151, 6043, 1051, 79, 967, 1511]

private theorem subinterval9_32 {n : ℕ} (hl : 24161 ≤ n) (hu : n < 24177)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24161 witnesses9_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_48 : List ℕ := [8059, 157, 24179, 13, 24181, 113, 2687, 3023, 691, 139, 67, 6047, 733, 59, 1423, 0]

private theorem subinterval9_48 {n : ℕ} (hl : 24177 ≤ n) (hu : n < 24193)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24177 witnesses9_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval9 {n : ℕ} (hl : 24129 ≤ n) (hu : n < 24193)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 24145
  · exact subinterval9_0 (by omega) h0 hs
  by_cases h16 : n < 24161
  · exact subinterval9_16 (by omega) h16 hs
  by_cases h32 : n < 24177
  · exact subinterval9_32 (by omega) h32 hs
  exact subinterval9_48 (by omega) hu hs

private def witnesses10_0 : List ℕ := [1861, 12097, 1613, 263, 24197, 109, 3457, 0, 2689, 12101, 24203, 2017, 103, 19, 8069, 89]

private theorem subinterval10_0 {n : ℕ} (hl : 24193 ≤ n) (hu : n < 24209)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24193 witnesses10_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_16 : List ℕ := [563, 269, 71, 6053, 1153, 12107, 167, 1009, 397, 12109, 23, 173, 457, 367, 24223, 757]

private theorem subinterval10_16 {n : ℕ} (hl : 24209 ≤ n) (hu : n < 24225)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24209 witnesses10_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_32 : List ℕ := [19, 12113, 3461, 673, 24229, 2423, 197, 233, 2203, 577, 131, 83, 2693, 12119, 24239, 101]

private theorem subinterval10_32 {n : ℕ} (hl : 24225 ≤ n) (hu : n < 24241)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24225 witnesses10_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_48 : List ℕ := [3463, 31, 8081, 29, 373, 449, 24247, 433, 137, 97, 24251, 47, 307, 181, 5, 379]

private theorem subinterval10_48 {n : ℕ} (hl : 24241 ≤ n) (hu : n < 24257)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24241 witnesses10_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval10 {n : ℕ} (hl : 24193 ≤ n) (hu : n < 24257)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 24209
  · exact subinterval10_0 (by omega) h0 hs
  by_cases h16 : n < 24225
  · exact subinterval10_16 (by omega) h16 hs
  by_cases h32 : n < 24241
  · exact subinterval10_32 (by omega) h32 hs
  exact subinterval10_48 (by omega) hu hs

private def witnesses11_0 : List ℕ := [191, 311, 1427, 1213, 8087, 1733, 1277, 337, 211, 1103, 8089, 6067, 3467, 809, 1867, 41]

private theorem subinterval11_0 {n : ℕ} (hl : 24257 ≤ n) (hu : n < 24273)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24257 witnesses11_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_16 : List ℕ := [31, 229, 971, 1, 2207, 199, 8093, 607, 24281, 71, 3469, 467, 1619, 12143, 163, 0]

private theorem subinterval11_16 {n : ℕ} (hl : 24273 ≤ n) (hu : n < 24289)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24273 witnesses11_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_32 : List ℕ := [227, 347, 2699, 6073, 1429, 4049, 113, 3037, 89, 12149, 11, 0, 1279, 419, 8101, 31]

private theorem subinterval11_32 {n : ℕ} (hl : 24289 ≤ n) (hu : n < 24305)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24289 witnesses11_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_48 : List ℕ := [4861, 4051, 223, 103, 73, 13, 151, 1013, 593, 12157, 1621, 6079, 24317, 193, 293, 1]

private theorem subinterval11_48 {n : ℕ} (hl : 24305 ≤ n) (hu : n < 24321)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24305 witnesses11_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval11 {n : ℕ} (hl : 24257 ≤ n) (hu : n < 24321)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 24273
  · exact subinterval11_0 (by omega) h0 hs
  by_cases h16 : n < 24289
  · exact subinterval11_16 (by omega) h16 hs
  by_cases h32 : n < 24305
  · exact subinterval11_32 (by omega) h32 hs
  exact subinterval11_48 (by omega) hu hs

private def witnesses12_0 : List ℕ := [67, 12161, 1871, 2027, 139, 12163, 53, 3041, 24329, 811, 839, 79, 8111, 2, 157, 1]

private theorem subinterval12_0 {n : ℕ} (hl : 24321 ≤ n) (hu : n < 24337)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24321 witnesses12_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_16 : List ℕ := [24337, 283, 61, 1217, 241, 4057, 2213, 179, 541, 47, 251, 2029, 1873, 487, 8117, 761]

private theorem subinterval12_16 {n : ℕ} (hl : 24337 ≤ n) (hu : n < 24353)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24337 witnesses12_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_32 : List ℕ := [71, 41, 4871, 6089, 353, 641, 24359, 0, 1433, 937, 2707, 6091, 443, 131, 7, 1523]

private theorem subinterval12_32 {n : ℕ} (hl : 24353 ≤ n) (hu : n < 24369)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24353 witnesses12_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_48 : List ℕ := [8123, 2437, 24371, 677, 24373, 1741, 3, 277, 1283, 239, 24379, 53, 43, 167, 659, 127]

private theorem subinterval12_48 {n : ℕ} (hl : 24369 ≤ n) (hu : n < 24385)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24369 witnesses12_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval12 {n : ℕ} (hl : 24321 ≤ n) (hu : n < 24385)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 24337
  · exact subinterval12_0 (by omega) h0 hs
  by_cases h16 : n < 24353
  · exact subinterval12_16 (by omega) h16 hs
  by_cases h32 : n < 24369
  · exact subinterval12_32 (by omega) h32 hs
  exact subinterval12_48 (by omega) hu hs

private def witnesses13_0 : List ℕ := [4877, 137, 739, 67, 1, 271, 24391, 3049, 173, 12197, 41, 107, 787, 1109, 2711, 61]

private theorem subinterval13_0 {n : ℕ} (hl : 24385 ≤ n) (hu : n < 24401)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24385 witnesses13_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_16 : List ℕ := [1877, 83, 1061, 6101, 1627, 12203, 24407, 113, 317, 2441, 103, 359, 24413, 313, 257, 109]

private theorem subinterval13_16 {n : ℕ} (hl : 24401 ≤ n) (hu : n < 24417)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24401 witnesses13_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_32 : List ℕ := [2713, 421, 24419, 37, 24421, 12211, 1163, 71, 977, 59, 1879, 197, 479, 349, 2221, 509]

private theorem subinterval13_32 {n : ℕ} (hl : 24417 ≤ n) (hu : n < 24433)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24417 witnesses13_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_48 : List ℕ := [461, 643, 181, 149, 3491, 4073, 24439, 47, 8147, 101, 24443, 97, 4889, 719, 281, 191]

private theorem subinterval13_48 {n : ℕ} (hl : 24433 ≤ n) (hu : n < 24449)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24433 witnesses13_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval13 {n : ℕ} (hl : 24385 ≤ n) (hu : n < 24449)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 24401
  · exact subinterval13_0 (by omega) h0 hs
  by_cases h16 : n < 24417
  · exact subinterval13_16 (by omega) h16 hs
  by_cases h32 : n < 24433
  · exact subinterval13_32 (by omega) h32 hs
  exact subinterval13_48 (by omega) hu hs

private def witnesses14_0 : List ℕ := [1063, 163, 499, 6113, 11, 12227, 73, 1019, 661, 1747, 263, 1223, 401, 151, 1439, 139]

private theorem subinterval14_0 {n : ℕ} (hl : 24449 ≤ n) (hu : n < 24465)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24449 witnesses14_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_16 : List ℕ := [233, 941, 569, 2039, 24469, 2447, 2719, 23, 24473, 4079, 89, 211, 199, 12239, 269, 0]

private theorem subinterval14_16 {n : ℕ} (hl : 24465 ≤ n) (hu : n < 24481)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24465 witnesses14_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_32 : List ℕ := [24481, 12241, 8161, 6121, 83, 53, 521, 3061, 907, 79, 1289, 157, 3499, 331, 71, 1531]

private theorem subinterval14_32 {n : ℕ} (hl : 24481 ≤ n) (hu : n < 24497)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24481 witnesses14_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_48 : List ℕ := [131, 1361, 24499, 1, 8167, 12251, 229, 1021, 29, 12253, 389, 557, 24509, 43, 193, 383]

private theorem subinterval14_48 {n : ℕ} (hl : 24497 ≤ n) (hu : n < 24513)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24497 witnesses14_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval14 {n : ℕ} (hl : 24449 ≤ n) (hu : n < 24513)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 24465
  · exact subinterval14_0 (by omega) h0 hs
  by_cases h16 : n < 24481
  · exact subinterval14_16 (by omega) h16 hs
  by_cases h32 : n < 24497
  · exact subinterval14_32 (by omega) h32 hs
  exact subinterval14_48 (by omega) hu hs

private def witnesses15_0 : List ℕ := [8171, 103, 4903, 227, 24517, 41, 743, 613, 113, 67, 179, 6131, 109, 12263, 24527, 73]

private theorem subinterval15_0 {n : ℕ} (hl : 24513 ≤ n) (hu : n < 24529)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24513 witnesses15_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_16 : List ℕ := [1291, 223, 37, 6133, 24533, 47, 701, 3067, 8179, 12269, 463, 409, 97, 1753, 101, 59]

private theorem subinterval15_16 {n : ℕ} (hl : 24529 ≤ n) (hu : n < 24545)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24529 witnesses15_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_32 : List ℕ := [4909, 4091, 24547, 17, 167, 491, 24551, 31, 571, 12277, 1637, 877, 1889, 4093, 599, 307]

private theorem subinterval15_32 {n : ℕ} (hl : 24545 ≤ n) (hu : n < 24561)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24545 witnesses15_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_48 : List ℕ := [2729, 12281, 29, 89, 5, 173, 431, 83, 311, 2, 24571, 6143, 8191, 1117, 983, 0]

private theorem subinterval15_48 {n : ℕ} (hl : 24561 ≤ n) (hu : n < 24577)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24561 witnesses15_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval15 {n : ℕ} (hl : 24513 ≤ n) (hu : n < 24577)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 24529
  · exact subinterval15_0 (by omega) h0 hs
  by_cases h16 : n < 24545
  · exact subinterval15_16 (by omega) h16 hs
  by_cases h32 : n < 24561
  · exact subinterval15_32 (by omega) h32 hs
  exact subinterval15_48 (by omega) hu hs

theorem fifteen_support_block_7 {n : ℕ} (hl : 23553 ≤ n) (hu : n < 24577)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 23617
  · exact interval0 (by omega) h0 hs
  by_cases h1 : n < 23681
  · exact interval1 (by omega) h1 hs
  by_cases h2 : n < 23745
  · exact interval2 (by omega) h2 hs
  by_cases h3 : n < 23809
  · exact interval3 (by omega) h3 hs
  by_cases h4 : n < 23873
  · exact interval4 (by omega) h4 hs
  by_cases h5 : n < 23937
  · exact interval5 (by omega) h5 hs
  by_cases h6 : n < 24001
  · exact interval6 (by omega) h6 hs
  by_cases h7 : n < 24065
  · exact interval7 (by omega) h7 hs
  by_cases h8 : n < 24129
  · exact interval8 (by omega) h8 hs
  by_cases h9 : n < 24193
  · exact interval9 (by omega) h9 hs
  by_cases h10 : n < 24257
  · exact interval10 (by omega) h10 hs
  by_cases h11 : n < 24321
  · exact interval11 (by omega) h11 hs
  by_cases h12 : n < 24385
  · exact interval12 (by omega) h12 hs
  by_cases h13 : n < 24449
  · exact interval13 (by omega) h13 hs
  by_cases h14 : n < 24513
  · exact interval14 (by omega) h14 hs
  exact interval15 (by omega) hu hs

end Erdos1160.FiniteRange
