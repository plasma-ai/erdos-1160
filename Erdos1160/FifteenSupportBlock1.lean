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

private def witnesses0_0 : List ℕ := [829, 1741, 757, 1451, 1583, 8707, 43, 311, 17417, 2903, 17419, 67, 5807, 281, 131, 0]

private theorem subinterval0_0 {n : ℕ} (hl : 17409 ≤ n) (hu : n < 17425)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17409 witnesses0_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_16 : List ℕ := [41, 8713, 157, 4357, 601, 83, 17431, 2179, 149, 379, 317, 1453, 53, 8719, 5813, 109]

private theorem subinterval0_16 {n : ℕ} (hl : 17425 ≤ n) (hu : n < 17441)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17425 witnesses0_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_32 : List ℕ := [163, 2, 17443, 89, 1163, 61, 239, 727, 17449, 349, 277, 4363, 563, 2909, 3491, 1091]

private theorem subinterval0_32 {n : ℕ} (hl : 17441 ≤ n) (hu : n < 17457)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17441 witnesses0_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_48 : List ℕ := [11, 43, 79, 97, 919, 8731, 5821, 59, 499, 71, 17467, 397, 647, 1747, 17471, 0]

private theorem subinterval0_48 {n : ℕ} (hl : 17457 ≤ n) (hu : n < 17473)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17457 witnesses0_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval0 {n : ℕ} (hl : 17409 ≤ n) (hu : n < 17473)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 17425
  · exact subinterval0_0 (by omega) h0 hs
  by_cases h16 : n < 17441
  · exact subinterval0_16 (by omega) h16 hs
  by_cases h32 : n < 17457
  · exact subinterval0_32 (by omega) h32 hs
  exact subinterval0_48 (by omega) hu hs

private def witnesses1_0 : List ℕ := [173, 8737, 233, 257, 17477, 971, 227, 23, 5827, 8741, 17483, 47, 269, 1249, 67, 1093]

private theorem subinterval1_0 {n : ℕ} (hl : 17473 ≤ n) (hu : n < 17489)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17473 witnesses1_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_16 : List ℕ := [17489, 53, 17491, 4373, 17, 8747, 3499, 1, 17497, 673, 307, 1, 43, 2917, 761, 547]

private theorem subinterval1_16 {n : ℕ} (hl : 17489 ≤ n) (hu : n < 17505)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17489 witnesses1_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_32 : List ℕ := [389, 8753, 61, 1459, 17509, 103, 449, 199, 211, 139, 113, 151, 5839, 461, 17519, 73]

private theorem subinterval1_32 {n : ℕ} (hl : 17505 ≤ n) (hu : n < 17521)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17505 witnesses1_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_48 : List ℕ := [2503, 8761, 59, 337, 701, 127, 1031, 313, 5843, 1753, 373, 487, 197, 797, 167, 137]

private theorem subinterval1_48 {n : ℕ} (hl : 17521 ≤ n) (hu : n < 17537)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17521 witnesses1_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval1 {n : ℕ} (hl : 17473 ≤ n) (hu : n < 17537)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 17489
  · exact subinterval1_0 (by omega) h0 hs
  by_cases h16 : n < 17505
  · exact subinterval1_16 (by omega) h16 hs
  by_cases h32 : n < 17521
  · exact subinterval1_32 (by omega) h32 hs
  exact subinterval1_48 (by omega) hu hs

private def witnesses2_0 : List ℕ := [71, 79, 17539, 877, 1949, 179, 331, 43, 29, 283, 5849, 107, 109, 2, 17551, 1097]

private theorem subinterval2_0 {n : ℕ} (hl : 17537 ≤ n) (hu : n < 17553)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17537 witnesses2_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_16 : List ℕ := [5851, 131, 3511, 0, 181, 8779, 1951, 439, 1033, 2927, 193, 4391, 1171, 8783, 1597, 61]

private theorem subinterval2_16 {n : ℕ} (hl : 17553 ≤ n) (hu : n < 17569)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17553 witnesses2_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_32 : List ℕ := [17569, 251, 5857, 191, 17573, 101, 37, 1, 7, 47, 17579, 293, 17581, 149, 5861, 157]

private theorem subinterval2_32 {n : ℕ} (hl : 17569 ≤ n) (hu : n < 17585)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17569 witnesses2_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_48 : List ℕ := [3517, 977, 409, 4397, 41, 1759, 359, 733, 241, 463, 23, 83, 17597, 419, 17599, 0]

private theorem subinterval2_48 {n : ℕ} (hl : 17585 ≤ n) (hu : n < 17601)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17585 witnesses2_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval2 {n : ℕ} (hl : 17537 ≤ n) (hu : n < 17601)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 17553
  · exact subinterval2_0 (by omega) h0 hs
  by_cases h16 : n < 17569
  · exact subinterval2_16 (by omega) h16 hs
  by_cases h32 : n < 17585
  · exact subinterval2_32 (by omega) h32 hs
  exact subinterval2_48 (by omega) hu hs

private def witnesses3_0 : List ℕ := [5867, 677, 607, 163, 503, 8803, 5869, 71, 17609, 587, 1601, 37, 103, 8807, 271, 367]

private theorem subinterval3_0 {n : ℕ} (hl : 17601 ≤ n) (hu : n < 17617)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17601 witnesses3_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_16 : List ℕ := [223, 383, 839, 881, 263, 89, 17623, 2203, 47, 1259, 17627, 113, 61, 43, 653, 29]

private theorem subinterval3_16 {n : ℕ} (hl : 17617 ≤ n) (hu : n < 17633)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17617 witnesses3_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_32 : List ℕ := [229, 2939, 3527, 4409, 5879, 8819, 569, 0, 59, 8821, 5881, 401, 3529, 173, 2521, 1103]

private theorem subinterval3_32 {n : ℕ} (hl : 17633 ≤ n) (hu : n < 17649)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17633 witnesses3_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_48 : List ℕ := [53, 353, 929, 1471, 139, 97, 107, 2207, 17657, 109, 17659, 883, 3, 8831, 1039, 1]

private theorem subinterval3_48 {n : ℕ} (hl : 17649 ≤ n) (hu : n < 17665)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17649 witnesses3_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval3 {n : ℕ} (hl : 17601 ≤ n) (hu : n < 17665)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 17617
  · exact subinterval3_0 (by omega) h0 hs
  by_cases h16 : n < 17633
  · exact subinterval3_16 (by omega) h16 hs
  by_cases h32 : n < 17649
  · exact subinterval3_32 (by omega) h32 hs
  exact subinterval3_48 (by omega) hu hs

private def witnesses4_0 : List ℕ := [3533, 73, 151, 631, 17669, 31, 431, 1, 137, 8837, 101, 491, 1607, 8839, 83, 0]

private theorem subinterval4_0 {n : ℕ} (hl : 17665 ≤ n) (hu : n < 17681)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17665 witnesses4_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_16 : List ℕ := [17681, 421, 17683, 4421, 131, 239, 769, 67, 1, 61, 5897, 4423, 1361, 983, 3539, 79]

private theorem subinterval4_16 {n : ℕ} (hl : 17681 ≤ n) (hu : n < 17697)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17681 witnesses4_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_32 : List ℕ := [347, 8849, 1609, 59, 571, 167, 281, 2213, 3541, 227, 17707, 233, 5903, 2, 199, 41]

private theorem subinterval4_32 {n : ℕ} (hl : 17697 ≤ n) (hu : n < 17713)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17697 witnesses4_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_48 : List ℕ := [17713, 521, 1181, 103, 2531, 2953, 47, 443, 179, 8861, 479, 211, 709, 8863, 311, 277]

private theorem subinterval4_48 {n : ℕ} (hl : 17713 ≤ n) (hu : n < 17729)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17713 witnesses4_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval4 {n : ℕ} (hl : 17665 ≤ n) (hu : n < 17729)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 17681
  · exact subinterval4_0 (by omega) h0 hs
  by_cases h16 : n < 17697
  · exact subinterval4_16 (by omega) h16 hs
  by_cases h32 : n < 17713
  · exact subinterval4_32 (by omega) h32 hs
  exact subinterval4_48 (by omega) hu hs

private def witnesses5_0 : List ℕ := [17729, 197, 149, 31, 257, 8867, 3547, 739, 17737, 181, 73, 887, 157, 2957, 1613, 1109]

private theorem subinterval5_0 {n : ℕ} (hl : 17729 ≤ n) (hu : n < 17745)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17729 witnesses5_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_16 : List ℕ := [5, 467, 17747, 29, 17749, 71, 97, 317, 433, 269, 67, 193, 1973, 683, 59, 37]

private theorem subinterval5_16 {n : ℕ} (hl : 17745 ≤ n) (hu : n < 17761)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17745 witnesses5_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_32 : List ℕ := [17761, 107, 191, 4441, 19, 2, 163, 2221, 5923, 1777, 1367, 1481, 2539, 8887, 79, 101]

private theorem subinterval5_32 {n : ℕ} (hl : 17761 ≤ n) (hu : n < 17777)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17761 witnesses5_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_48 : List ℕ := [613, 2963, 773, 127, 5927, 523, 17783, 0, 3557, 8893, 3, 4447, 17789, 593, 17791, 139]

private theorem subinterval5_48 {n : ℕ} (hl : 17777 ≤ n) (hu : n < 17793)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17777 witnesses5_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval5 {n : ℕ} (hl : 17729 ≤ n) (hu : n < 17793)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 17745
  · exact subinterval5_0 (by omega) h0 hs
  by_cases h16 : n < 17761
  · exact subinterval5_16 (by omega) h16 hs
  by_cases h32 : n < 17777
  · exact subinterval5_32 (by omega) h32 hs
  exact subinterval5_48 (by omega) hu hs

private def witnesses6_0 : List ℕ := [659, 41, 3559, 1483, 13, 809, 349, 89, 2543, 43, 937, 4451, 1187, 307, 17807, 53]

private theorem subinterval6_0 {n : ℕ} (hl : 17793 ≤ n) (hu : n < 17809)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17793 witnesses6_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_16 : List ℕ := [1619, 137, 1979, 73, 379, 2969, 509, 131, 5939, 151, 173, 0, 251, 67, 457, 557]

private theorem subinterval6_16 {n : ℕ} (hl : 17809 ≤ n) (hu : n < 17825)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17809 witnesses6_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_32 : List ℕ := [31, 2971, 17827, 4457, 283, 1783, 1621, 743, 1049, 241, 41, 1, 17837, 991, 17839, 223]

private theorem subinterval6_32 {n : ℕ} (hl : 17825 ≤ n) (hu : n < 17841)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17825 witnesses6_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_48 : List ℕ := [313, 811, 2549, 1487, 83, 8923, 661, 97, 1373, 2, 17851, 4463, 541, 113, 3571, 0]

private theorem subinterval6_48 {n : ℕ} (hl : 17841 ≤ n) (hu : n < 17857)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17841 witnesses6_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval6 {n : ℕ} (hl : 17793 ≤ n) (hu : n < 17857)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 17809
  · exact subinterval6_0 (by omega) h0 hs
  by_cases h16 : n < 17825
  · exact subinterval6_16 (by omega) h16 hs
  by_cases h32 : n < 17841
  · exact subinterval6_32 (by omega) h32 hs
  exact subinterval6_48 (by omega) hu hs

private def witnesses7_0 : List ℕ := [2551, 8929, 5953, 19, 337, 229, 17863, 11, 397, 8933, 1051, 1489, 167, 1787, 37, 1117]

private theorem subinterval7_0 {n : ℕ} (hl : 17857 ≤ n) (hu : n < 17873)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17857 witnesses7_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_16 : List ℕ := [293, 331, 13, 109, 101, 1277, 941, 149, 17881, 8941, 1987, 263, 73, 271, 577, 43]

private theorem subinterval7_16 {n : ℕ} (hl : 17873 ≤ n) (hu : n < 17889)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17873 witnesses7_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_32 : List ℕ := [89, 1789, 17891, 71, 617, 389, 1193, 2237, 1627, 157, 2557, 179, 17, 8951, 17903, 373]

private theorem subinterval7_32 {n : ℕ} (hl : 17889 ≤ n) (hu : n < 17905)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17889 witnesses7_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_48 : List ℕ := [3581, 1279, 127, 37, 17909, 199, 17911, 2239, 853, 53, 3583, 1493, 41, 31, 181, 0]

private theorem subinterval7_48 {n : ℕ} (hl : 17905 ≤ n) (hu : n < 17921)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17905 witnesses7_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval7 {n : ℕ} (hl : 17857 ≤ n) (hu : n < 17921)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 17873
  · exact subinterval7_0 (by omega) h0 hs
  by_cases h16 : n < 17889
  · exact subinterval7_16 (by omega) h16 hs
  by_cases h32 : n < 17905
  · exact subinterval7_32 (by omega) h32 hs
  exact subinterval7_48 (by omega) hu hs

private def witnesses8_0 : List ℕ := [17921, 103, 17923, 4481, 239, 8963, 197, 83, 17929, 163, 139, 4483, 227, 61, 211, 59]

private theorem subinterval8_0 {n : ℕ} (hl : 17921 ≤ n) (hu : n < 17937)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17921 witnesses8_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_16 : List ℕ := [1993, 8969, 17939, 23, 233, 8971, 5981, 2243, 97, 997, 137, 641, 193, 359, 619, 0]

private theorem subinterval8_16 {n : ℕ} (hl : 17937 ≤ n) (hu : n < 17953)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17937 witnesses8_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_32 : List ℕ := [1381, 191, 19, 1, 17957, 73, 17959, 449, 5987, 1283, 71, 499, 3593, 691, 113, 1123]

private theorem subinterval8_32 {n : ℕ} (hl : 17953 ≤ n) (hu : n < 17969)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17953 witnesses8_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_48 : List ℕ := [151, 599, 17971, 4493, 1997, 43, 719, 107, 17977, 101, 461, 31, 17981, 37, 367, 281]

private theorem subinterval8_48 {n : ℕ} (hl : 17969 ≤ n) (hu : n < 17985)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17969 witnesses8_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval8 {n : ℕ} (hl : 17921 ≤ n) (hu : n < 17985)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 17937
  · exact subinterval8_0 (by omega) h0 hs
  by_cases h16 : n < 17953
  · exact subinterval8_16 (by omega) h16 hs
  by_cases h32 : n < 17969
  · exact subinterval8_32 (by omega) h32 hs
  exact subinterval8_48 (by omega) hu hs

private def witnesses9_0 : List ℕ := [109, 17, 17987, 1499, 17989, 257, 1999, 173, 947, 2999, 61, 409, 857, 8999, 439, 0]

private theorem subinterval9_0 {n : ℕ} (hl : 17985 ≤ n) (hu : n < 18001)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17985 witnesses9_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_16 : List ℕ := [383, 9001, 353, 643, 277, 3001, 1637, 2251, 29, 1801, 83, 79, 18013, 9007, 1201, 563]

private theorem subinterval9_16 {n : ℕ} (hl : 18001 ≤ n) (hu : n < 18017)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18001 witnesses9_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_32 : List ℕ := [419, 11, 487, 53, 6007, 9011, 269, 751, 103, 9013, 2003, 4507, 149, 601, 73, 0]

private theorem subinterval9_32 {n : ℕ} (hl : 18017 ≤ n) (hu : n < 18033)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18017 witnesses9_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_48 : List ℕ := [6011, 127, 3607, 167, 1061, 311, 859, 41, 18041, 97, 18043, 347, 401, 1289, 18047, 0]

private theorem subinterval9_48 {n : ℕ} (hl : 18033 ≤ n) (hu : n < 18049)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18033 witnesses9_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval9 {n : ℕ} (hl : 17985 ≤ n) (hu : n < 18049)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 18001
  · exact subinterval9_0 (by omega) h0 hs
  by_cases h16 : n < 18017
  · exact subinterval9_16 (by omega) h16 hs
  by_cases h32 : n < 18033
  · exact subinterval9_32 (by omega) h32 hs
  exact subinterval9_48 (by omega) hu hs

private def witnesses10_0 : List ℕ := [18049, 2, 547, 4513, 2579, 59, 157, 61, 463, 9029, 18059, 43, 18061, 821, 223, 1129]

private theorem subinterval10_0 {n : ℕ} (hl : 18049 ≤ n) (hu : n < 18065)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18049 witnesses10_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_16 : List ℕ := [3613, 3011, 89, 4517, 317, 139, 1063, 251, 53, 1291, 241, 4519, 18077, 131, 179, 113]

private theorem subinterval10_16 {n : ℕ} (hl : 18065 ≤ n) (hu : n < 18081)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18065 witnesses10_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_32 : List ℕ := [41, 9041, 107, 137, 3617, 9043, 6029, 17, 18089, 2, 229, 4523, 163, 109, 47, 29]

private theorem subinterval10_32 {n : ℕ} (hl : 18081 ≤ n) (hu : n < 18097)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18081 witnesses10_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_48 : List ℕ := [18097, 9049, 2011, 181, 787, 431, 421, 73, 71, 823, 953, 503, 199, 1811, 6037, 283]

private theorem subinterval10_48 {n : ℕ} (hl : 18097 ≤ n) (hu : n < 18113)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18097 witnesses10_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval10 {n : ℕ} (hl : 18049 ≤ n) (hu : n < 18113)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 18065
  · exact subinterval10_0 (by omega) h0 hs
  by_cases h16 : n < 18081
  · exact subinterval10_16 (by omega) h16 hs
  by_cases h32 : n < 18097
  · exact subinterval10_32 (by omega) h32 hs
  exact subinterval10_48 (by omega) hu hs

private def witnesses11_0 : List ℕ := [307, 3019, 3623, 647, 61, 9059, 18119, 151, 18121, 41, 863, 197, 29, 53, 18127, 103]

private theorem subinterval11_0 {n : ℕ} (hl : 18113 ≤ n) (hu : n < 18129)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18113 witnesses11_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_16 : List ℕ := [6043, 37, 18131, 1511, 18133, 9067, 31, 2267, 2591, 3023, 97, 907, 6047, 193, 18143, 0]

private theorem subinterval11_16 {n : ℕ} (hl : 18129 ≤ n) (hu : n < 18145)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18129 witnesses11_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_32 : List ℕ := [191, 211, 263, 349, 18149, 2, 2593, 2269, 2017, 313, 3631, 89, 271, 1297, 6053, 227]

private theorem subinterval11_32 {n : ℕ} (hl : 18145 ≤ n) (hu : n < 18161)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18145 witnesses11_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_48 : List ℕ := [127, 1009, 443, 239, 173, 293, 491, 757, 18169, 79, 673, 59, 1069, 233, 727, 71]

private theorem subinterval11_48 {n : ℕ} (hl : 18161 ≤ n) (hu : n < 18177)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18161 witnesses11_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval11 {n : ℕ} (hl : 18113 ≤ n) (hu : n < 18177)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 18129
  · exact subinterval11_0 (by omega) h0 hs
  by_cases h16 : n < 18145
  · exact subinterval11_16 (by omega) h16 hs
  by_cases h32 : n < 18161
  · exact subinterval11_32 (by omega) h32 hs
  exact subinterval11_48 (by omega) hu hs

private def witnesses12_0 : List ℕ := [83, 149, 53, 101, 18181, 9091, 29, 2273, 3637, 433, 1399, 4547, 47, 107, 18191, 379]

private theorem subinterval12_0 {n : ℕ} (hl : 18177 ≤ n) (hu : n < 18193)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18177 witnesses12_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_16 : List ℕ := [113, 827, 1213, 4549, 587, 337, 18199, 1, 6067, 479, 167, 41, 331, 9103, 7, 569]

private theorem subinterval12_16 {n : ℕ} (hl : 18193 ≤ n) (hu : n < 18209)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18193 witnesses12_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_32 : List ℕ := [139, 607, 18211, 157, 467, 1301, 3643, 0, 18217, 9109, 6073, 911, 137, 3037, 18223, 17]

private theorem subinterval12_32 {n : ℕ} (hl : 18209 ≤ n) (hu : n < 18225)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18209 witnesses12_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_48 : List ℕ := [1, 701, 1657, 31, 18229, 1823, 103, 53, 18233, 1013, 521, 97, 6079, 829, 61, 0]

private theorem subinterval12_48 {n : ℕ} (hl : 18225 ≤ n) (hu : n < 18241)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18225 witnesses12_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval12 {n : ℕ} (hl : 18177 ≤ n) (hu : n < 18241)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 18193
  · exact subinterval12_0 (by omega) h0 hs
  by_cases h16 : n < 18209
  · exact subinterval12_16 (by omega) h16 hs
  by_cases h32 : n < 18225
  · exact subinterval12_32 (by omega) h32 hs
  exact subinterval12_48 (by omega) hu hs

private def witnesses13_0 : List ℕ := [37, 1303, 2027, 4561, 89, 3041, 257, 2281, 79, 73, 18251, 0, 18253, 9127, 1217, 163]

private theorem subinterval13_0 {n : ℕ} (hl : 18241 ≤ n) (hu : n < 18257)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18241 witnesses13_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_16 : List ℕ := [18257, 179, 19, 83, 2029, 397, 2609, 761, 281, 9133, 6089, 4567, 18269, 2, 151, 571]

private theorem subinterval13_16 {n : ℕ} (hl : 18257 ≤ n) (hu : n < 18273)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18257 witnesses13_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_32 : List ℕ := [6091, 9137, 43, 1523, 373, 37, 677, 457, 181, 277, 389, 653, 53, 223, 18287, 127]

private theorem subinterval13_32 {n : ℕ} (hl : 18273 ≤ n) (hu : n < 18289)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18273 witnesses13_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_48 : List ℕ := [18289, 59, 67, 269, 1663, 3049, 3659, 2287, 107, 1307, 631, 61, 18301, 9151, 6101, 11]

private theorem subinterval13_48 {n : ℕ} (hl : 18289 ≤ n) (hu : n < 18305)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18289 witnesses13_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval13 {n : ℕ} (hl : 18241 ≤ n) (hu : n < 18305)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 18257
  · exact subinterval13_0 (by omega) h0 hs
  by_cases h16 : n < 18273
  · exact subinterval13_16 (by omega) h16 hs
  by_cases h32 : n < 18289
  · exact subinterval13_32 (by omega) h32 hs
  exact subinterval13_48 (by omega) hu hs

private def witnesses14_0 : List ℕ := [523, 113, 18307, 199, 359, 1831, 18311, 109, 18313, 9157, 37, 241, 1409, 71, 2617, 229]

private theorem subinterval14_0 {n : ℕ} (hl : 18305 ≤ n) (hu : n < 18321)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18305 witnesses14_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_16 : List ℕ := [197, 9161, 251, 509, 733, 17, 149, 79, 18329, 47, 797, 4583, 97, 103, 193, 191]

private theorem subinterval14_16 {n : ℕ} (hl : 18321 ≤ n) (hu : n < 18337)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18321 witnesses14_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_32 : List ℕ := [1667, 173, 6113, 131, 18341, 1019, 83, 2293, 1223, 9173, 2621, 139, 311, 367, 2039, 37]

private theorem subinterval14_32 {n : ℕ} (hl : 18337 ≤ n) (hu : n < 18353)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18337 witnesses14_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_48 : List ℕ := [18353, 23, 3671, 353, 211, 137, 1669, 0, 61, 9181, 6121, 4591, 3673, 3061, 18367, 41]

private theorem subinterval14_48 {n : ℕ} (hl : 18353 ≤ n) (hu : n < 18369)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18353 witnesses14_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval14 {n : ℕ} (hl : 18305 ≤ n) (hu : n < 18369)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 18321
  · exact subinterval14_0 (by omega) h0 hs
  by_cases h16 : n < 18337
  · exact subinterval14_16 (by omega) h16 hs
  by_cases h32 : n < 18353
  · exact subinterval14_32 (by omega) h32 hs
  exact subinterval14_48 (by omega) hu hs

private def witnesses15_0 : List ℕ := [157, 167, 18371, 1531, 967, 9187, 3, 2297, 47, 1021, 18379, 919, 557, 101, 593, 383]

private theorem subinterval15_0 {n : ℕ} (hl : 18369 ≤ n) (hu : n < 18385)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18369 witnesses15_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_16 : List ℕ := [3677, 317, 227, 4597, 71, 613, 347, 19, 6131, 541, 283, 73, 18397, 9199, 6133, 23]

private theorem subinterval15_16 {n : ℕ} (hl : 18385 ≤ n) (hu : n < 18401)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18385 witnesses15_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_32 : List ℕ := [18401, 3067, 239, 107, 409, 9203, 233, 59, 449, 263, 17, 4603, 18413, 31, 127, 1151]

private theorem subinterval15_32 {n : ℕ} (hl : 18401 ≤ n) (hu : n < 18417)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18401 witnesses15_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_48 : List ℕ := [877, 9209, 163, 307, 109, 151, 89, 47, 67, 83, 18427, 271, 6143, 97, 2633, 0]

private theorem subinterval15_48 {n : ℕ} (hl : 18417 ≤ n) (hu : n < 18433)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18417 witnesses15_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval15 {n : ℕ} (hl : 18369 ≤ n) (hu : n < 18433)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 18385
  · exact subinterval15_0 (by omega) h0 hs
  by_cases h16 : n < 18401
  · exact subinterval15_16 (by omega) h16 hs
  by_cases h32 : n < 18417
  · exact subinterval15_32 (by omega) h32 hs
  exact subinterval15_48 (by omega) hu hs

theorem fifteen_support_block_1 {n : ℕ} (hl : 17409 ≤ n) (hu : n < 18433)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 17473
  · exact interval0 (by omega) h0 hs
  by_cases h1 : n < 17537
  · exact interval1 (by omega) h1 hs
  by_cases h2 : n < 17601
  · exact interval2 (by omega) h2 hs
  by_cases h3 : n < 17665
  · exact interval3 (by omega) h3 hs
  by_cases h4 : n < 17729
  · exact interval4 (by omega) h4 hs
  by_cases h5 : n < 17793
  · exact interval5 (by omega) h5 hs
  by_cases h6 : n < 17857
  · exact interval6 (by omega) h6 hs
  by_cases h7 : n < 17921
  · exact interval7 (by omega) h7 hs
  by_cases h8 : n < 17985
  · exact interval8 (by omega) h8 hs
  by_cases h9 : n < 18049
  · exact interval9 (by omega) h9 hs
  by_cases h10 : n < 18113
  · exact interval10 (by omega) h10 hs
  by_cases h11 : n < 18177
  · exact interval11 (by omega) h11 hs
  by_cases h12 : n < 18241
  · exact interval12 (by omega) h12 hs
  by_cases h13 : n < 18305
  · exact interval13 (by omega) h13 hs
  by_cases h14 : n < 18369
  · exact interval14 (by omega) h14 hs
  exact interval15 (by omega) hu hs

end Erdos1160.FiniteRange
