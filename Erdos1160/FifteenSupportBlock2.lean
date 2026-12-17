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

private def witnesses0_0 : List ℕ := [18433, 709, 1229, 419, 179, 439, 18439, 461, 683, 9221, 18443, 53, 31, 401, 43, 1153]

private theorem subinterval0_0 {n : ℕ} (hl : 18433 ≤ n) (hu : n < 18449)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18433 witnesses0_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_16 : List ℕ := [971, 41, 18451, 659, 6151, 9227, 3691, 769, 18457, 839, 293, 71, 18461, 181, 499, 577]

private theorem subinterval0_16 {n : ℕ} (hl : 18449 ≤ n) (hu : n < 18465)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18449 witnesses0_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_32 : List ℕ := [1231, 1319, 313, 0, 73, 1847, 131, 2309, 29, 3079, 739, 149, 2053, 9239, 1087, 0]

private theorem subinterval0_32 {n : ℕ} (hl : 18465 ≤ n) (hu : n < 18481)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18465 witnesses0_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_48 : List ℕ := [18481, 9241, 101, 4621, 3697, 79, 139, 2311, 6163, 5, 11, 67, 18493, 1321, 137, 1]

private theorem subinterval0_48 {n : ℕ} (hl : 18481 ≤ n) (hu : n < 18497)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18481 witnesses0_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval0 {n : ℕ} (hl : 18433 ≤ n) (hu : n < 18497)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 18449
  · exact subinterval0_0 (by omega) h0 hs
  by_cases h16 : n < 18465
  · exact subinterval0_16 (by omega) h16 hs
  by_cases h32 : n < 18481
  · exact subinterval0_32 (by omega) h32 hs
  exact subinterval0_48 (by omega) hu hs

private def witnesses1_0 : List ℕ := [349, 3083, 1423, 37, 881, 11, 18503, 257, 3701, 487, 199, 661, 223, 617, 173, 89]

private theorem subinterval1_0 {n : ℕ} (hl : 18497 ≤ n) (hu : n < 18513)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18497 witnesses1_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_16 : List ℕ := [17, 9257, 7, 1543, 18517, 197, 6173, 463, 18521, 2, 18523, 421, 19, 157, 191, 193]

private theorem subinterval1_16 {n : ℕ} (hl : 18513 ≤ n) (hu : n < 18529)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18513 witnesses1_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_32 : List ℕ := [2647, 109, 71, 113, 431, 3089, 337, 331, 167, 31, 18539, 103, 18541, 127, 883, 61]

private theorem subinterval1_32 {n : ℕ} (hl : 18529 ≤ n) (hu : n < 18545)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18529 witnesses1_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_48 : List ℕ := [3709, 281, 1091, 4637, 229, 53, 1427, 773, 18553, 9277, 1237, 4639, 241, 1031, 277, 0]

private theorem subinterval1_48 {n : ℕ} (hl : 18545 ≤ n) (hu : n < 18561)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18545 witnesses1_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval1 {n : ℕ} (hl : 18497 ≤ n) (hu : n < 18561)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 18513
  · exact subinterval1_0 (by omega) h0 hs
  by_cases h16 : n < 18529
  · exact subinterval1_16 (by omega) h16 hs
  by_cases h32 : n < 18545
  · exact subinterval1_32 (by omega) h32 hs
  exact subinterval1_48 (by omega) hu hs

private def witnesses2_0 : List ℕ := [269, 9281, 977, 0, 79, 9283, 2063, 211, 599, 619, 379, 4643, 151, 251, 743, 0]

private theorem subinterval2_0 {n : ℕ} (hl : 18561 ≤ n) (hu : n < 18577)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18561 witnesses2_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_16 : List ℕ := [1429, 1327, 563, 929, 1093, 163, 18583, 101, 59, 9293, 18587, 1549, 641, 11, 6197, 83]

private theorem subinterval2_16 {n : ℕ} (hl : 18577 ≤ n) (hu : n < 18593)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18577 witnesses2_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_32 : List ℕ := [18593, 1033, 3719, 4649, 6199, 547, 2657, 31, 89, 131, 53, 4651, 5, 443, 809, 1163]

private theorem subinterval2_32 {n : ℕ} (hl : 18593 ≤ n) (hu : n < 18609)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18593 witnesses2_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_48 : List ℕ := [6203, 1861, 503, 47, 2659, 227, 73, 179, 18617, 107, 433, 19, 2069, 9311, 1693, 97]

private theorem subinterval2_48 {n : ℕ} (hl : 18609 ≤ n) (hu : n < 18625)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18609 witnesses2_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval2 {n : ℕ} (hl : 18561 ≤ n) (hu : n < 18625)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 18577
  · exact subinterval2_0 (by omega) h0 hs
  by_cases h16 : n < 18593
  · exact subinterval2_16 (by omega) h16 hs
  by_cases h32 : n < 18609
  · exact subinterval2_32 (by omega) h32 hs
  exact subinterval2_48 (by omega) hu hs

private def witnesses3_0 : List ℕ := [149, 139, 887, 4657, 1433, 23, 601, 137, 6211, 2, 3727, 1553, 18637, 9319, 109, 233]

private theorem subinterval3_0 {n : ℕ} (hl : 18625 ≤ n) (hu : n < 18641)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18625 witnesses3_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_16 : List ℕ := [2663, 239, 181, 79, 113, 9323, 643, 37, 1097, 373, 6217, 4663, 811, 3109, 41, 53]

private theorem subinterval3_16 {n : ℕ} (hl : 18641 ≤ n) (hu : n < 18657)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18641 witnesses3_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_32 : List ℕ := [691, 491, 397, 311, 18661, 43, 6221, 2333, 3733, 61, 1697, 359, 127, 1867, 18671, 389]

private theorem subinterval3_32 {n : ℕ} (hl : 18657 ≤ n) (hu : n < 18673)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18657 witnesses3_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_48 : List ℕ := [263, 9337, 83, 29, 983, 283, 18679, 467, 479, 9341, 157, 173, 101, 9343, 6229, 73]

private theorem subinterval3_48 {n : ℕ} (hl : 18673 ≤ n) (hu : n < 18689)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18673 witnesses3_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval3 {n : ℕ} (hl : 18625 ≤ n) (hu : n < 18689)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 18641
  · exact subinterval3_0 (by omega) h0 hs
  by_cases h16 : n < 18657
  · exact subinterval3_16 (by omega) h16 hs
  by_cases h32 : n < 18673
  · exact subinterval3_32 (by omega) h32 hs
  exact subinterval3_48 (by omega) hu hs

private def witnesses4_0 : List ℕ := [1699, 89, 18691, 4673, 67, 719, 3739, 41, 2671, 9349, 271, 17, 18701, 1039, 317, 167]

private theorem subinterval4_0 {n : ℕ} (hl : 18689 ≤ n) (hu : n < 18705)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18689 witnesses4_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_16 : List ℕ := [43, 199, 1439, 1559, 353, 1871, 11, 2339, 18713, 3119, 197, 4679, 367, 191, 18719, 0]

private theorem subinterval4_16 {n : ℕ} (hl : 18705 ≤ n) (hu : n < 18721)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18705 witnesses4_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_32 : List ℕ := [193, 37, 3, 151, 107, 3121, 307, 2341, 2081, 1873, 18731, 223, 131, 29, 1249, 1171]

private theorem subinterval4_32 {n : ℕ} (hl : 18721 ≤ n) (hu : n < 18737)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18721 witnesses4_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_48 : List ℕ := [457, 347, 2677, 937, 6247, 9371, 18743, 71, 163, 103, 2083, 109, 18749, 2, 1103, 293]

private theorem subinterval4_48 {n : ℕ} (hl : 18737 ≤ n) (hu : n < 18753)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18737 witnesses4_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval4 {n : ℕ} (hl : 18689 ≤ n) (hu : n < 18753)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 18705
  · exact subinterval4_0 (by omega) h0 hs
  by_cases h16 : n < 18721
  · exact subinterval4_16 (by omega) h16 hs
  by_cases h32 : n < 18737
  · exact subinterval4_32 (by omega) h32 hs
  exact subinterval4_48 (by omega) hu hs

private def witnesses5_0 : List ℕ := [47, 9377, 31, 521, 18757, 113, 37, 67, 257, 59, 647, 4691, 139, 853, 383, 1]

private theorem subinterval5_0 {n : ℕ} (hl : 18753 ≤ n) (hu : n < 18769)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18753 witnesses5_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_16 : List ℕ := [1, 1877, 6257, 13, 18773, 149, 751, 2347, 569, 229, 211, 313, 2683, 9391, 2087, 587]

private theorem subinterval5_16 {n : ℕ} (hl : 18769 ≤ n) (hu : n < 18785)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18769 witnesses5_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_32 : List ℕ := [13, 101, 18787, 61, 6263, 1879, 43, 29, 18793, 9397, 179, 127, 18797, 241, 1709, 47]

private theorem subinterval5_32 {n : ℕ} (hl : 18785 ≤ n) (hu : n < 18801)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18785 witnesses5_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_48 : List ℕ := [2089, 79, 18803, 1567, 3761, 9403, 6269, 2351, 2687, 2, 1447, 4703, 6271, 409, 71, 0]

private theorem subinterval5_48 {n : ℕ} (hl : 18801 ≤ n) (hu : n < 18817)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18801 witnesses5_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval5 {n : ℕ} (hl : 18753 ≤ n) (hu : n < 18817)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 18769
  · exact subinterval5_0 (by omega) h0 hs
  by_cases h16 : n < 18785
  · exact subinterval5_16 (by omega) h16 hs
  by_cases h32 : n < 18801
  · exact subinterval5_32 (by omega) h32 hs
  exact subinterval5_48 (by omega) hu hs

private def witnesses6_0 : List ℕ := [607, 2, 41, 941, 59, 3137, 2689, 181, 251, 9413, 281, 523, 991, 269, 6277, 107]

private theorem subinterval6_0 {n : ℕ} (hl : 18817 ≤ n) (hu : n < 18833)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18817 witnesses6_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_16 : List ℕ := [509, 73, 3767, 277, 23, 9419, 18839, 157, 227, 9421, 571, 673, 3769, 349, 401, 31]

private theorem subinterval6_16 {n : ℕ} (hl : 18833 ≤ n) (hu : n < 18849)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18833 witnesses6_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_32 : List ℕ := [103, 29, 2693, 1571, 1109, 857, 419, 2357, 173, 449, 18859, 41, 6287, 9431, 1451, 131]

private theorem subinterval6_32 {n : ℕ} (hl : 18849 ≤ n) (hu : n < 18865)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18849 witnesses6_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_48 : List ℕ := [11, 9433, 331, 89, 18869, 37, 167, 337, 233, 9437, 151, 0, 439, 9439, 31, 59]

private theorem subinterval6_48 {n : ℕ} (hl : 18865 ≤ n) (hu : n < 18881)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18865 witnesses6_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval6 {n : ℕ} (hl : 18817 ≤ n) (hu : n < 18881)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 18833
  · exact subinterval6_0 (by omega) h0 hs
  by_cases h16 : n < 18849
  · exact subinterval6_16 (by omega) h16 hs
  by_cases h32 : n < 18865
  · exact subinterval6_32 (by omega) h32 hs
  exact subinterval6_48 (by omega) hu hs

private def witnesses7_0 : List ℕ := [239, 1049, 821, 4721, 1259, 71, 101, 787, 1453, 1889, 2099, 4723, 2699, 67, 3779, 1181]

private theorem subinterval7_0 {n : ℕ} (hl : 18881 ≤ n) (hu : n < 18897)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18881 witnesses7_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_16 : List ℕ := [6299, 859, 18899, 0, 461, 727, 6301, 139, 199, 137, 73, 163, 191, 31, 18911, 197]

private theorem subinterval7_16 {n : ℕ} (hl : 18897 ≤ n) (hu : n < 18913)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18897 witnesses7_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_32 : List ℕ := [18913, 193, 97, 4729, 18917, 1051, 18919, 1, 53, 9461, 149, 83, 757, 9463, 701, 1]

private theorem subinterval7_32 {n : ℕ} (hl : 18913 ≤ n) (hu : n < 18929)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18913 witnesses7_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_48 : List ℕ := [823, 631, 1721, 4733, 6311, 9467, 541, 263, 653, 557, 107, 947, 47, 41, 997, 37]

private theorem subinterval7_48 {n : ℕ} (hl : 18929 ≤ n) (hu : n < 18945)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18929 witnesses7_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval7 {n : ℕ} (hl : 18881 ≤ n) (hu : n < 18945)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 18897
  · exact subinterval7_0 (by omega) h0 hs
  by_cases h16 : n < 18913
  · exact subinterval7_16 (by omega) h16 hs
  by_cases h32 : n < 18929
  · exact subinterval7_32 (by omega) h32 hs
  exact subinterval7_48 (by omega) hu hs

private def witnesses8_0 : List ℕ := [421, 9473, 18947, 1579, 2707, 379, 6317, 103, 1723, 2, 223, 677, 89, 9479, 18959, 0]

private theorem subinterval8_0 {n : ℕ} (hl : 18945 ≤ n) (hu : n < 18961)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18945 witnesses8_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_16 : List ℕ := [283, 499, 43, 431, 3793, 109, 1459, 2371, 6323, 271, 311, 31, 18973, 179, 23, 593]

private theorem subinterval8_16 {n : ℕ} (hl : 18961 ≤ n) (hu : n < 18977)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18961 witnesses8_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_32 : List ℕ := [2711, 3163, 18979, 73, 37, 9491, 463, 113, 3797, 863, 6329, 101, 1117, 211, 2713, 1187]

private theorem subinterval8_32 {n : ℕ} (hl : 18977 ≤ n) (hu : n < 18993)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18977 witnesses8_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_48 : List ℕ := [487, 9497, 131, 1583, 157, 59, 2111, 1, 19001, 3167, 613, 4751, 181, 43, 229, 0]

private theorem subinterval8_48 {n : ℕ} (hl : 18993 ≤ n) (hu : n < 19009)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 18993 witnesses8_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval8 {n : ℕ} (hl : 18945 ≤ n) (hu : n < 19009)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 18961
  · exact subinterval8_0 (by omega) h0 hs
  by_cases h16 : n < 18977
  · exact subinterval8_16 (by omega) h16 hs
  by_cases h32 : n < 18993
  · exact subinterval8_32 (by omega) h32 hs
  exact subinterval8_48 (by omega) hu hs

private def witnesses9_0 : List ℕ := [19009, 1901, 6337, 1, 19013, 3169, 3803, 2377, 2113, 257, 19, 317, 827, 9511, 373, 41]

private theorem subinterval9_0 {n : ℕ} (hl : 19009 ≤ n) (hu : n < 19025)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19009 witnesses9_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_16 : List ℕ := [761, 151, 359, 71, 6343, 173, 19031, 61, 2719, 307, 47, 4759, 19037, 167, 241, 0]

private theorem subinterval9_16 {n : ℕ} (hl : 19025 ≤ n) (hu : n < 19041)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19025 witnesses9_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_32 : List ℕ := [577, 9521, 139, 1, 293, 107, 907, 2381, 443, 127, 19051, 433, 73, 1361, 103, 397]

private theorem subinterval9_32 {n : ℕ} (hl : 19041 ≤ n) (hu : n < 19057)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19041 witnesses9_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_48 : List ℕ := [59, 733, 6353, 953, 389, 353, 1733, 2383, 41, 9533, 829, 227, 19069, 1907, 163, 149]

private theorem subinterval9_48 {n : ℕ} (hl : 19057 ≤ n) (hu : n < 19073)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19057 witnesses9_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval9 {n : ℕ} (hl : 19009 ≤ n) (hu : n < 19073)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 19025
  · exact subinterval9_0 (by omega) h0 hs
  by_cases h16 : n < 19041
  · exact subinterval9_16 (by omega) h16 hs
  by_cases h32 : n < 19057
  · exact subinterval9_32 (by omega) h32 hs
  exact subinterval9_48 (by omega) hu hs

private def witnesses10_0 : List ℕ := [19073, 11, 109, 251, 6359, 9539, 19079, 53, 19081, 47, 6361, 367, 347, 3181, 19087, 1193]

private theorem subinterval10_0 {n : ℕ} (hl : 19073 ≤ n) (hu : n < 19089)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19073 witnesses10_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_16 : List ℕ := [101, 83, 1123, 43, 313, 9547, 67, 31, 113, 1061, 269, 191, 6367, 9551, 2729, 199]

private theorem subinterval10_16 {n : ℕ} (hl : 19089 ≤ n) (hu : n < 19105)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19089 witnesses10_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_32 : List ℕ := [3821, 233, 193, 281, 197, 2, 659, 2389, 277, 503, 3823, 59, 2731, 79, 6373, 239]

private theorem subinterval10_32 {n : ℕ} (hl : 19105 ≤ n) (hu : n < 19121)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19105 witnesses10_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_48 : List ℕ := [19121, 3187, 1471, 683, 17, 131, 617, 797, 47, 1913, 911, 4783, 53, 1063, 89, 0]

private theorem subinterval10_48 {n : ℕ} (hl : 19121 ≤ n) (hu : n < 19137)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19121 witnesses10_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval10 {n : ℕ} (hl : 19073 ≤ n) (hu : n < 19137)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 19089
  · exact subinterval10_0 (by omega) h0 hs
  by_cases h16 : n < 19105
  · exact subinterval10_16 (by omega) h16 hs
  by_cases h32 : n < 19121
  · exact subinterval10_32 (by omega) h32 hs
  exact subinterval10_48 (by omega) hu hs

private def witnesses11_0 : List ℕ := [6379, 1367, 19139, 0, 19141, 563, 709, 2393, 547, 3191, 467, 4787, 491, 383, 1741, 19]

private theorem subinterval11_0 {n : ℕ} (hl : 19137 ≤ n) (hu : n < 19153)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19137 witnesses11_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_16 : List ℕ := [179, 157, 1277, 4789, 19157, 103, 23, 479, 2129, 67, 19163, 1597, 3833, 7, 6389, 599]

private theorem subinterval11_16 {n : ℕ} (hl : 19153 ≤ n) (hu : n < 19169)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19153 witnesses11_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_32 : List ℕ := [661, 71, 1009, 4793, 83, 9587, 59, 47, 151, 223, 2131, 137, 19181, 139, 19183, 109]

private theorem subinterval11_32 {n : ℕ} (hl : 19169 ≤ n) (hu : n < 19185)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19169 witnesses11_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_48 : List ℕ := [1279, 181, 2741, 41, 619, 101, 6397, 2399, 1129, 457, 349, 4799, 79, 331, 263, 0]

private theorem subinterval11_48 {n : ℕ} (hl : 19185 ≤ n) (hu : n < 19201)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19185 witnesses11_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval11 {n : ℕ} (hl : 19137 ≤ n) (hu : n < 19201)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 19153
  · exact subinterval11_0 (by omega) h0 hs
  by_cases h16 : n < 19169
  · exact subinterval11_16 (by omega) h16 hs
  by_cases h32 : n < 19185
  · exact subinterval11_32 (by omega) h32 hs
  exact subinterval11_48 (by omega) hu hs

private def witnesses12_0 : List ℕ := [211, 9601, 173, 4801, 167, 97, 19207, 1, 337, 113, 19211, 1601, 19213, 739, 61, 1201]

private theorem subinterval12_0 {n : ℕ} (hl : 19201 ≤ n) (hu : n < 19217)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19201 witnesses12_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_16 : List ℕ := [1747, 3203, 19219, 1, 149, 1373, 409, 89, 769, 9613, 29, 23, 67, 641, 19231, 601]

private theorem subinterval12_16 {n : ℕ} (hl : 19217 ≤ n) (hu : n < 19233)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19217 witnesses12_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_32 : List ℕ := [2137, 163, 3847, 229, 19237, 9619, 53, 13, 271, 1069, 2749, 283, 1283, 9623, 1013, 401]

private theorem subinterval12_32 {n : ℕ} (hl : 19233 ≤ n) (hu : n < 19249)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19233 witnesses12_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_48 : List ℕ := [19249, 11, 31, 4813, 1481, 3209, 3851, 83, 131, 9629, 19259, 107, 103, 9631, 6421, 43]

private theorem subinterval12_48 {n : ℕ} (hl : 19249 ≤ n) (hu : n < 19265)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19249 witnesses12_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval12 {n : ℕ} (hl : 19201 ≤ n) (hu : n < 19265)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 19217
  · exact subinterval12_0 (by omega) h0 hs
  by_cases h16 : n < 19233
  · exact subinterval12_16 (by omega) h16 hs
  by_cases h32 : n < 19249
  · exact subinterval12_32 (by omega) h32 hs
  exact subinterval12_48 (by omega) hu hs

private def witnesses13_0 : List ℕ := [3853, 2, 19267, 4817, 2141, 47, 2753, 73, 19273, 419, 257, 79, 521, 17, 1483, 241]

private theorem subinterval13_0 {n : ℕ} (hl : 19265 ≤ n) (hu : n < 19281)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19265 witnesses13_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_16 : List ℕ := [6427, 311, 1753, 1607, 29, 9643, 2143, 2411, 19289, 643, 191, 53, 109, 877, 227, 67]

private theorem subinterval13_16 {n : ℕ} (hl : 19281 ≤ n) (hu : n < 19297)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19281 witnesses13_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_32 : List ℕ := [839, 9649, 919, 193, 19301, 3217, 199, 127, 11, 197, 449, 1609, 19309, 1931, 157, 71]

private theorem subinterval13_32 {n : ℕ} (hl : 19297 ≤ n) (hu : n < 19313)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19297 witnesses13_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_48 : List ℕ := [89, 37, 3863, 439, 137, 743, 19319, 0, 1, 9661, 113, 4831, 773, 3221, 251, 151]

private theorem subinterval13_48 {n : ℕ} (hl : 19313 ≤ n) (hu : n < 19329)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19313 witnesses13_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval13 {n : ℕ} (hl : 19265 ≤ n) (hu : n < 19329)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 19281
  · exact subinterval13_0 (by omega) h0 hs
  by_cases h16 : n < 19297
  · exact subinterval13_16 (by omega) h16 hs
  by_cases h32 : n < 19313
  · exact subinterval13_32 (by omega) h32 hs
  exact subinterval13_48 (by omega) hu hs

private def witnesses14_0 : List ℕ := [379, 1933, 1487, 179, 19333, 1381, 1289, 2417, 317, 293, 233, 967, 307, 509, 23, 0]

private theorem subinterval14_0 {n : ℕ} (hl : 19329 ≤ n) (hu : n < 19345)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19329 witnesses14_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_16 : List ℕ := [73, 569, 6449, 691, 1759, 43, 523, 59, 6451, 9677, 79, 1613, 1489, 9679, 239, 1]

private theorem subinterval14_16 {n : ℕ} (hl : 19345 ≤ n) (hu : n < 19361)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19345 witnesses14_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_32 : List ℕ := [1019, 461, 67, 103, 1291, 421, 181, 269, 2767, 149, 587, 167, 19373, 3229, 1, 173]

private theorem subinterval14_32 {n : ℕ} (hl : 19361 ≤ n) (hu : n < 19377)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19361 witnesses14_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_48 : List ℕ := [2153, 9689, 19379, 17, 19381, 881, 71, 2423, 3877, 359, 19387, 131, 281, 277, 19391, 101]

private theorem subinterval14_48 {n : ℕ} (hl : 19377 ≤ n) (hu : n < 19393)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19377 witnesses14_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval14 {n : ℕ} (hl : 19329 ≤ n) (hu : n < 19393)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 19345
  · exact subinterval14_0 (by omega) h0 hs
  by_cases h16 : n < 19361
  · exact subinterval14_16 (by omega) h16 hs
  by_cases h32 : n < 19377
  · exact subinterval14_32 (by omega) h32 hs
  exact subinterval14_48 (by omega) hu hs

private def witnesses15_0 : List ℕ := [43, 9697, 431, 373, 163, 61, 1021, 97, 223, 109, 19403, 0, 3881, 313, 6469, 1213]

private theorem subinterval15_0 {n : ℕ} (hl : 19393 ≤ n) (hu : n < 19409)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19393 witnesses15_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_16 : List ℕ := [1493, 647, 59, 211, 719, 571, 353, 809, 19417, 73, 6473, 971, 19421, 83, 19423, 607]

private theorem subinterval15_16 {n : ℕ} (hl : 19409 ≤ n) (hu : n < 19425)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19409 witnesses15_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_32 : List ℕ := [37, 883, 19427, 1619, 19429, 67, 127, 347, 19433, 79, 23, 113, 31, 9719, 2777, 0]

private theorem subinterval15_32 {n : ℕ} (hl : 19425 ≤ n) (hu : n < 19441)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19425 witnesses15_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_48 : List ℕ := [19441, 9721, 6481, 4861, 3889, 463, 19447, 13, 2161, 389, 367, 1621, 397, 137, 1297, 19]

private theorem subinterval15_48 {n : ℕ} (hl : 19441 ≤ n) (hu : n < 19457)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19441 witnesses15_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval15 {n : ℕ} (hl : 19393 ≤ n) (hu : n < 19457)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 19409
  · exact subinterval15_0 (by omega) h0 hs
  by_cases h16 : n < 19425
  · exact subinterval15_16 (by omega) h16 hs
  by_cases h32 : n < 19441
  · exact subinterval15_32 (by omega) h32 hs
  exact subinterval15_48 (by omega) hu hs

theorem fifteen_support_block_2 {n : ℕ} (hl : 18433 ≤ n) (hu : n < 19457)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 18497
  · exact interval0 (by omega) h0 hs
  by_cases h1 : n < 18561
  · exact interval1 (by omega) h1 hs
  by_cases h2 : n < 18625
  · exact interval2 (by omega) h2 hs
  by_cases h3 : n < 18689
  · exact interval3 (by omega) h3 hs
  by_cases h4 : n < 18753
  · exact interval4 (by omega) h4 hs
  by_cases h5 : n < 18817
  · exact interval5 (by omega) h5 hs
  by_cases h6 : n < 18881
  · exact interval6 (by omega) h6 hs
  by_cases h7 : n < 18945
  · exact interval7 (by omega) h7 hs
  by_cases h8 : n < 19009
  · exact interval8 (by omega) h8 hs
  by_cases h9 : n < 19073
  · exact interval9 (by omega) h9 hs
  by_cases h10 : n < 19137
  · exact interval10 (by omega) h10 hs
  by_cases h11 : n < 19201
  · exact interval11 (by omega) h11 hs
  by_cases h12 : n < 19265
  · exact interval12 (by omega) h12 hs
  by_cases h13 : n < 19329
  · exact interval13 (by omega) h13 hs
  by_cases h14 : n < 19393
  · exact interval14 (by omega) h14 hs
  exact interval15 (by omega) hu hs

end Erdos1160.FiniteRange
