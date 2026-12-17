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

private def witnesses0_0 : List ℕ := [643, 79, 709, 223, 27653, 419, 5531, 3457, 439, 13829, 1627, 461, 199, 13831, 9221, 19]

private theorem subinterval0_0 {n : ℕ} (hl : 27649 ≤ n) (hu : n < 27665)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27649 witnesses0_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_16 : List ℕ := [503, 53, 379, 6917, 401, 2767, 67, 1153, 27673, 137, 41, 37, 2129, 659, 311, 173]

private theorem subinterval0_16 {n : ℕ} (hl : 27665 ≤ n) (hu : n < 27681)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27665 witnesses0_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_32 : List ℕ := [9227, 13841, 47, 769, 113, 127, 839, 3461, 27689, 71, 27691, 43, 181, 227, 191, 577]

private theorem subinterval0_32 {n : ℕ} (hl : 27681 ≤ n) (hu : n < 27697)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27681 witnesses0_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_48 : List ℕ := [27697, 1259, 1319, 277, 27701, 19, 2131, 3463, 1847, 1979, 269, 2309, 229, 163, 3079, 433]

private theorem subinterval0_48 {n : ℕ} (hl : 27697 ≤ n) (hu : n < 27713)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27697 witnesses0_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval0 {n : ℕ} (hl : 27649 ≤ n) (hu : n < 27713)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 27665
  · exact subinterval0_0 (by omega) h0 hs
  by_cases h16 : n < 27681
  · exact subinterval0_16 (by omega) h16 hs
  by_cases h32 : n < 27697
  · exact subinterval0_32 (by omega) h32 hs
  exact subinterval0_48 (by omega) hu hs

private def witnesses1_0 : List ℕ := [107, 149, 241, 41, 9239, 13859, 523, 0, 1459, 167, 9241, 239, 1109, 4621, 233, 1733]

private theorem subinterval1_0 {n : ℕ} (hl : 27713 ≤ n) (hu : n < 27729)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27713 witnesses1_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_16 : List ℕ := [79, 59, 2521, 2311, 27733, 283, 5, 3467, 27737, 67, 27739, 73, 1321, 97, 27743, 1]

private theorem subinterval1_16 {n : ℕ} (hl : 27729 ≤ n) (hu : n < 27745)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27729 witnesses1_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_32 : List ℕ := [179, 13873, 3083, 991, 27749, 2, 27751, 3469, 11, 13877, 61, 257, 677, 13879, 487, 347]

private theorem subinterval1_32 {n : ℕ} (hl : 27745 ≤ n) (hu : n < 27761)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27745 witnesses1_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_48 : List ℕ := [71, 661, 27763, 631, 617, 13883, 27767, 89, 3967, 2777, 9257, 131, 27773, 1543, 101, 1]

private theorem subinterval1_48 {n : ℕ} (hl : 27761 ≤ n) (hu : n < 27777)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27761 witnesses1_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval1 {n : ℕ} (hl : 27713 ≤ n) (hu : n < 27777)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 27729
  · exact subinterval1_0 (by omega) h0 hs
  by_cases h16 : n < 27745
  · exact subinterval1_16 (by omega) h16 hs
  by_cases h32 : n < 27761
  · exact subinterval1_32 (by omega) h32 hs
  exact subinterval1_48 (by omega) hu hs

private def witnesses2_0 : List ℕ := [197, 43, 27779, 463, 2137, 479, 1, 151, 5557, 421, 751, 6947, 157, 397, 27791, 193]

private theorem subinterval2_0 {n : ℕ} (hl : 27777 ≤ n) (hu : n < 27793)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27777 witnesses2_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_16 : List ℕ := [27793, 1069, 109, 6949, 11, 113, 27799, 139, 3089, 13901, 27803, 331, 83, 13903, 31, 79]

private theorem subinterval2_16 {n : ℕ} (hl : 27793 ≤ n) (hu : n < 27809)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27793 witnesses2_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_32 : List ℕ := [27809, 103, 137, 409, 127, 13907, 5563, 61, 27817, 1987, 281, 107, 647, 4637, 27823, 47]

private theorem subinterval2_32 {n : ℕ} (hl : 27809 ≤ n) (hu : n < 27825)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27809 witnesses2_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_48 : List ℕ := [53, 13913, 27827, 773, 1637, 23, 9277, 71, 2141, 4639, 293, 6959, 1031, 449, 97, 0]

private theorem subinterval2_48 {n : ℕ} (hl : 27825 ≤ n) (hu : n < 27841)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27825 witnesses2_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval2 {n : ℕ} (hl : 27777 ≤ n) (hu : n < 27841)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 27793
  · exact subinterval2_0 (by omega) h0 hs
  by_cases h16 : n < 27809
  · exact subinterval2_16 (by omega) h16 hs
  by_cases h32 : n < 27825
  · exact subinterval2_32 (by omega) h32 hs
  exact subinterval2_48 (by omega) hu hs

private def witnesses3_0 : List ℕ := [2531, 13921, 9281, 6961, 5569, 2, 27847, 1, 9283, 557, 27851, 211, 173, 733, 619, 1741]

private theorem subinterval3_0 {n : ℕ} (hl : 27841 ≤ n) (hu : n < 27857)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27841 witnesses3_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_16 : List ℕ := [313, 4643, 2143, 199, 251, 13931, 149, 0, 5573, 13933, 1327, 6967, 29, 929, 593, 67]

private theorem subinterval3_16 {n : ℕ} (hl : 27857 ≤ n) (hu : n < 27873)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27857 witnesses3_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_32 : List ℕ := [163, 181, 223, 101, 457, 263, 9293, 41, 569, 1549, 27883, 6971, 5, 191, 353, 0]

private theorem subinterval3_32 {n : ℕ} (hl : 27873 ≤ n) (hu : n < 27889)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27873 witnesses3_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_48 : List ℕ := [1, 2789, 1033, 367, 27893, 4649, 797, 317, 547, 37, 1213, 31, 27901, 1993, 131, 109]

private theorem subinterval3_48 {n : ℕ} (hl : 27889 ≤ n) (hu : n < 27905)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27889 witnesses3_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval3 {n : ℕ} (hl : 27841 ≤ n) (hu : n < 27905)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 27857
  · exact subinterval3_0 (by omega) h0 hs
  by_cases h16 : n < 27873
  · exact subinterval3_16 (by omega) h16 hs
  by_cases h32 : n < 27889
  · exact subinterval3_32 (by omega) h32 hs
  exact subinterval3_48 (by omega) hu hs

private def witnesses4_0 : List ℕ := [5581, 4651, 59, 6977, 443, 2791, 113, 1163, 271, 821, 1861, 997, 27917, 47, 27919, 349]

private theorem subinterval4_0 {n : ℕ} (hl : 27905 ≤ n) (hu : n < 27921)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27905 witnesses4_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_16 : List ℕ := [227, 607, 3989, 179, 1117, 13963, 107, 3491, 2539, 19, 53, 6983, 9311, 13967, 151, 97]

private theorem subinterval4_16 {n : ℕ} (hl : 27921 ≤ n) (hu : n < 27937)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27921 witnesses4_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_32 : List ℕ := [307, 229, 139, 127, 27941, 4657, 27943, 499, 23, 157, 27947, 137, 1471, 43, 3, 1747]

private theorem subinterval4_32 {n : ℕ} (hl : 27937 ≤ n) (hu : n < 27953)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27937 witnesses4_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_48 : List ℕ := [27953, 1553, 5591, 241, 9319, 1997, 383, 233, 27961, 41, 239, 6991, 47, 79, 27967, 23]

private theorem subinterval4_48 {n : ℕ} (hl : 27953 ≤ n) (hu : n < 27969)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27953 witnesses4_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval4 {n : ℕ} (hl : 27905 ≤ n) (hu : n < 27969)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 27921
  · exact subinterval4_0 (by omega) h0 hs
  by_cases h16 : n < 27937
  · exact subinterval4_16 (by omega) h16 hs
  by_cases h32 : n < 27953
  · exact subinterval4_32 (by omega) h32 hs
  exact subinterval4_48 (by omega) hu hs

private def witnesses5_0 : List ℕ := [9323, 2797, 337, 37, 2543, 197, 373, 269, 277, 4663, 571, 1399, 3109, 823, 27983, 53]

private theorem subinterval5_0 {n : ℕ} (hl : 27969 ≤ n) (hu : n < 27985)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27969 witnesses5_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_16 : List ℕ := [193, 1999, 491, 6997, 2153, 311, 1217, 3499, 43, 13997, 509, 2333, 27997, 13999, 61, 0]

private theorem subinterval5_16 {n : ℕ} (hl : 27985 ≤ n) (hu : n < 28001)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 27985 witnesses5_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_32 : List ℕ := [28001, 359, 683, 7001, 1867, 67, 4001, 389, 757, 2801, 9337, 149, 257, 29, 431, 103]

private theorem subinterval5_32 {n : ℕ} (hl : 28001 ≤ n) (hu : n < 28017)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28001 witnesses5_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_48 : List ℕ := [283, 14009, 28019, 467, 4003, 14011, 9341, 113, 59, 173, 28027, 11, 9343, 2803, 28031, 73]

private theorem subinterval5_48 {n : ℕ} (hl : 28017 ≤ n) (hu : n < 28033)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28017 witnesses5_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval5 {n : ℕ} (hl : 27969 ≤ n) (hu : n < 28033)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 27985
  · exact subinterval5_0 (by omega) h0 hs
  by_cases h16 : n < 28001
  · exact subinterval5_16 (by omega) h16 hs
  by_cases h32 : n < 28017
  · exact subinterval5_32 (by omega) h32 hs
  exact subinterval5_48 (by omega) hu hs

private def witnesses6_0 : List ℕ := [97, 131, 89, 163, 53, 4673, 2549, 701, 719, 2003, 967, 41, 79, 379, 9349, 1753]

private theorem subinterval6_0 {n : ℕ} (hl : 28033 ≤ n) (hu : n < 28049)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28033 witnesses6_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_16 : List ℕ := [4007, 17, 28051, 7013, 1039, 83, 181, 167, 28057, 14029, 199, 61, 2551, 1559, 211, 877]

private theorem subinterval6_16 {n : ℕ} (hl : 28049 ≤ n) (hu : n < 28065)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28049 witnesses6_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_32 : List ℕ := [1871, 14033, 127, 2339, 28069, 401, 3119, 29, 419, 4679, 1123, 7019, 191, 139, 653, 0]

private theorem subinterval6_32 {n : ℕ} (hl : 28065 ≤ n) (hu : n < 28081)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28065 witnesses6_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_48 : List ℕ := [28081, 739, 37, 17, 137, 151, 28087, 3511, 3121, 5, 4013, 2341, 2161, 1277, 1873, 439]

private theorem subinterval6_48 {n : ℕ} (hl : 28081 ≤ n) (hu : n < 28097)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28081 witnesses6_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval6 {n : ℕ} (hl : 28033 ≤ n) (hu : n < 28097)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 28049
  · exact subinterval6_0 (by omega) h0 hs
  by_cases h16 : n < 28065
  · exact subinterval6_16 (by omega) h16 hs
  by_cases h32 : n < 28081
  · exact subinterval6_32 (by omega) h32 hs
  exact subinterval6_48 (by omega) hu hs

private def witnesses7_0 : List ℕ := [28097, 223, 28099, 281, 29, 14051, 179, 1171, 73, 47, 347, 7027, 28109, 937, 28111, 251]

private theorem subinterval7_0 {n : ℕ} (hl : 28097 ≤ n) (hu : n < 28113)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28097 witnesses7_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_16 : List ℕ := [9371, 14057, 5623, 71, 907, 827, 103, 1, 461, 109, 28123, 89, 1, 41, 2557, 293]

private theorem subinterval7_16 {n : ℕ} (hl : 28113 ≤ n) (hu : n < 28129)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28113 witnesses7_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_32 : List ℕ := [1223, 97, 9377, 541, 4019, 521, 331, 3517, 113, 1279, 1481, 67, 263, 14071, 59, 1759]

private theorem subinterval7_32 {n : ℕ} (hl : 28129 ≤ n) (hu : n < 28145)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28129 witnesses7_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_48 : List ℕ := [433, 4691, 4021, 227, 853, 563, 28151, 23, 599, 2011, 1877, 7039, 761, 13, 971, 0]

private theorem subinterval7_48 {n : ℕ} (hl : 28145 ≤ n) (hu : n < 28161)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28145 witnesses7_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval7 {n : ℕ} (hl : 28097 ≤ n) (hu : n < 28161)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 28113
  · exact subinterval7_0 (by omega) h0 hs
  by_cases h16 : n < 28129
  · exact subinterval7_16 (by omega) h16 hs
  by_cases h32 : n < 28145
  · exact subinterval7_32 (by omega) h32 hs
  exact subinterval7_48 (by omega) hu hs

private def witnesses8_0 : List ℕ := [149, 14081, 28163, 2347, 131, 14083, 229, 503, 1657, 313, 197, 7043, 9391, 14087, 23, 587]

private theorem subinterval8_0 {n : ℕ} (hl : 28161 ≤ n) (hu : n < 28177)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28161 witnesses8_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_16 : List ℕ := [1483, 193, 101, 1409, 28181, 61, 28183, 271, 1879, 829, 397, 29, 4027, 2819, 9397, 881]

private theorem subinterval8_16 {n : ℕ} (hl : 28177 ≤ n) (hu : n < 28193)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28177 witnesses8_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_32 : List ℕ := [233, 127, 5639, 1, 241, 613, 173, 47, 28201, 239, 79, 641, 5641, 1567, 421, 43]

private theorem subinterval8_32 {n : ℕ} (hl : 28193 ≤ n) (hu : n < 28209)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28193 witnesses8_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_48 : List ℕ := [9403, 31, 28211, 2351, 317, 14107, 11, 3527, 139, 4703, 28219, 83, 409, 137, 167, 0]

private theorem subinterval8_48 {n : ℕ} (hl : 28209 ≤ n) (hu : n < 28225)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28209 witnesses8_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval8 {n : ℕ} (hl : 28161 ≤ n) (hu : n < 28225)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 28177
  · exact subinterval8_0 (by omega) h0 hs
  by_cases h16 : n < 28193
  · exact subinterval8_16 (by omega) h16 hs
  by_cases h32 : n < 28209
  · exact subinterval8_32 (by omega) h32 hs
  exact subinterval8_48 (by omega) hu hs

private def witnesses9_0 : List ℕ := [1129, 1283, 3, 7057, 28229, 941, 109, 3529, 3137, 743, 5647, 181, 151, 2017, 9413, 353]

private theorem subinterval9_0 {n : ℕ} (hl : 28225 ≤ n) (hu : n < 28241)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28225 witnesses9_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_16 : List ℕ := [911, 523, 463, 307, 269, 487, 601, 107, 53, 113, 73, 1009, 1487, 277, 5651, 883]

private theorem subinterval9_16 {n : ℕ} (hl : 28241 ≤ n) (hu : n < 28257)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28241 witnesses9_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_32 : List ℕ := [9419, 199, 367, 157, 479, 1087, 9421, 3533, 5653, 673, 1229, 191, 349, 257, 1663, 31]

private theorem subinterval9_32 {n : ℕ} (hl : 28257 ≤ n) (hu : n < 28273)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28257 witnesses9_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_48 : List ℕ := [577, 211, 29, 7069, 28277, 1571, 28279, 101, 857, 179, 28283, 2357, 5657, 14143, 449, 13]

private theorem subinterval9_48 {n : ℕ} (hl : 28273 ≤ n) (hu : n < 28289)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28273 witnesses9_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval9 {n : ℕ} (hl : 28225 ≤ n) (hu : n < 28289)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 28241
  · exact subinterval9_0 (by omega) h0 hs
  by_cases h16 : n < 28257
  · exact subinterval9_16 (by omega) h16 hs
  by_cases h32 : n < 28273
  · exact subinterval9_32 (by omega) h32 hs
  exact subinterval9_48 (by omega) hu hs

private def witnesses10_0 : List ℕ := [28289, 41, 1489, 643, 9431, 47, 5659, 131, 28297, 14149, 9433, 283, 311, 89, 83, 61]

private theorem subinterval10_0 {n : ℕ} (hl : 28289 ≤ n) (hu : n < 28305)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28289 witnesses10_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_16 : List ℕ := [37, 14153, 28307, 337, 28309, 149, 9437, 3539, 1231, 2, 809, 7079, 9439, 14159, 28319, 0]

private theorem subinterval10_16 {n : ℕ} (hl : 28305 ≤ n) (hu : n < 28321)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28305 witnesses10_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_32 : List ℕ := [223, 2, 1049, 97, 103, 4721, 2179, 3541, 71, 2833, 691, 787, 977, 457, 1889, 23]

private theorem subinterval10_32 {n : ℕ} (hl : 28321 ≤ n) (hu : n < 28337)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28321 witnesses10_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_48 : List ℕ := [659, 4723, 1667, 109, 67, 383, 4049, 1181, 5669, 14173, 859, 373, 28349, 2, 28351, 443]

private theorem subinterval10_48 {n : ℕ} (hl : 28337 ≤ n) (hu : n < 28353)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28337 witnesses10_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval10 {n : ℕ} (hl : 28289 ≤ n) (hu : n < 28353)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 28305
  · exact subinterval10_0 (by omega) h0 hs
  by_cases h16 : n < 28321
  · exact subinterval10_16 (by omega) h16 hs
  by_cases h32 : n < 28337
  · exact subinterval10_32 (by omega) h32 hs
  exact subinterval10_48 (by omega) hu hs

private def witnesses11_0 : List ℕ := [727, 14177, 107, 139, 4051, 1289, 137, 709, 359, 163, 251, 1013, 61, 1091, 1493, 197]

private theorem subinterval11_0 {n : ℕ} (hl : 28353 ≤ n) (hu : n < 28369)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28353 witnesses11_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_16 : List ℕ := [2579, 2837, 193, 173, 1669, 4729, 227, 3547, 1051, 2027, 59, 0, 281, 617, 9461, 887]

private theorem subinterval11_16 {n : ℕ} (hl : 28369 ≤ n) (hu : n < 28385)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28369 witnesses11_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_32 : List ℕ := [811, 83, 28387, 151, 9463, 167, 89, 0, 28393, 14197, 631, 229, 389, 4733, 4057, 71]

private theorem subinterval11_32 {n : ℕ} (hl : 28385 ≤ n) (hu : n < 28401)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28385 witnesses11_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_48 : List ℕ := [9467, 1291, 28403, 263, 23, 2029, 557, 67, 28409, 947, 28411, 7103, 41, 14207, 5683, 37]

private theorem subinterval11_48 {n : ℕ} (hl : 28401 ≤ n) (hu : n < 28417)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28401 witnesses11_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval11 {n : ℕ} (hl : 28353 ≤ n) (hu : n < 28417)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 28369
  · exact subinterval11_0 (by omega) h0 hs
  by_cases h16 : n < 28385
  · exact subinterval11_16 (by omega) h16 hs
  by_cases h32 : n < 28401
  · exact subinterval11_32 (by omega) h32 hs
  exact subinterval11_48 (by omega) hu hs

private def witnesses12_0 : List ℕ := [181, 1093, 9473, 29, 293, 1579, 661, 19, 379, 233, 131, 103, 28429, 2843, 1, 1777]

private theorem subinterval12_0 {n : ℕ} (hl : 28417 ≤ n) (hu : n < 28433)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28417 witnesses12_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_16 : List ℕ := [28433, 677, 47, 7109, 9479, 241, 28439, 79, 239, 14221, 499, 547, 5689, 431, 28447, 127]

private theorem subinterval12_16 {n : ℕ} (hl : 28433 ≤ n) (hu : n < 28449)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28433 witnesses12_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_32 : List ℕ := [109, 569, 1237, 2371, 769, 347, 271, 3557, 199, 31, 191, 1423, 179, 107, 28463, 593]

private theorem subinterval12_32 {n : ℕ} (hl : 28449 ≤ n) (hu : n < 28465)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28449 witnesses12_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_48 : List ℕ := [5693, 331, 3163, 647, 83, 73, 401, 3559, 9491, 619, 67, 113, 28477, 491, 863, 89]

private theorem subinterval12_48 {n : ℕ} (hl : 28465 ≤ n) (hu : n < 28481)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28465 witnesses12_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval12 {n : ℕ} (hl : 28417 ≤ n) (hu : n < 28481)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 28433
  · exact subinterval12_0 (by omega) h0 hs
  by_cases h16 : n < 28449
  · exact subinterval12_16 (by omega) h16 hs
  by_cases h32 : n < 28465
  · exact subinterval12_32 (by omega) h32 hs
  exact subinterval12_48 (by omega) hu hs

private def witnesses13_0 : List ℕ := [1499, 101, 313, 7121, 211, 14243, 467, 1187, 919, 37, 9497, 419, 28493, 1583, 139, 137]

private theorem subinterval13_0 {n : ℕ} (hl : 28481 ≤ n) (hu : n < 28497)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28481 witnesses13_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_16 : List ℕ := [59, 14249, 28499, 0, 2591, 14251, 3167, 509, 5701, 4751, 983, 7127, 43, 2851, 4073, 0]

private theorem subinterval13_16 {n : ℕ} (hl : 28497 ≤ n) (hu : n < 28513)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28497 witnesses13_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_32 : List ℕ := [28513, 269, 1901, 7129, 28517, 2, 79, 31, 3169, 1097, 2593, 2377, 163, 839, 257, 1783]

private theorem subinterval13_32 {n : ℕ} (hl : 28513 ≤ n) (hu : n < 28529)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28513 witnesses13_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_48 : List ℕ := [607, 317, 277, 1019, 9511, 1297, 439, 41, 28537, 751, 151, 1427, 28541, 71, 73, 223]

private theorem subinterval13_48 {n : ℕ} (hl : 28529 ≤ n) (hu : n < 28545)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28529 witnesses13_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval13 {n : ℕ} (hl : 28481 ≤ n) (hu : n < 28545)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 28497
  · exact subinterval13_0 (by omega) h0 hs
  by_cases h16 : n < 28513
  · exact subinterval13_16 (by omega) h16 hs
  by_cases h32 : n < 28529
  · exact subinterval13_32 (by omega) h32 hs
  exact subinterval13_48 (by omega) hu hs

private def witnesses14_0 : List ℕ := [173, 2039, 28547, 61, 28549, 571, 307, 83, 4079, 4759, 5711, 59, 167, 131, 28559, 0]

private theorem subinterval14_0 {n : ℕ} (hl : 28545 ≤ n) (hu : n < 28561)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28545 witnesses14_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_16 : List ℕ := [1, 14281, 9521, 193, 197, 2, 53, 3571, 107, 2857, 28571, 2381, 28573, 157, 127, 47]

private theorem subinterval14_16 {n : ℕ} (hl : 28561 ≤ n) (hu : n < 28577)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28561 witnesses14_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_32 : List ℕ := [17, 433, 28579, 1429, 1361, 461, 283, 397, 5717, 14293, 733, 1021, 113, 953, 28591, 1787]

private theorem subinterval14_32 {n : ℕ} (hl : 28577 ≤ n) (hu : n < 28593)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28577 witnesses14_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_48 : List ℕ := [353, 17, 43, 2383, 28597, 181, 9533, 13, 773, 227, 28603, 7151, 1907, 14303, 28607, 149]

private theorem subinterval14_48 {n : ℕ} (hl : 28593 ≤ n) (hu : n < 28609)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28593 witnesses14_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval14 {n : ℕ} (hl : 28545 ≤ n) (hu : n < 28609)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 28561
  · exact subinterval14_0 (by omega) h0 hs
  by_cases h16 : n < 28577
  · exact subinterval14_16 (by omega) h16 hs
  by_cases h32 : n < 28593
  · exact subinterval14_32 (by omega) h32 hs
  exact subinterval14_48 (by omega) hu hs

private def witnesses15_0 : List ℕ := [67, 2861, 11, 311, 71, 251, 97, 73, 9539, 349, 28619, 0, 28621, 1301, 47, 1789]

private theorem subinterval15_0 {n : ℕ} (hl : 28609 ≤ n) (hu : n < 28625)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28609 witnesses15_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_16 : List ℕ := [229, 367, 28627, 421, 3181, 409, 28631, 1193, 137, 139, 83, 7159, 4091, 43, 2203, 179]

private theorem subinterval15_16 {n : ℕ} (hl : 28625 ≤ n) (hu : n < 28641)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28625 witnesses15_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_32 : List ℕ := [9547, 14321, 28643, 31, 337, 14323, 1061, 3581, 28649, 191, 4093, 13, 9551, 14327, 521, 199]

private theorem subinterval15_32 {n : ℕ} (hl : 28641 ≤ n) (hu : n < 28657)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28641 witnesses15_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_48 : List ℕ := [28657, 89, 233, 1433, 28661, 281, 28663, 3583, 5, 1303, 263, 2389, 28669, 61, 503, 0]

private theorem subinterval15_48 {n : ℕ} (hl : 28657 ≤ n) (hu : n < 28673)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 28657 witnesses15_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval15 {n : ℕ} (hl : 28609 ≤ n) (hu : n < 28673)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 28625
  · exact subinterval15_0 (by omega) h0 hs
  by_cases h16 : n < 28641
  · exact subinterval15_16 (by omega) h16 hs
  by_cases h32 : n < 28657
  · exact subinterval15_32 (by omega) h32 hs
  exact subinterval15_48 (by omega) hu hs

theorem fifteen_support_block_11 {n : ℕ} (hl : 27649 ≤ n) (hu : n < 28673)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 27713
  · exact interval0 (by omega) h0 hs
  by_cases h1 : n < 27777
  · exact interval1 (by omega) h1 hs
  by_cases h2 : n < 27841
  · exact interval2 (by omega) h2 hs
  by_cases h3 : n < 27905
  · exact interval3 (by omega) h3 hs
  by_cases h4 : n < 27969
  · exact interval4 (by omega) h4 hs
  by_cases h5 : n < 28033
  · exact interval5 (by omega) h5 hs
  by_cases h6 : n < 28097
  · exact interval6 (by omega) h6 hs
  by_cases h7 : n < 28161
  · exact interval7 (by omega) h7 hs
  by_cases h8 : n < 28225
  · exact interval8 (by omega) h8 hs
  by_cases h9 : n < 28289
  · exact interval9 (by omega) h9 hs
  by_cases h10 : n < 28353
  · exact interval10 (by omega) h10 hs
  by_cases h11 : n < 28417
  · exact interval11 (by omega) h11 hs
  by_cases h12 : n < 28481
  · exact interval12 (by omega) h12 hs
  by_cases h13 : n < 28545
  · exact interval13 (by omega) h13 hs
  by_cases h14 : n < 28609
  · exact interval14 (by omega) h14 hs
  exact interval15 (by omega) hu hs

end Erdos1160.FiniteRange
