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

private def witnesses0_0 : List ℕ := [19457, 47, 61, 139, 499, 263, 19463, 811, 229, 9733, 103, 157, 19469, 59, 19471, 1217]

private theorem subinterval0_0 {n : ℕ} (hl : 19457 ≤ n) (hu : n < 19473)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19457 witnesses0_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_16 : List ℕ := [6491, 107, 41, 541, 19477, 9739, 151, 487, 23, 191, 19483, 4871, 433, 9743, 1499, 29]

private theorem subinterval0_16 {n : ℕ} (hl : 19473 ≤ n) (hu : n < 19489)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19473 witnesses0_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_32 : List ℕ := [19489, 1949, 89, 443, 193, 2, 557, 2437, 97, 9749, 37, 13, 19501, 199, 197, 53]

private theorem subinterval0_32 {n : ℕ} (hl : 19489 ≤ n) (hu : n < 19505)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19489 witnesses0_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_48 : List ℕ := [83, 3251, 19507, 4877, 929, 1951, 179, 271, 79, 887, 1301, 41, 673, 3253, 149, 61]

private theorem subinterval0_48 {n : ℕ} (hl : 19505 ≤ n) (hu : n < 19521)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19505 witnesses0_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval0 {n : ℕ} (hl : 19457 ≤ n) (hu : n < 19521)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 19473
  · exact subinterval0_0 (by omega) h0 hs
  by_cases h16 : n < 19489
  · exact subinterval0_16 (by omega) h16 hs
  by_cases h32 : n < 19505
  · exact subinterval0_32 (by omega) h32 hs
  exact subinterval0_48 (by omega) hu hs

private def witnesses1_0 : List ℕ := [241, 227, 2789, 1627, 71, 751, 283, 2441, 331, 2, 19531, 257, 383, 9767, 3907, 37]

private theorem subinterval1_0 {n : ℕ} (hl : 19521 ≤ n) (hu : n < 19537)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19521 witnesses1_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_16 : List ℕ := [2791, 9769, 167, 977, 19541, 3257, 19543, 349, 1303, 337, 1777, 181, 173, 23, 3, 47]

private theorem subinterval1_16 {n : ℕ} (hl : 19537 ≤ n) (hu : n < 19553)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19537 witnesses1_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_32 : List ℕ := [19553, 3259, 3911, 4889, 53, 127, 19559, 163, 631, 9781, 6521, 73, 43, 1087, 1151, 1223]

private theorem subinterval1_32 {n : ℕ} (hl : 19553 ≤ n) (hu : n < 19569)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19553 witnesses1_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_48 : List ℕ := [593, 103, 19571, 233, 37, 9787, 29, 2447, 19577, 251, 2797, 89, 107, 9791, 19583, 0]

private theorem subinterval1_48 {n : ℕ} (hl : 19569 ≤ n) (hu : n < 19585)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19569 witnesses1_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval1 {n : ℕ} (hl : 19521 ≤ n) (hu : n < 19585)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 19537
  · exact subinterval1_0 (by omega) h0 hs
  by_cases h16 : n < 19553
  · exact subinterval1_16 (by omega) h16 hs
  by_cases h32 : n < 19569
  · exact subinterval1_32 (by omega) h32 hs
  exact subinterval1_48 (by omega) hu hs

private def witnesses2_0 : List ℕ := [3917, 1399, 6529, 83, 1031, 653, 137, 79, 311, 101, 3919, 71, 19597, 239, 139, 0]

private theorem subinterval2_0 {n : ℕ} (hl : 19585 ≤ n) (hu : n < 19601)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19585 witnesses2_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_16 : List ℕ := [1153, 2, 19603, 29, 1307, 9803, 2801, 43, 19609, 53, 2179, 4903, 1783, 467, 3923, 613]

private theorem subinterval2_16 {n : ℕ} (hl : 19601 ≤ n) (hu : n < 19617)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19601 witnesses2_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_32 : List ℕ := [503, 577, 853, 109, 2803, 9811, 211, 223, 157, 3271, 1033, 701, 727, 151, 293, 409]

private theorem subinterval2_32 {n : ℕ} (hl : 19617 ≤ n) (hu : n < 19633)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19617 witnesses2_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_48 : List ℕ := [677, 9817, 17, 4909, 269, 1091, 479, 491, 6547, 61, 1511, 1637, 3929, 47, 59, 307]

private theorem subinterval2_48 {n : ℕ} (hl : 19633 ≤ n) (hu : n < 19649)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19633 witnesses2_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval2 {n : ℕ} (hl : 19585 ≤ n) (hu : n < 19649)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 19601
  · exact subinterval2_0 (by omega) h0 hs
  by_cases h16 : n < 19617
  · exact subinterval2_16 (by omega) h16 hs
  by_cases h32 : n < 19633
  · exact subinterval2_32 (by omega) h32 hs
  exact subinterval2_48 (by omega) hu hs

private def witnesses3_0 : List ℕ := [401, 131, 457, 1, 6551, 317, 3931, 0, 1787, 9829, 6553, 983, 19661, 113, 7, 1229]

private theorem subinterval3_0 {n : ℕ} (hl : 19649 ≤ n) (hu : n < 19665)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19649 witnesses3_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_16 : List ℕ := [23, 9833, 277, 149, 89, 281, 83, 2459, 191, 1093, 787, 4919, 937, 9839, 1789, 41]

private theorem subinterval3_16 {n : ℕ} (hl : 19665 ≤ n) (hu : n < 19681)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19665 witnesses3_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_32 : List ℕ := [19681, 757, 1, 19, 127, 193, 19687, 107, 6563, 179, 97, 547, 419, 229, 101, 1231]

private theorem subinterval3_32 {n : ℕ} (hl : 19681 ≤ n) (hu : n < 19697)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19681 witnesses3_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_48 : List ℕ := [19697, 67, 19699, 197, 199, 9851, 61, 821, 563, 167, 6569, 379, 19709, 73, 857, 0]

private theorem subinterval3_48 {n : ℕ} (hl : 19697 ≤ n) (hu : n < 19713)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19697 witnesses3_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval3 {n : ℕ} (hl : 19649 ≤ n) (hu : n < 19713)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 19665
  · exact subinterval3_0 (by omega) h0 hs
  by_cases h16 : n < 19681
  · exact subinterval3_16 (by omega) h16 hs
  by_cases h32 : n < 19697
  · exact subinterval3_32 (by omega) h32 hs
  exact subinterval3_48 (by omega) hu hs

private def witnesses4_0 : List ℕ := [6571, 9857, 3943, 53, 19717, 9859, 313, 29, 41, 173, 163, 4931, 263, 1409, 19727, 137]

private theorem subinterval4_0 {n : ℕ} (hl : 19713 ≤ n) (hu : n < 19729)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19713 witnesses4_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_16 : List ℕ := [181, 1973, 6577, 4933, 2819, 23, 3947, 2467, 43, 139, 19739, 47, 1039, 9871, 6581, 617]

private theorem subinterval4_16 {n : ℕ} (hl : 19729 ≤ n) (hu : n < 19745)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19729 witnesses4_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_32 : List ℕ := [359, 1097, 31, 4937, 227, 79, 19751, 823, 19753, 83, 439, 449, 859, 89, 19759, 0]

private theorem subinterval4_32 {n : ℕ} (hl : 19745 ≤ n) (hu : n < 19761)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19745 witnesses4_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_48 : List ℕ := [941, 241, 19763, 61, 67, 9883, 599, 353, 373, 659, 1163, 4943, 1, 9887, 113, 103]

private theorem subinterval4_48 {n : ℕ} (hl : 19761 ≤ n) (hu : n < 19777)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19761 witnesses4_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval4 {n : ℕ} (hl : 19713 ≤ n) (hu : n < 19777)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 19729
  · exact subinterval4_0 (by omega) h0 hs
  by_cases h16 : n < 19745
  · exact subinterval4_16 (by omega) h16 hs
  by_cases h32 : n < 19761
  · exact subinterval4_32 (by omega) h32 hs
  exact subinterval4_48 (by omega) hu hs

private def witnesses5_0 : List ℕ := [19777, 31, 347, 43, 151, 157, 271, 2473, 1319, 761, 421, 97, 257, 1979, 733, 1237]

private theorem subinterval5_0 {n : ℕ} (hl : 19777 ≤ n) (hu : n < 19793)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19777 witnesses5_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_16 : List ℕ := [19793, 3299, 107, 101, 6599, 521, 1523, 0, 19801, 9901, 41, 4951, 233, 3301, 683, 619]

private theorem subinterval5_16 {n : ℕ} (hl : 19793 ≤ n) (hu : n < 19809)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19793 witnesses5_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_32 : List ℕ := [71, 283, 1801, 127, 19813, 9907, 1321, 2477, 149, 367, 19819, 991, 6607, 53, 461, 59]

private theorem subinterval5_32 {n : ℕ} (hl : 19809 ≤ n) (hu : n < 19825)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19809 witnesses5_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_48 : List ℕ := [61, 431, 2203, 4957, 251, 661, 2833, 67, 601, 211, 3967, 29, 239, 109, 389, 0]

private theorem subinterval5_48 {n : ℕ} (hl : 19825 ≤ n) (hu : n < 19841)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19825 witnesses5_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval5 {n : ℕ} (hl : 19777 ≤ n) (hu : n < 19841)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 19793
  · exact subinterval5_0 (by omega) h0 hs
  by_cases h16 : n < 19809
  · exact subinterval5_16 (by omega) h16 hs
  by_cases h32 : n < 19825
  · exact subinterval5_32 (by omega) h32 hs
  exact subinterval5_48 (by omega) hu hs

private def witnesses6_0 : List ℕ := [19841, 3307, 19843, 41, 5, 9923, 223, 827, 863, 397, 509, 709, 19853, 1103, 11, 73]

private theorem subinterval6_0 {n : ℕ} (hl : 19841 ≤ n) (hu : n < 19857)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19841 witnesses6_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_16 : List ℕ := [6619, 9929, 2837, 331, 19861, 9931, 2207, 191, 137, 43, 19867, 4967, 179, 1987, 641, 1]

private theorem subinterval6_16 {n : ℕ} (hl : 19857 ≤ n) (hu : n < 19873)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19857 witnesses6_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_32 : List ℕ := [167, 523, 53, 4969, 139, 3313, 193, 71, 1, 9941, 337, 1657, 97, 163, 947, 113]

private theorem subinterval6_32 {n : ℕ} (hl : 19873 ≤ n) (hu : n < 19889)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19873 witnesses6_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_48 : List ℕ := [19889, 17, 19891, 4973, 349, 29, 173, 829, 197, 9949, 67, 199, 2843, 107, 1531, 311]

private theorem subinterval6_48 {n : ℕ} (hl : 19889 ≤ n) (hu : n < 19905)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19889 witnesses6_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval6 {n : ℕ} (hl : 19841 ≤ n) (hu : n < 19905)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 19857
  · exact subinterval6_0 (by omega) h0 hs
  by_cases h16 : n < 19873
  · exact subinterval6_16 (by omega) h16 hs
  by_cases h32 : n < 19889
  · exact subinterval6_32 (by omega) h32 hs
  exact subinterval6_48 (by omega) hu hs

private def witnesses7_0 : List ℕ := [1327, 269, 1171, 79, 463, 181, 6637, 131, 19913, 3319, 569, 383, 2213, 433, 19919, 83]

private theorem subinterval7_0 {n : ℕ} (hl : 19905 ≤ n) (hu : n < 19921)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19905 witnesses7_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_16 : List ℕ := [1811, 1423, 229, 293, 797, 41, 19927, 53, 73, 1993, 1049, 151, 643, 9967, 443, 89]

private theorem subinterval7_16 {n : ℕ} (hl : 19921 ≤ n) (hu : n < 19937)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19921 witnesses7_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_32 : List ℕ := [19937, 3323, 157, 997, 23, 59, 37, 277, 3989, 9973, 109, 4987, 19949, 19, 281, 43]

private theorem subinterval7_32 {n : ℕ} (hl : 19937 ≤ n) (hu : n < 19953)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19937 witnesses7_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_48 : List ℕ := [739, 907, 307, 1663, 2851, 587, 6653, 499, 19961, 1109, 19963, 31, 5, 149, 487, 0]

private theorem subinterval7_48 {n : ℕ} (hl : 19953 ≤ n) (hu : n < 19969)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19953 witnesses7_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval7 {n : ℕ} (hl : 19905 ≤ n) (hu : n < 19969)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 19921
  · exact subinterval7_0 (by omega) h0 hs
  by_cases h16 : n < 19937
  · exact subinterval7_16 (by omega) h16 hs
  by_cases h32 : n < 19953
  · exact subinterval7_32 (by omega) h32 hs
  exact subinterval7_48 (by omega) hu hs

private def witnesses8_0 : List ℕ := [1051, 1997, 317, 4993, 19973, 3329, 47, 227, 6659, 1427, 19979, 37, 53, 103, 6661, 1249]

private theorem subinterval8_0 {n : ℕ} (hl : 19969 ≤ n) (hu : n < 19985)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19969 witnesses8_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_16 : List ℕ := [571, 3331, 79, 263, 2221, 1999, 19991, 17, 19993, 769, 43, 4999, 19997, 101, 2857, 1]

private theorem subinterval8_16 {n : ℕ} (hl : 19985 ≤ n) (hu : n < 20001)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 19985 witnesses8_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_32 : List ℕ := [113, 137, 241, 1667, 4001, 1429, 1, 61, 107, 29, 20011, 5003, 953, 10007, 4003, 139]

private theorem subinterval8_32 {n : ℕ} (hl : 20001 ≤ n) (hu : n < 20017)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20001 witnesses8_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_48 : List ℕ := [541, 10009, 6673, 1, 20021, 71, 20023, 2503, 89, 31, 2861, 1669, 20029, 2003, 607, 313]

private theorem subinterval8_48 {n : ℕ} (hl : 20017 ≤ n) (hu : n < 20033)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20017 witnesses8_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval8 {n : ℕ} (hl : 19969 ≤ n) (hu : n < 20033)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 19985
  · exact subinterval8_0 (by omega) h0 hs
  by_cases h16 : n < 20001
  · exact subinterval8_16 (by omega) h16 hs
  by_cases h32 : n < 20017
  · exact subinterval8_32 (by omega) h32 hs
  exact subinterval8_48 (by omega) hu hs

private def witnesses9_0 : List ℕ := [67, 53, 4007, 5009, 6679, 233, 691, 167, 409, 911, 131, 5011, 211, 257, 20047, 179]

private theorem subinterval9_0 {n : ℕ} (hl : 20033 ≤ n) (hu : n < 20049)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20033 witnesses9_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_16 : List ℕ := [163, 401, 20051, 557, 1823, 271, 191, 109, 647, 3343, 1543, 59, 743, 1433, 20063, 19]

private theorem subinterval9_16 {n : ℕ} (hl : 20049 ≤ n) (hu : n < 20065)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20049 witnesses9_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_32 : List ℕ := [4013, 127, 6689, 173, 61, 223, 20071, 193, 6691, 10037, 73, 239, 1181, 10039, 97, 251]

private theorem subinterval9_32 {n : ℕ} (hl : 20065 ≤ n) (hu : n < 20081)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20065 witnesses9_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_48 : List ℕ := [467, 3347, 151, 5021, 103, 83, 379, 31, 20089, 41, 181, 5023, 283, 197, 4019, 157]

private theorem subinterval9_48 {n : ℕ} (hl : 20081 ≤ n) (hu : n < 20097)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20081 witnesses9_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval9 {n : ℕ} (hl : 20033 ≤ n) (hu : n < 20097)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 20049
  · exact subinterval9_0 (by omega) h0 hs
  by_cases h16 : n < 20065
  · exact subinterval9_16 (by omega) h16 hs
  by_cases h32 : n < 20081
  · exact subinterval9_32 (by omega) h32 hs
  exact subinterval9_48 (by omega) hu hs

private def witnesses10_0 : List ℕ := [29, 773, 199, 67, 20101, 19, 6701, 359, 4021, 1117, 20107, 457, 6703, 2011, 17, 419]

private theorem subinterval10_0 {n : ℕ} (hl : 20097 ≤ n) (hu : n < 20113)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20097 witnesses10_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_16 : List ℕ := [20113, 113, 149, 107, 20117, 479, 59, 503, 353, 10061, 20123, 43, 23, 347, 6709, 37]

private theorem subinterval10_16 {n : ℕ} (hl : 20113 ≤ n) (hu : n < 20129)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20113 witnesses10_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_32 : List ℕ := [20129, 61, 491, 719, 2237, 10067, 4027, 839, 1549, 10069, 137, 53, 1831, 373, 20143, 1259]

private theorem subinterval10_32 {n : ℕ} (hl : 20129 ≤ n) (hu : n < 20145)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20129 witnesses10_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_48 : List ℕ := [79, 1439, 20147, 73, 20149, 31, 2239, 229, 2879, 3359, 139, 5039, 6719, 10079, 1061, 0]

private theorem subinterval10_48 {n : ℕ} (hl : 20145 ≤ n) (hu : n < 20161)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20145 witnesses10_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval10 {n : ℕ} (hl : 20097 ≤ n) (hu : n < 20161)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 20113
  · exact subinterval10_0 (by omega) h0 hs
  by_cases h16 : n < 20129
  · exact subinterval10_16 (by omega) h16 hs
  by_cases h32 : n < 20145
  · exact subinterval10_32 (by omega) h32 hs
  exact subinterval10_48 (by omega) hu hs

private def witnesses11_0 : List ℕ := [20161, 593, 47, 1, 109, 3361, 67, 2521, 83, 2017, 877, 1, 20173, 131, 269, 97]

private theorem subinterval11_0 {n : ℕ} (hl : 20161 ≤ n) (hu : n < 20177)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20161 witnesses11_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_16 : List ℕ := [20177, 59, 1187, 1009, 7, 10091, 20183, 1, 367, 10093, 2243, 103, 1553, 673, 331, 631]

private theorem subinterval11_16 {n : ℕ} (hl : 20177 ≤ n) (hu : n < 20193)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20177 witnesses11_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_32 : List ℕ := [127, 439, 577, 0, 1063, 10099, 6733, 101, 20201, 37, 227, 5051, 449, 10103, 167, 421]

private theorem subinterval11_32 {n : ℕ} (hl : 20193 ≤ n) (hu : n < 20209)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20193 witnesses11_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_48 : List ℕ := [2887, 47, 6737, 163, 41, 1123, 311, 1, 293, 919, 20219, 337, 277, 10111, 107, 79]

private theorem subinterval11_48 {n : ℕ} (hl : 20209 ≤ n) (hu : n < 20225)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20209 witnesses11_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval11 {n : ℕ} (hl : 20161 ≤ n) (hu : n < 20225)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 20177
  · exact subinterval11_0 (by omega) h0 hs
  by_cases h16 : n < 20193
  · exact subinterval11_16 (by omega) h16 hs
  by_cases h32 : n < 20209
  · exact subinterval11_32 (by omega) h32 hs
  exact subinterval11_48 (by omega) hu hs

private def witnesses12_0 : List ℕ := [809, 3371, 179, 389, 613, 5, 20231, 281, 20233, 151, 71, 5059, 59, 3373, 547, 23]

private theorem subinterval12_0 {n : ℕ} (hl : 20225 ≤ n) (hu : n < 20241)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20225 witnesses12_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_16 : List ℕ := [173, 349, 653, 241, 4049, 191, 397, 2531, 20249, 2, 263, 83, 157, 13, 4051, 211]

private theorem subinterval12_16 {n : ℕ} (hl : 20241 ≤ n) (hu : n < 20257)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20241 witnesses12_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_32 : List ℕ := [431, 1447, 2251, 1013, 20261, 307, 881, 149, 193, 10133, 1559, 563, 20269, 2027, 233, 181]

private theorem subinterval12_32 {n : ℕ} (hl : 20257 ≤ n) (hu : n < 20273)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20257 witnesses12_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_48 : List ℕ := [97, 109, 811, 137, 751, 10139, 2897, 0, 1193, 10141, 6761, 461, 4057, 23, 20287, 317]

private theorem subinterval12_48 {n : ℕ} (hl : 20273 ≤ n) (hu : n < 20289)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20273 witnesses12_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval12 {n : ℕ} (hl : 20225 ≤ n) (hu : n < 20289)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 20241
  · exact subinterval12_0 (by omega) h0 hs
  by_cases h16 : n < 20257
  · exact subinterval12_16 (by omega) h16 hs
  by_cases h32 : n < 20273
  · exact subinterval12_32 (by omega) h32 hs
  exact subinterval12_48 (by omega) hu hs

private def witnesses13_0 : List ℕ := [6763, 2029, 197, 89, 223, 139, 41, 59, 20297, 199, 383, 1, 101, 10151, 257, 47]

private theorem subinterval13_0 {n : ℕ} (hl : 20289 ≤ n) (hu : n < 20305)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20289 witnesses13_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_16 : List ℕ := [131, 11, 967, 5077, 883, 677, 1069, 2539, 61, 1451, 239, 1693, 1847, 10159, 521, 127]

private theorem subinterval13_16 {n : ℕ} (hl : 20305 ≤ n) (hu : n < 20321)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20305 witnesses13_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_32 : List ℕ := [2903, 1129, 20323, 5081, 271, 10163, 20327, 0, 701, 107, 251, 23, 20333, 3389, 83, 31]

private theorem subinterval13_32 {n : ℕ} (hl : 20321 ≤ n) (hu : n < 20337)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20321 witnesses13_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_48 : List ℕ := [6779, 10169, 11, 113, 20341, 1453, 6781, 2543, 313, 3391, 20347, 5087, 19, 37, 433, 53]

private theorem subinterval13_48 {n : ℕ} (hl : 20337 ≤ n) (hu : n < 20353)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20337 witnesses13_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval13 {n : ℕ} (hl : 20289 ≤ n) (hu : n < 20353)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 20305
  · exact subinterval13_0 (by omega) h0 hs
  by_cases h16 : n < 20321
  · exact subinterval13_16 (by omega) h16 hs
  by_cases h32 : n < 20337
  · exact subinterval13_32 (by omega) h32 hs
  exact subinterval13_48 (by omega) hu hs

private def witnesses14_0 : List ℕ := [20353, 10177, 59, 727, 20357, 2, 20359, 509, 617, 10181, 2909, 1697, 4073, 599, 73, 67]

private theorem subinterval14_0 {n : ℕ} (hl : 20353 ≤ n) (hu : n < 20369)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20353 witnesses14_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_16 : List ℕ := [20369, 97, 1567, 463, 6791, 167, 163, 283, 71, 443, 6793, 1019, 229, 79, 109, 1]

private theorem subinterval14_16 {n : ℕ} (hl : 20369 ≤ n) (hu : n < 20385)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20369 witnesses14_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_32 : List ℕ := [151, 10193, 37, 1699, 20389, 2039, 971, 2549, 20393, 103, 4079, 5099, 523, 47, 20399, 0]

private theorem subinterval14_32 {n : ℕ} (hl : 20385 ≤ n) (hu : n < 20401)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20385 witnesses14_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_48 : List ℕ := [887, 2, 2267, 5101, 53, 179, 20407, 2551, 6803, 157, 20411, 0, 149, 173, 1361, 0]

private theorem subinterval14_48 {n : ℕ} (hl : 20401 ≤ n) (hu : n < 20417)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20401 witnesses14_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval14 {n : ℕ} (hl : 20353 ≤ n) (hu : n < 20417)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 20369
  · exact subinterval14_0 (by omega) h0 hs
  by_cases h16 : n < 20385
  · exact subinterval14_16 (by omega) h16 hs
  by_cases h32 : n < 20401
  · exact subinterval14_32 (by omega) h32 hs
  exact subinterval14_48 (by omega) hu hs

private def witnesses15_0 : List ℕ := [1201, 83, 2917, 1021, 2269, 10211, 1571, 37, 43, 1459, 619, 5107, 659, 227, 20431, 1277]

private theorem subinterval15_0 {n : ℕ} (hl : 20417 ≤ n) (hu : n < 20433)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20417 witnesses15_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_16 : List ℕ := [139, 601, 67, 131, 191, 929, 757, 73, 20441, 3407, 20443, 269, 47, 10223, 127, 0]

private theorem subinterval15_16 {n : ℕ} (hl : 20433 ≤ n) (hu : n < 20449)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20433 witnesses15_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_32 : List ℕ := [1, 409, 401, 5113, 181, 487, 4091, 2557, 2273, 193, 499, 31, 79, 787, 359, 1279]

private theorem subinterval15_32 {n : ℕ} (hl : 20449 ≤ n) (hu : n < 20465)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20449 witnesses15_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_48 : List ℕ := [4093, 379, 211, 43, 6823, 89, 1861, 853, 347, 353, 1, 5119, 20477, 3413, 20479, 0]

private theorem subinterval15_48 {n : ℕ} (hl : 20465 ≤ n) (hu : n < 20481)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 20465 witnesses15_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval15 {n : ℕ} (hl : 20417 ≤ n) (hu : n < 20481)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 20433
  · exact subinterval15_0 (by omega) h0 hs
  by_cases h16 : n < 20449
  · exact subinterval15_16 (by omega) h16 hs
  by_cases h32 : n < 20465
  · exact subinterval15_32 (by omega) h32 hs
  exact subinterval15_48 (by omega) hu hs

theorem fifteen_support_block_3 {n : ℕ} (hl : 19457 ≤ n) (hu : n < 20481)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 19521
  · exact interval0 (by omega) h0 hs
  by_cases h1 : n < 19585
  · exact interval1 (by omega) h1 hs
  by_cases h2 : n < 19649
  · exact interval2 (by omega) h2 hs
  by_cases h3 : n < 19713
  · exact interval3 (by omega) h3 hs
  by_cases h4 : n < 19777
  · exact interval4 (by omega) h4 hs
  by_cases h5 : n < 19841
  · exact interval5 (by omega) h5 hs
  by_cases h6 : n < 19905
  · exact interval6 (by omega) h6 hs
  by_cases h7 : n < 19969
  · exact interval7 (by omega) h7 hs
  by_cases h8 : n < 20033
  · exact interval8 (by omega) h8 hs
  by_cases h9 : n < 20097
  · exact interval9 (by omega) h9 hs
  by_cases h10 : n < 20161
  · exact interval10 (by omega) h10 hs
  by_cases h11 : n < 20225
  · exact interval11 (by omega) h11 hs
  by_cases h12 : n < 20289
  · exact interval12 (by omega) h12 hs
  by_cases h13 : n < 20353
  · exact interval13 (by omega) h13 hs
  by_cases h14 : n < 20417
  · exact interval14 (by omega) h14 hs
  exact interval15 (by omega) hu hs

end Erdos1160.FiniteRange
