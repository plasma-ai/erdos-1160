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

private def witnesses0_0 : List ℕ := [1733, 751, 22531, 131, 37, 593, 4507, 313, 727, 191, 683, 1, 22541, 13, 22543, 1409]

private theorem subinterval0_0 {n : ℕ} (hl : 22529 ≤ n) (hu : n < 22545)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22529 witnesses0_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_16 : List ℕ := [167, 11273, 3221, 1879, 22549, 41, 7517, 2819, 1187, 179, 347, 5639, 103, 11279, 1327, 0]

private theorem subinterval0_16 {n : ℕ} (hl : 22545 ≤ n) (hu : n < 22561)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22545 witnesses0_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_32 : List ℕ := [293, 389, 109, 5641, 4513, 3761, 22567, 31, 7523, 61, 22571, 19, 22573, 11287, 43, 83]

private theorem subinterval0_32 {n : ℕ} (hl : 22561 ≤ n) (hu : n < 22577)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22561 witnesses0_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_48 : List ℕ := [211, 71, 337, 1129, 193, 1613, 2053, 941, 4517, 491, 7529, 5647, 461, 251, 41, 353]

private theorem subinterval0_48 {n : ℕ} (hl : 22577 ≤ n) (hu : n < 22593)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22577 witnesses0_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval0 {n : ℕ} (hl : 22529 ≤ n) (hu : n < 22593)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 22545
  · exact subinterval0_0 (by omega) h0 hs
  by_cases h16 : n < 22561
  · exact subinterval0_16 (by omega) h16 hs
  by_cases h32 : n < 22577
  · exact subinterval0_32 (by omega) h32 hs
  exact subinterval0_48 (by omega) hu hs

private def witnesses1_0 : List ℕ := [443, 79, 4519, 269, 383, 11299, 31, 113, 233, 3767, 3229, 5651, 137, 127, 47, 157]

private theorem subinterval1_0 {n : ℕ} (hl : 22593 ≤ n) (hu : n < 22609)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22593 witnesses1_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_16 : List ℕ := [983, 19, 7537, 5653, 22613, 3769, 4523, 257, 359, 263, 22619, 13, 22621, 11311, 7541, 101]

private theorem subinterval1_16 {n : ℕ} (hl : 22609 ≤ n) (hu : n < 22625)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22609 witnesses1_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_32 : List ℕ := [181, 419, 17, 5657, 397, 73, 61, 41, 1741, 11317, 503, 5659, 22637, 11, 22639, 283]

private theorem subinterval1_32 {n : ℕ} (hl : 22625 ≤ n) (hu : n < 22641)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22625 witnesses1_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_48 : List ℕ := [7547, 11321, 22643, 37, 647, 67, 7549, 149, 71, 151, 22651, 809, 839, 241, 197, 59]

private theorem subinterval1_48 {n : ℕ} (hl : 22641 ≤ n) (hu : n < 22657)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22641 witnesses1_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval1 {n : ℕ} (hl : 22593 ≤ n) (hu : n < 22657)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 22609
  · exact subinterval1_0 (by omega) h0 hs
  by_cases h16 : n < 22625
  · exact subinterval1_16 (by omega) h16 hs
  by_cases h32 : n < 22641
  · exact subinterval1_32 (by omega) h32 hs
  exact subinterval1_48 (by omega) hu hs

private def witnesses2_0 : List ℕ := [163, 11329, 83, 103, 43, 1259, 173, 2833, 1511, 1619, 1193, 1889, 22669, 2267, 229, 109]

private theorem subinterval2_0 {n : ℕ} (hl : 22657 ≤ n) (hu : n < 22673)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22657 witnesses2_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_16 : List ℕ := [79, 3779, 907, 5669, 7559, 29, 22679, 0, 613, 1031, 7561, 107, 349, 199, 463, 709]

private theorem subinterval2_16 {n : ℕ} (hl : 22673 ≤ n) (hu : n < 22689)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22673 witnesses2_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_32 : List ℕ := [2521, 2269, 22691, 31, 2063, 1621, 89, 2837, 22697, 97, 22699, 227, 47, 11351, 311, 1]

private theorem subinterval2_32 {n : ℕ} (hl : 22689 ≤ n) (hu : n < 22705)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22689 witnesses2_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_48 : List ℕ := [239, 11353, 1, 811, 22709, 757, 1747, 167, 113, 277, 59, 631, 22717, 307, 7573, 71]

private theorem subinterval2_48 {n : ℕ} (hl : 22705 ≤ n) (hu : n < 22721)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22705 witnesses2_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval2 {n : ℕ} (hl : 22657 ≤ n) (hu : n < 22721)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 22673
  · exact subinterval2_0 (by omega) h0 hs
  by_cases h16 : n < 22689
  · exact subinterval2_16 (by omega) h16 hs
  by_cases h32 : n < 22705
  · exact subinterval2_32 (by omega) h32 hs
  exact subinterval2_48 (by omega) hu hs

private def witnesses3_0 : List ℕ := [22721, 541, 733, 23, 101, 1033, 22727, 947, 191, 2273, 7577, 5683, 179, 421, 4547, 29]

private theorem subinterval3_0 {n : ℕ} (hl : 22721 ≤ n) (hu : n < 22737)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22721 witnesses3_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_16 : List ℕ := [53, 11369, 22739, 379, 22741, 137, 1, 2843, 4549, 223, 43, 47, 7583, 13, 22751, 79]

private theorem subinterval3_16 {n : ℕ} (hl : 22737 ≤ n) (hu : n < 22753)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22737 witnesses3_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_32 : List ℕ := [373, 367, 41, 5689, 3251, 3793, 2069, 569, 281, 599, 103, 271, 157, 11383, 7589, 1423]

private theorem subinterval3_32 {n : ℕ} (hl : 22753 ≤ n) (hu : n < 22769)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22753 witnesses3_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_48 : List ℕ := [22769, 23, 3253, 5693, 7591, 193, 911, 73, 22777, 1627, 2531, 67, 109, 3797, 22783, 89]

private theorem subinterval3_48 {n : ℕ} (hl : 22769 ≤ n) (hu : n < 22785)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22769 witnesses3_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval3 {n : ℕ} (hl : 22721 ≤ n) (hu : n < 22785)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 22737
  · exact subinterval3_0 (by omega) h0 hs
  by_cases h16 : n < 22753
  · exact subinterval3_16 (by omega) h16 hs
  by_cases h32 : n < 22769
  · exact subinterval3_32 (by omega) h32 hs
  exact subinterval3_48 (by omega) hu hs

private def witnesses4_0 : List ℕ := [31, 11393, 22787, 211, 1753, 53, 107, 37, 991, 131, 97, 139, 149, 11399, 3257, 0]

private theorem subinterval4_0 {n : ℕ} (hl : 22785 ≤ n) (hu : n < 22801)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22785 witnesses4_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_16 : List ℕ := [1, 877, 691, 5701, 4561, 181, 22807, 2851, 7603, 2281, 22811, 1901, 3259, 61, 5, 31]

private theorem subinterval4_16 {n : ℕ} (hl : 22801 ≤ n) (hu : n < 22817)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22801 witnesses4_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_32 : List ℕ := [22817, 3803, 1201, 163, 7607, 11411, 787, 317, 83, 113, 1087, 439, 617, 761, 79, 1427]

private theorem subinterval4_32 {n : ℕ} (hl : 22817 ≤ n) (hu : n < 22833)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22817 witnesses4_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_48 : List ℕ := [59, 233, 4567, 173, 557, 601, 331, 571, 251, 47, 431, 5711, 1523, 11423, 67, 17]

private theorem subinterval4_48 {n : ℕ} (hl : 22833 ≤ n) (hu : n < 22849)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22833 witnesses4_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval4 {n : ℕ} (hl : 22785 ≤ n) (hu : n < 22849)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 22801
  · exact subinterval4_0 (by omega) h0 hs
  by_cases h16 : n < 22817
  · exact subinterval4_16 (by omega) h16 hs
  by_cases h32 : n < 22833
  · exact subinterval4_32 (by omega) h32 hs
  exact subinterval4_48 (by omega) hu hs

private def witnesses5_0 : List ℕ := [313, 457, 2539, 197, 22853, 293, 653, 2857, 401, 1039, 22859, 127, 22861, 71, 7621, 1429]

private theorem subinterval5_0 {n : ℕ} (hl : 22849 ≤ n) (hu : n < 22865)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22849 witnesses5_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_16 : List ℕ := [269, 103, 1759, 5717, 1, 2287, 22871, 953, 257, 11437, 61, 43, 22877, 41, 167, 11]

private theorem subinterval5_16 {n : ℕ} (hl : 22865 ≤ n) (hu : n < 22881)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22865 witnesses5_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_32 : List ℕ := [263, 673, 467, 1907, 199, 11443, 2543, 2861, 487, 109, 2081, 97, 587, 11447, 241, 0]

private theorem subinterval5_32 {n : ℕ} (hl : 22881 ≤ n) (hu : n < 22897)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22881 witnesses5_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_48 : List ℕ := [3271, 2, 449, 229, 22901, 347, 619, 409, 509, 881, 22907, 83, 739, 79, 1091, 179]

private theorem subinterval5_48 {n : ℕ} (hl : 22897 ≤ n) (hu : n < 22913)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22897 witnesses5_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval5 {n : ℕ} (hl : 22849 ≤ n) (hu : n < 22913)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 22865
  · exact subinterval5_0 (by omega) h0 hs
  by_cases h16 : n < 22881
  · exact subinterval5_16 (by omega) h16 hs
  by_cases h32 : n < 22897
  · exact subinterval5_32 (by omega) h32 hs
  exact subinterval5_48 (by omega) hu hs

private def witnesses6_0 : List ℕ := [2083, 67, 4583, 337, 7639, 1637, 43, 191, 22921, 157, 283, 521, 131, 3821, 227, 1433]

private theorem subinterval6_0 {n : ℕ} (hl : 22913 ≤ n) (hu : n < 22929)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22913 witnesses6_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_16 : List ℕ := [7643, 2293, 997, 0, 71, 11467, 139, 61, 22937, 3823, 113, 37, 2549, 11471, 22943, 239]

private theorem subinterval6_16 {n : ℕ} (hl : 22929 ≤ n) (hu : n < 22945)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22929 witnesses6_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_32 : List ℕ := [353, 149, 7649, 5737, 433, 17, 389, 151, 1093, 499, 4591, 1913, 2087, 883, 2551, 41]

private theorem subinterval6_32 {n : ℕ} (hl : 22945 ≤ n) (hu : n < 22961)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22945 witnesses6_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_48 : List ℕ := [22961, 89, 22963, 5741, 1531, 11483, 193, 29, 223, 2297, 31, 5743, 22973, 547, 919, 359]

private theorem subinterval6_48 {n : ℕ} (hl : 22961 ≤ n) (hu : n < 22977)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22961 witnesses6_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval6 {n : ℕ} (hl : 22913 ≤ n) (hu : n < 22977)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 22929
  · exact subinterval6_0 (by omega) h0 hs
  by_cases h16 : n < 22945
  · exact subinterval6_16 (by omega) h16 hs
  by_cases h32 : n < 22961
  · exact subinterval6_32 (by omega) h32 hs
  exact subinterval6_48 (by omega) hu hs

private def witnesses7_0 : List ℕ := [37, 11489, 2089, 383, 67, 11491, 163, 1, 4597, 1277, 181, 821, 97, 19, 277, 479]

private theorem subinterval7_0 {n : ℕ} (hl : 22977 ≤ n) (hu : n < 22993)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22977 witnesses7_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_16 : List ℕ := [22993, 11497, 73, 5749, 61, 3833, 211, 23, 41, 53, 23003, 71, 107, 11503, 7669, 719]

private theorem subinterval7_16 {n : ℕ} (hl : 22993 ≤ n) (hu : n < 23009)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 22993 witnesses7_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_32 : List ℕ := [173, 59, 23011, 523, 2557, 311, 4603, 137, 23017, 677, 7673, 1151, 23021, 1279, 23, 1439]

private theorem subinterval7_32 {n : ℕ} (hl : 23009 ≤ n) (hu : n < 23025)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23009 witnesses7_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_48 : List ℕ := [307, 397, 23027, 101, 23029, 47, 853, 2879, 743, 349, 271, 443, 1097, 11519, 23039, 0]

private theorem subinterval7_48 {n : ℕ} (hl : 23025 ≤ n) (hu : n < 23041)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23025 witnesses7_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval7 {n : ℕ} (hl : 22977 ≤ n) (hu : n < 23041)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 22993
  · exact subinterval7_0 (by omega) h0 hs
  by_cases h16 : n < 23009
  · exact subinterval7_16 (by omega) h16 hs
  by_cases h32 : n < 23025
  · exact subinterval7_32 (by omega) h32 hs
  exact subinterval7_48 (by omega) hu hs

private def witnesses8_0 : List ℕ := [23041, 281, 7681, 823, 419, 167, 1213, 67, 197, 461, 89, 113, 23053, 11527, 53, 131]

private theorem subinterval8_0 {n : ℕ} (hl : 23041 ≤ n) (hu : n < 23057)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23041 witnesses8_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_16 : List ℕ := [23057, 61, 23059, 1153, 7687, 887, 23063, 1, 659, 607, 233, 79, 59, 769, 23071, 103]

private theorem subinterval8_16 {n : ℕ} (hl : 23057 ≤ n) (hu : n < 23073)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23057 witnesses8_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_32 : List ℕ := [7691, 139, 71, 641, 491, 1049, 157, 577, 23081, 3847, 563, 199, 19, 97, 23087, 37]

private theorem subinterval8_32 {n : ℕ} (hl : 23073 ≤ n) (hu : n < 23089)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23073 witnesses8_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_48 : List ℕ := [2099, 2309, 179, 251, 3299, 1283, 149, 2887, 7699, 11549, 23099, 0, 1777, 11551, 151, 1]

private theorem subinterval8_48 {n : ℕ} (hl : 23089 ≤ n) (hu : n < 23105)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23089 witnesses8_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval8 {n : ℕ} (hl : 23041 ≤ n) (hu : n < 23105)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 23057
  · exact subinterval8_0 (by omega) h0 hs
  by_cases h16 : n < 23073
  · exact subinterval8_16 (by omega) h16 hs
  by_cases h32 : n < 23089
  · exact subinterval8_32 (by omega) h32 hs
  exact subinterval8_48 (by omega) hu hs

private def witnesses9_0 : List ℕ := [4621, 3851, 3301, 109, 7703, 2311, 191, 0, 797, 127, 67, 5779, 23117, 3853, 379, 1]

private theorem subinterval9_0 {n : ℕ} (hl : 23105 ≤ n) (hu : n < 23121)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23105 witnesses9_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_16 : List ℕ := [367, 1051, 1217, 47, 37, 373, 593, 59, 229, 257, 23131, 5783, 701, 269, 661, 241]

private theorem subinterval9_16 {n : ℕ} (hl : 23121 ≤ n) (hu : n < 23137)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23121 witnesses9_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_32 : List ℕ := [1361, 503, 857, 89, 317, 29, 23143, 263, 1543, 163, 293, 643, 3307, 463, 7717, 1447]

private theorem subinterval9_32 {n : ℕ} (hl : 23137 ≤ n) (hu : n < 23153)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23137 witnesses9_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_48 : List ℕ := [137, 227, 421, 827, 83, 11579, 23159, 193, 53, 313, 1103, 5791, 113, 11, 23167, 181]

private theorem subinterval9_48 {n : ℕ} (hl : 23153 ≤ n) (hu : n < 23169)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23153 witnesses9_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval9 {n : ℕ} (hl : 23105 ≤ n) (hu : n < 23169)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 23121
  · exact subinterval9_0 (by omega) h0 hs
  by_cases h16 : n < 23137
  · exact subinterval9_16 (by omega) h16 hs
  by_cases h32 : n < 23153
  · exact subinterval9_32 (by omega) h32 hs
  exact subinterval9_48 (by omega) hu hs

private def witnesses10_0 : List ℕ := [7723, 331, 47, 1931, 23173, 11587, 103, 2897, 43, 3863, 1783, 61, 7727, 173, 239, 0]

private theorem subinterval10_0 {n : ℕ} (hl : 23169 ≤ n) (hu : n < 23185)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23169 witnesses10_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_16 : List ℕ := [4637, 11593, 131, 1, 23189, 773, 3313, 223, 859, 11597, 4639, 1933, 23197, 1657, 37, 29]

private theorem subinterval10_16 {n : ℕ} (hl : 23185 ≤ n) (hu : n < 23201)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23185 witnesses10_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_32 : List ℕ := [23201, 1289, 23203, 5801, 17, 283, 1009, 967, 23209, 211, 2579, 829, 167, 73, 4643, 1451]

private theorem subinterval10_32 {n : ℕ} (hl : 23201 ≤ n) (hu : n < 23217)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23201 witnesses10_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_48 : List ℕ := [109, 47, 107, 43, 2111, 683, 7741, 2903, 929, 79, 23227, 5807, 89, 101, 1787, 1]

private theorem subinterval10_48 {n : ℕ} (hl : 23217 ≤ n) (hu : n < 23233)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23217 witnesses10_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval10 {n : ℕ} (hl : 23169 ≤ n) (hu : n < 23233)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 23185
  · exact subinterval10_0 (by omega) h0 hs
  by_cases h16 : n < 23201
  · exact subinterval10_16 (by omega) h16 hs
  by_cases h32 : n < 23217
  · exact subinterval10_32 (by omega) h32 hs
  exact subinterval10_48 (by omega) hu hs

private def witnesses11_0 : List ℕ := [3319, 11617, 1549, 157, 1223, 1291, 1367, 83, 127, 11621, 2113, 149, 4649, 197, 41, 1453]

private theorem subinterval11_0 {n : ℕ} (hl : 23233 ≤ n) (hu : n < 23249)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23233 witnesses11_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_16 : List ℕ := [347, 2, 23251, 5813, 337, 151, 4651, 0, 1789, 401, 7753, 1163, 3323, 3877, 541, 727]

private theorem subinterval11_16 {n : ℕ} (hl : 23249 ≤ n) (hu : n < 23265)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23249 witnesses11_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_32 : List ℕ := [47, 11633, 439, 277, 23269, 179, 7757, 2909, 17, 431, 19, 1, 7759, 113, 23279, 97]

private theorem subinterval11_32 {n : ℕ} (hl : 23265 ≤ n) (hu : n < 23281)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23265 witnesses11_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_48 : List ℕ := [751, 1663, 199, 5821, 4657, 3881, 73, 71, 1109, 137, 23291, 647, 23293, 613, 1553, 1]

private theorem subinterval11_48 {n : ℕ} (hl : 23281 ≤ n) (hu : n < 23297)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23281 witnesses11_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval11 {n : ℕ} (hl : 23233 ≤ n) (hu : n < 23297)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 23249
  · exact subinterval11_0 (by omega) h0 hs
  by_cases h16 : n < 23265
  · exact subinterval11_16 (by omega) h16 hs
  by_cases h32 : n < 23281
  · exact subinterval11_32 (by omega) h32 hs
  exact subinterval11_48 (by omega) hu hs

private def witnesses12_0 : List ℕ := [23297, 353, 1013, 233, 863, 191, 3329, 971, 79, 271, 457, 5827, 163, 37, 23311, 47]

private theorem subinterval12_0 {n : ℕ} (hl : 23297 ≤ n) (hu : n < 23313)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23297 witnesses12_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_16 : List ℕ := [409, 11657, 4663, 67, 3331, 131, 2591, 53, 23321, 2, 281, 17, 311, 109, 23327, 1]

private theorem subinterval12_16 {n : ℕ} (hl : 23313 ≤ n) (hu : n < 23329)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23313 witnesses12_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_32 : List ℕ := [569, 2333, 101, 307, 23333, 3889, 359, 2917, 2593, 1667, 23339, 389, 1373, 1061, 251, 1459]

private theorem subinterval12_32 {n : ℕ} (hl : 23329 ≤ n) (hu : n < 23345)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23329 witnesses12_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_48 : List ℕ := [29, 1297, 631, 449, 181, 467, 1229, 139, 193, 11677, 173, 5839, 23357, 229, 71, 73]

private theorem subinterval12_48 {n : ℕ} (hl : 23345 ≤ n) (hu : n < 23361)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23345 witnesses12_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval12 {n : ℕ} (hl : 23297 ≤ n) (hu : n < 23361)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 23313
  · exact subinterval12_0 (by omega) h0 hs
  by_cases h16 : n < 23329
  · exact subinterval12_16 (by omega) h16 hs
  by_cases h32 : n < 23345
  · exact subinterval12_32 (by omega) h32 hs
  exact subinterval12_48 (by omega) hu hs

private def witnesses13_0 : List ℕ := [599, 11681, 383, 59, 4673, 1669, 7789, 127, 23369, 41, 23371, 5843, 53, 31, 17, 487]

private theorem subinterval13_0 {n : ℕ} (hl : 23361 ≤ n) (hu : n < 23377)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23361 witnesses13_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_16 : List ℕ := [241, 11689, 7793, 167, 227, 433, 349, 79, 1559, 1063, 257, 1949, 1231, 2339, 113, 43]

private theorem subinterval13_16 {n : ℕ} (hl : 23377 ≤ n) (hu : n < 23393)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23377 witnesses13_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_32 : List ℕ := [157, 557, 4679, 5849, 709, 11699, 23399, 0, 3343, 11701, 269, 5851, 151, 83, 263, 0]

private theorem subinterval13_32 {n : ℕ} (hl : 23393 ≤ n) (hu : n < 23409)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23393 witnesses13_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_48 : List ℕ := [1, 2341, 571, 1951, 1801, 509, 223, 2927, 23417, 1301, 2129, 1171, 211, 239, 397, 61]

private theorem subinterval13_48 {n : ℕ} (hl : 23409 ≤ n) (hu : n < 23425)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23409 witnesses13_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval13 {n : ℕ} (hl : 23361 ≤ n) (hu : n < 23425)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 23377
  · exact subinterval13_0 (by omega) h0 hs
  by_cases h16 : n < 23393
  · exact subinterval13_16 (by omega) h16 hs
  by_cases h32 : n < 23409
  · exact subinterval13_32 (by omega) h32 hs
  exact subinterval13_48 (by omega) hu hs

private def witnesses14_0 : List ℕ := [937, 53, 137, 5857, 3347, 71, 23431, 101, 107, 11717, 109, 0, 1019, 11719, 601, 293]

private theorem subinterval14_0 {n : ℕ} (hl : 23425 ≤ n) (hu : n < 23441)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23425 witnesses14_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_16 : List ℕ := [2131, 3907, 197, 5861, 521, 617, 23447, 977, 179, 67, 7817, 41, 499, 1303, 4691, 733]

private theorem subinterval14_16 {n : ℕ} (hl : 23441 ≤ n) (hu : n < 23457)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23441 witnesses14_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_32 : List ℕ := [1117, 317, 23459, 23, 809, 11731, 79, 419, 13, 3911, 757, 5867, 7823, 2347, 479, 163]

private theorem subinterval14_32 {n : ℕ} (hl : 23457 ≤ n) (hu : n < 23473)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23457 witnesses14_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_48 : List ℕ := [23473, 97, 313, 5869, 1381, 43, 443, 587, 2609, 199, 1021, 103, 61, 11743, 7829, 367]

private theorem subinterval14_48 {n : ℕ} (hl : 23473 ≤ n) (hu : n < 23489)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23473 witnesses14_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval14 {n : ℕ} (hl : 23425 ≤ n) (hu : n < 23489)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 23441
  · exact subinterval14_0 (by omega) h0 hs
  by_cases h16 : n < 23457
  · exact subinterval14_16 (by omega) h16 hs
  by_cases h32 : n < 23473
  · exact subinterval14_32 (by omega) h32 hs
  exact subinterval14_48 (by omega) hu hs

private def witnesses15_0 : List ℕ := [283, 29, 139, 839, 191, 691, 127, 89, 23497, 379, 373, 47, 331, 3917, 1237, 113]

private theorem subinterval15_0 {n : ℕ} (hl : 23489 ≤ n) (hu : n < 23505)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23489 witnesses15_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_16 : List ℕ := [1567, 73, 2137, 653, 23509, 2351, 461, 2939, 3359, 3919, 4703, 5879, 67, 1069, 811, 0]

private theorem subinterval15_16 {n : ℕ} (hl : 23505 ≤ n) (hu : n < 23521)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23505 witnesses15_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_32 : List ℕ := [547, 619, 7841, 5881, 941, 1307, 3361, 173, 31, 181, 23531, 53, 233, 2, 523, 1471]

private theorem subinterval15_32 {n : ℕ} (hl : 23521 ≤ n) (hu : n < 23537)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23521 witnesses15_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_48 : List ℕ := [23537, 3923, 23539, 107, 59, 149, 1811, 109, 277, 193, 167, 1, 23549, 157, 2141, 23]

private theorem subinterval15_48 {n : ℕ} (hl : 23537 ≤ n) (hu : n < 23553)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 23537 witnesses15_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval15 {n : ℕ} (hl : 23489 ≤ n) (hu : n < 23553)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 23505
  · exact subinterval15_0 (by omega) h0 hs
  by_cases h16 : n < 23521
  · exact subinterval15_16 (by omega) h16 hs
  by_cases h32 : n < 23537
  · exact subinterval15_32 (by omega) h32 hs
  exact subinterval15_48 (by omega) hu hs

theorem fifteen_support_block_6 {n : ℕ} (hl : 22529 ≤ n) (hu : n < 23553)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 22593
  · exact interval0 (by omega) h0 hs
  by_cases h1 : n < 22657
  · exact interval1 (by omega) h1 hs
  by_cases h2 : n < 22721
  · exact interval2 (by omega) h2 hs
  by_cases h3 : n < 22785
  · exact interval3 (by omega) h3 hs
  by_cases h4 : n < 22849
  · exact interval4 (by omega) h4 hs
  by_cases h5 : n < 22913
  · exact interval5 (by omega) h5 hs
  by_cases h6 : n < 22977
  · exact interval6 (by omega) h6 hs
  by_cases h7 : n < 23041
  · exact interval7 (by omega) h7 hs
  by_cases h8 : n < 23105
  · exact interval8 (by omega) h8 hs
  by_cases h9 : n < 23169
  · exact interval9 (by omega) h9 hs
  by_cases h10 : n < 23233
  · exact interval10 (by omega) h10 hs
  by_cases h11 : n < 23297
  · exact interval11 (by omega) h11 hs
  by_cases h12 : n < 23361
  · exact interval12 (by omega) h12 hs
  by_cases h13 : n < 23425
  · exact interval13 (by omega) h13 hs
  by_cases h14 : n < 23489
  · exact interval14 (by omega) h14 hs
  exact interval15 (by omega) hu hs

end Erdos1160.FiniteRange
