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

private def witnesses0_0 : List ℕ := [3511, 12289, 2731, 1229, 523, 241, 61, 439, 149, 647, 1069, 683, 367, 2459, 1171, 53]

private theorem subinterval0_0 {n : ℕ} (hl : 24577 ≤ n) (hu : n < 24593)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24577 witnesses0_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_16 : List ℕ := [24593, 4099, 4919, 43, 911, 251, 1447, 41, 337, 12301, 139, 6151, 37, 1367, 2237, 769]

private theorem subinterval0_16 {n : ℕ} (hl : 24593 ≤ n) (hu : n < 24609)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24593 witnesses0_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_32 : List ℕ := [631, 107, 24611, 293, 163, 397, 547, 181, 239, 373, 3517, 1231, 283, 947, 24623, 0]

private theorem subinterval0_32 {n : ℕ} (hl : 24609 ≤ n) (hu : n < 24625)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24609 witnesses0_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_48 : List ℕ := [197, 1759, 8209, 131, 2239, 821, 24631, 3079, 23, 113, 379, 2053, 347, 127, 191, 0]

private theorem subinterval0_48 {n : ℕ} (hl : 24625 ≤ n) (hu : n < 24641)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24625 witnesses0_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval0 {n : ℕ} (hl : 24577 ≤ n) (hu : n < 24641)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 24593
  · exact subinterval0_0 (by omega) h0 hs
  by_cases h16 : n < 24609
  · exact subinterval0_16 (by omega) h16 hs
  by_cases h32 : n < 24625
  · exact subinterval0_32 (by omega) h32 hs
  exact subinterval0_48 (by omega) hu hs

private def witnesses1_0 : List ℕ := [601, 2, 1297, 101, 53, 12323, 503, 79, 1, 29, 83, 6163, 277, 587, 4931, 67]

private theorem subinterval1_0 {n : ℕ} (hl : 24641 ≤ n) (hu : n < 24657)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24641 witnesses1_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_16 : List ℕ := [8219, 12329, 24659, 137, 271, 59, 8221, 3083, 4933, 4111, 1451, 881, 2741, 2467, 24671, 257]

private theorem subinterval1_16 {n : ℕ} (hl : 24657 ≤ n) (hu : n < 24673)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24657 witnesses1_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_32 : List ℕ := [2243, 73, 47, 199, 24677, 457, 37, 617, 433, 43, 24683, 17, 4937, 12343, 211, 1543]

private theorem subinterval1_32 {n : ℕ} (hl : 24673 ≤ n) (hu : n < 24689)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24673 witnesses1_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_48 : List ℕ := [3527, 823, 24691, 6173, 8231, 12347, 449, 0, 24697, 233, 8233, 19, 1453, 179, 3529, 193]

private theorem subinterval1_48 {n : ℕ} (hl : 24689 ≤ n) (hu : n < 24705)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24689 witnesses1_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval1 {n : ℕ} (hl : 24641 ≤ n) (hu : n < 24705)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 24657
  · exact subinterval1_0 (by omega) h0 hs
  by_cases h16 : n < 24673
  · exact subinterval1_16 (by omega) h16 hs
  by_cases h32 : n < 24689
  · exact subinterval1_32 (by omega) h32 hs
  exact subinterval1_48 (by omega) hu hs

private def witnesses2_0 : List ℕ := [61, 1123, 797, 71, 24709, 353, 8237, 3089, 1901, 1373, 4943, 167, 107, 727, 1301, 103]

private theorem subinterval2_0 {n : ℕ} (hl : 24705 ≤ n) (hu : n < 24721)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24705 witnesses2_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_16 : List ℕ := [419, 263, 67, 883, 43, 317, 313, 281, 8243, 2473, 3533, 229, 24733, 149, 97, 773]

private theorem subinterval2_16 {n : ℕ} (hl : 24721 ≤ n) (hu : n < 24737)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24721 witnesses2_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_32 : List ℕ := [853, 31, 173, 1237, 2749, 139, 227, 1031, 101, 12373, 113, 269, 24749, 2, 467, 1]

private theorem subinterval2_32 {n : ℕ} (hl : 24737 ≤ n) (hu : n < 24753)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24737 witnesses2_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_48 : List ℕ := [223, 12377, 4951, 2063, 1303, 12379, 131, 619, 2251, 4127, 24763, 151, 127, 61, 24767, 43]

private theorem subinterval2_48 {n : ℕ} (hl : 24753 ≤ n) (hu : n < 24769)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24753 witnesses2_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval2 {n : ℕ} (hl : 24705 ≤ n) (hu : n < 24769)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 24721
  · exact subinterval2_0 (by omega) h0 hs
  by_cases h16 : n < 24737
  · exact subinterval2_16 (by omega) h16 hs
  by_cases h32 : n < 24753
  · exact subinterval2_32 (by omega) h32 hs
  exact subinterval2_48 (by omega) hu hs

private def witnesses3_0 : List ℕ := [47, 2477, 359, 563, 3539, 4129, 991, 163, 2753, 953, 349, 59, 24781, 12391, 751, 1549]

private theorem subinterval3_0 {n : ℕ} (hl : 24769 ≤ n) (hu : n < 24785)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24769 witnesses3_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_16 : List ℕ := [4957, 17, 3541, 6197, 8263, 67, 1907, 1033, 24793, 23, 29, 6199, 181, 4133, 24799, 0]

private theorem subinterval3_16 {n : ℕ} (hl : 24785 ≤ n) (hu : n < 24801)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24785 witnesses3_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_32 : List ℕ := [1181, 12401, 1459, 53, 41, 157, 8269, 443, 24809, 827, 577, 6203, 919, 653, 709, 47]

private theorem subinterval3_32 {n : ℕ} (hl : 24801 ≤ n) (hu : n < 24817)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24801 witnesses3_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_48 : List ℕ := [83, 12409, 8273, 73, 24821, 197, 241, 107, 331, 12413, 61, 2069, 3547, 191, 89, 97]

private theorem subinterval3_48 {n : ℕ} (hl : 24817 ≤ n) (hu : n < 24833)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24817 witnesses3_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval3 {n : ℕ} (hl : 24769 ≤ n) (hu : n < 24833)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 24785
  · exact subinterval3_0 (by omega) h0 hs
  by_cases h16 : n < 24801
  · exact subinterval3_16 (by omega) h16 hs
  by_cases h32 : n < 24817
  · exact subinterval3_32 (by omega) h32 hs
  exact subinterval3_48 (by omega) hu hs

private def witnesses4_0 : List ℕ := [1307, 4139, 4967, 887, 487, 1129, 421, 23, 24841, 12421, 3, 6211, 4969, 101, 24847, 1553]

private theorem subinterval4_0 {n : ℕ} (hl : 24833 ≤ n) (hu : n < 24849)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24833 witnesses4_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_16 : List ℕ := [251, 71, 24851, 109, 857, 43, 1657, 239, 67, 1381, 24859, 113, 8287, 401, 47, 0]

private theorem subinterval4_16 {n : ℕ} (hl : 24849 ≤ n) (hu : n < 24865)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24849 witnesses4_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_32 : List ℕ := [4973, 12433, 307, 6217, 1913, 829, 19, 3109, 8291, 12437, 199, 691, 24877, 1777, 8293, 311]

private theorem subinterval4_32 {n : ℕ} (hl : 24865 ≤ n) (hu : n < 24881)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24865 witnesses4_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_48 : List ℕ := [179, 29, 167, 6221, 79, 541, 607, 61, 24889, 131, 8297, 127, 73, 461, 383, 389]

private theorem subinterval4_48 {n : ℕ} (hl : 24881 ≤ n) (hu : n < 24897)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24881 witnesses4_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval4 {n : ℕ} (hl : 24833 ≤ n) (hu : n < 24897)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 24849
  · exact subinterval4_0 (by omega) h0 hs
  by_cases h16 : n < 24865
  · exact subinterval4_16 (by omega) h16 hs
  by_cases h32 : n < 24881
  · exact subinterval4_32 (by omega) h32 hs
  exact subinterval4_48 (by omega) hu hs

private def witnesses5_0 : List ℕ := [193, 211, 3557, 83, 673, 12451, 2767, 283, 293, 593, 24907, 479, 23, 53, 859, 173]

private theorem subinterval5_0 {n : ℕ} (hl : 24897 ≤ n) (hu : n < 24913)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24897 witnesses5_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_16 : List ℕ := [3559, 12457, 151, 6229, 24917, 4153, 24919, 89, 71, 733, 24923, 67, 997, 103, 1187, 41]

private theorem subinterval5_16 {n : ℕ} (hl : 24913 ≤ n) (hu : n < 24929)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24913 witnesses5_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_32 : List ℕ := [257, 277, 233, 271, 8311, 137, 4987, 1039, 2267, 337, 163, 43, 509, 4157, 24943, 1559]

private theorem subinterval5_32 {n : ℕ} (hl : 24929 ≤ n) (hu : n < 24945)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24929 witnesses5_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_48 : List ℕ := [1663, 12473, 101, 0, 409, 499, 8317, 3119, 24953, 4159, 31, 367, 59, 12479, 2269, 0]

private theorem subinterval5_48 {n : ℕ} (hl : 24945 ≤ n) (hu : n < 24961)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24945 witnesses5_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval5 {n : ℕ} (hl : 24897 ≤ n) (hu : n < 24961)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 24913
  · exact subinterval5_0 (by omega) h0 hs
  by_cases h16 : n < 24929
  · exact subinterval5_16 (by omega) h16 hs
  by_cases h32 : n < 24945
  · exact subinterval5_32 (by omega) h32 hs
  exact subinterval5_48 (by omega) hu hs

private def witnesses6_0 : List ℕ := [229, 1783, 157, 1, 4993, 73, 24967, 3121, 41, 227, 24971, 2081, 113, 12487, 1, 223]

private theorem subinterval6_0 {n : ℕ} (hl : 24961 ≤ n) (hu : n < 24977)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24961 witnesses6_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_16 : List ℕ := [24977, 181, 24979, 1249, 757, 12491, 83, 347, 263, 13, 8329, 6247, 24989, 2, 373, 71]

private theorem subinterval6_16 {n : ℕ} (hl : 24977 ≤ n) (hu : n < 24993)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24977 witnesses6_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_32 : List ℕ := [2777, 12497, 4999, 2083, 3571, 431, 641, 1, 1087, 463, 2273, 47, 1667, 12503, 1471, 521]

private theorem subinterval6_32 {n : ℕ} (hl : 24993 ≤ n) (hu : n < 25009)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 24993 witnesses6_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_48 : List ℕ := [281, 61, 397, 37, 25013, 379, 5003, 59, 269, 1787, 197, 139, 191, 12511, 439, 23]

private theorem subinterval6_48 {n : ℕ} (hl : 25009 ≤ n) (hu : n < 25025)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25009 witnesses6_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval6 {n : ℕ} (hl : 24961 ≤ n) (hu : n < 25025)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 24977
  · exact subinterval6_0 (by omega) h0 hs
  by_cases h16 : n < 24993
  · exact subinterval6_16 (by omega) h16 hs
  by_cases h32 : n < 25009
  · exact subinterval6_32 (by omega) h32 hs
  exact subinterval6_48 (by omega) hu hs

private def witnesses7_0 : List ℕ := [13, 97, 863, 6257, 103, 2503, 25031, 149, 25033, 12517, 1669, 569, 25037, 107, 73, 313]

private theorem subinterval7_0 {n : ℕ} (hl : 25025 ≤ n) (hu : n < 25041)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25025 witnesses7_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_16 : List ℕ := [491, 659, 317, 2087, 5009, 1789, 23, 101, 677, 167, 47, 6263, 1193, 12527, 5011, 29]

private theorem subinterval7_16 {n : ℕ} (hl : 25041 ≤ n) (hu : n < 25057)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25041 witnesses7_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_32 : List ℕ := [25057, 67, 8353, 179, 1319, 4177, 353, 241, 557, 151, 3581, 2089, 53, 109, 137, 1567]

private theorem subinterval7_32 {n : ℕ} (hl : 25057 ≤ n) (hu : n < 25073)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25057 witnesses7_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_48 : List ℕ := [25073, 199, 59, 6269, 643, 12539, 809, 0, 3583, 12541, 929, 6271, 173, 113, 25087, 0]

private theorem subinterval7_48 {n : ℕ} (hl : 25073 ≤ n) (hu : n < 25089)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25073 witnesses7_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval7 {n : ℕ} (hl : 25025 ≤ n) (hu : n < 25089)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 25041
  · exact subinterval7_0 (by omega) h0 hs
  by_cases h16 : n < 25057
  · exact subinterval7_16 (by omega) h16 hs
  by_cases h32 : n < 25073
  · exact subinterval7_32 (by omega) h32 hs
  exact subinterval7_48 (by omega) hu hs

private def witnesses8_0 : List ℕ := [8363, 193, 2281, 41, 1091, 12547, 239, 3137, 25097, 89, 1321, 251, 2789, 163, 1931, 523]

private theorem subinterval8_0 {n : ℕ} (hl : 25089 ≤ n) (hu : n < 25105)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25089 witnesses8_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_16 : List ℕ := [5021, 12553, 8369, 6277, 211, 31, 25111, 73, 761, 433, 5023, 23, 25117, 661, 2791, 157]

private theorem subinterval8_16 {n : ℕ} (hl : 25105 ≤ n) (hu : n < 25121)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25105 witnesses8_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_32 : List ℕ := [25121, 53, 97, 571, 67, 739, 25127, 349, 1933, 359, 8377, 103, 613, 71, 457, 1571]

private theorem subinterval8_32 {n : ℕ} (hl : 25121 ≤ n) (hu : n < 25137)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25121 witnesses8_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_48 : List ℕ := [19, 12569, 1093, 419, 811, 967, 29, 449, 107, 127, 25147, 6287, 101, 503, 3593, 131]

private theorem subinterval8_48 {n : ℕ} (hl : 25137 ≤ n) (hu : n < 25153)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25137 witnesses8_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval8 {n : ℕ} (hl : 25089 ≤ n) (hu : n < 25153)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 25105
  · exact subinterval8_0 (by omega) h0 hs
  by_cases h16 : n < 25121
  · exact subinterval8_16 (by omega) h16 hs
  by_cases h32 : n < 25137
  · exact subinterval8_32 (by omega) h32 hs
  exact subinterval8_48 (by omega) hu hs

private def witnesses9_0 : List ℕ := [25153, 12577, 43, 331, 2287, 599, 181, 37, 8387, 547, 25163, 233, 719, 12583, 8389, 13]

private theorem subinterval9_0 {n : ℕ} (hl : 25153 ≤ n) (hu : n < 25169)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25153 witnesses9_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_16 : List ℕ := [25169, 839, 25171, 31, 2797, 307, 53, 1049, 1481, 12589, 109, 1259, 149, 1399, 25183, 787]

private theorem subinterval9_16 {n : ℕ} (hl : 25169 ≤ n) (hu : n < 25185)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25169 witnesses9_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_32 : List ℕ := [73, 257, 283, 2099, 25189, 229, 311, 67, 61, 17, 5039, 6299, 227, 293, 223, 0]

private theorem subinterval9_32 {n : ℕ} (hl : 25185 ≤ n) (hu : n < 25201)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25185 witnesses9_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_48 : List ℕ := [79, 12601, 271, 6301, 5, 4201, 277, 137, 2801, 2521, 1483, 191, 1327, 1801, 5, 197]

private theorem subinterval9_48 {n : ℕ} (hl : 25201 ≤ n) (hu : n < 25217)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25201 witnesses9_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval9 {n : ℕ} (hl : 25153 ≤ n) (hu : n < 25217)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 25169
  · exact subinterval9_0 (by omega) h0 hs
  by_cases h16 : n < 25185
  · exact subinterval9_16 (by omega) h16 hs
  by_cases h32 : n < 25201
  · exact subinterval9_32 (by omega) h32 hs
  exact subinterval9_48 (by omega) hu hs

private def witnesses10_0 : List ℕ := [167, 467, 25219, 97, 1201, 12611, 2293, 1051, 1009, 12613, 2803, 53, 25229, 2, 1097, 83]

private theorem subinterval10_0 {n : ℕ} (hl : 25217 ≤ n) (hu : n < 25233)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25217 witnesses10_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_16 : List ℕ := [647, 37, 103, 701, 25237, 12619, 179, 631, 587, 601, 25243, 6311, 17, 971, 25247, 263]

private theorem subinterval10_16 {n : ℕ} (hl : 25233 ≤ n) (hu : n < 25249)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25233 witnesses10_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_32 : List ℕ := [3607, 101, 443, 107, 25253, 61, 5051, 41, 8419, 173, 67, 421, 25261, 743, 401, 1579]

private theorem subinterval10_32 {n : ℕ} (hl : 25249 ≤ n) (hu : n < 25265)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25249 witnesses10_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_48 : List ℕ := [163, 4211, 2297, 6317, 8423, 7, 683, 0, 199, 12637, 337, 89, 157, 383, 1487, 0]

private theorem subinterval10_48 {n : ℕ} (hl : 25265 ≤ n) (hu : n < 25281)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25265 witnesses10_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval10 {n : ℕ} (hl : 25217 ≤ n) (hu : n < 25281)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 25233
  · exact subinterval10_0 (by omega) h0 hs
  by_cases h16 : n < 25249
  · exact subinterval10_16 (by omega) h16 hs
  by_cases h32 : n < 25265
  · exact subinterval10_32 (by omega) h32 hs
  exact subinterval10_48 (by omega) hu hs

private def witnesses11_0 : List ℕ := [1, 12641, 193, 43, 389, 269, 8429, 109, 19, 281, 3613, 6323, 8431, 12647, 5059, 31]

private theorem subinterval11_0 {n : ℕ} (hl : 25281 ≤ n) (hu : n < 25297)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25281 witnesses11_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_16 : List ℕ := [617, 139, 937, 23, 25301, 4217, 25303, 3163, 241, 12653, 25307, 0, 25309, 2531, 59, 113]

private theorem subinterval11_16 {n : ℕ} (hl : 25297 ≤ n) (hu : n < 25313)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25297 witnesses11_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_32 : List ℕ := [1489, 4219, 83, 6329, 97, 12659, 3617, 211, 25321, 1151, 367, 487, 1013, 67, 43, 1583]

private theorem subinterval11_32 {n : ℕ} (hl : 25313 ≤ n) (hu : n < 25329)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25313 witnesses11_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_48 : List ℕ := [8443, 149, 347, 2111, 47, 239, 563, 3167, 1949, 103, 25339, 181, 8447, 12671, 25343, 0]

private theorem subinterval11_48 {n : ℕ} (hl : 25329 ≤ n) (hu : n < 25345)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25329 witnesses11_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval11 {n : ℕ} (hl : 25281 ≤ n) (hu : n < 25345)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 25297
  · exact subinterval11_0 (by omega) h0 hs
  by_cases h16 : n < 25313
  · exact subinterval11_16 (by omega) h16 hs
  by_cases h32 : n < 25329
  · exact subinterval11_32 (by omega) h32 hs
  exact subinterval11_48 (by omega) hu hs

private def witnesses12_0 : List ℕ := [137, 29, 71, 6337, 25349, 2, 251, 3169, 313, 1811, 461, 2113, 25357, 409, 107, 317]

private theorem subinterval12_0 {n : ℕ} (hl : 25345 ≤ n) (hu : n < 25361)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25345 witnesses12_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_16 : List ℕ := [3623, 1409, 1951, 373, 89, 1153, 25367, 151, 1103, 59, 2819, 6343, 25373, 4229, 29, 61]

private theorem subinterval12_16 {n : ℕ} (hl : 25361 ≤ n) (hu : n < 25377)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25361 witnesses12_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_32 : List ℕ := [769, 12689, 619, 47, 1493, 37, 8461, 167, 5077, 4231, 479, 577, 31, 2539, 25391, 1]

private theorem subinterval12_32 {n : ℕ} (hl : 25377 ≤ n) (hu : n < 25393)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25377 witnesses12_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_48 : List ℕ := [379, 12697, 1693, 907, 233, 83, 2309, 127, 8467, 977, 191, 73, 5081, 12703, 941, 397]

private theorem subinterval12_48 {n : ℕ} (hl : 25393 ≤ n) (hu : n < 25409)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25393 witnesses12_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval12 {n : ℕ} (hl : 25345 ≤ n) (hu : n < 25409)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 25361
  · exact subinterval12_0 (by omega) h0 hs
  by_cases h16 : n < 25377
  · exact subinterval12_16 (by omega) h16 hs
  by_cases h32 : n < 25393
  · exact subinterval12_32 (by omega) h32 hs
  exact subinterval12_48 (by omega) hu hs

private def witnesses13_0 : List ℕ := [25409, 2, 25411, 6353, 197, 131, 23, 353, 3631, 179, 229, 31, 2311, 223, 25423, 227]

private theorem subinterval13_0 {n : ℕ} (hl : 25409 ≤ n) (hu : n < 25425)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25409 witnesses13_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_16 : List ℕ := [113, 12713, 541, 163, 431, 2543, 173, 1, 877, 157, 5087, 6359, 139, 79, 25439, 53]

private theorem subinterval13_16 {n : ℕ} (hl : 25425 ≤ n) (hu : n < 25441)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25425 witnesses13_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_32 : List ℕ := [103, 12721, 257, 6361, 727, 4241, 25447, 3181, 499, 509, 821, 101, 25453, 89, 1697, 43]

private theorem subinterval13_32 {n : ℕ} (hl : 25441 ≤ n) (hu : n < 25457)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25441 witnesses13_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_48 : List ℕ := [25457, 4243, 3637, 67, 41, 439, 25463, 1061, 463, 107, 653, 6367, 25469, 283, 25471, 199]

private theorem subinterval13_48 {n : ℕ} (hl : 25457 ≤ n) (hu : n < 25473)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25457 witnesses13_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval13 {n : ℕ} (hl : 25409 ≤ n) (hu : n < 25473)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 25425
  · exact subinterval13_0 (by omega) h0 hs
  by_cases h16 : n < 25441
  · exact subinterval13_16 (by omega) h16 hs
  by_cases h32 : n < 25457
  · exact subinterval13_32 (by omega) h32 hs
  exact subinterval13_48 (by omega) hu hs

private def witnesses14_0 : List ℕ := [1213, 271, 1019, 193, 349, 12739, 149, 0, 307, 137, 1499, 277, 1699, 12743, 331, 59]

private theorem subinterval14_0 {n : ℕ} (hl : 25473 ≤ n) (hu : n < 25489)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25473 witnesses14_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_16 : List ℕ := [359, 2549, 293, 6373, 53, 607, 5099, 3187, 2833, 61, 593, 0, 3643, 311, 8501, 797]

private theorem subinterval14_16 {n : ℕ} (hl : 25489 ≤ n) (hu : n < 25505)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25489 witnesses14_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_32 : List ℕ := [5101, 109, 1109, 911, 773, 2551, 263, 1063, 823, 12757, 5, 6379, 79, 4253, 151, 0]

private theorem subinterval14_32 {n : ℕ} (hl : 25505 ≤ n) (hu : n < 25521)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25505 witnesses14_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_48 : List ℕ := [181, 1823, 25523, 709, 1021, 12763, 127, 3191, 521, 37, 211, 491, 2837, 751, 5107, 0]

private theorem subinterval14_48 {n : ℕ} (hl : 25521 ≤ n) (hu : n < 25537)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25521 witnesses14_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval14 {n : ℕ} (hl : 25473 ≤ n) (hu : n < 25537)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 25489
  · exact subinterval14_0 (by omega) h0 hs
  by_cases h16 : n < 25505
  · exact subinterval14_16 (by omega) h16 hs
  by_cases h32 : n < 25521
  · exact subinterval14_32 (by omega) h32 hs
  exact subinterval14_48 (by omega) hu hs

private def witnesses15_0 : List ℕ := [25537, 2, 8513, 1277, 25541, 43, 89, 103, 131, 241, 433, 2129, 881, 73, 167, 1597]

private theorem subinterval15_0 {n : ℕ} (hl : 25537 ≤ n) (hu : n < 25553)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25537 witnesses15_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_16 : List ℕ := [101, 4259, 269, 6389, 1217, 983, 419, 0, 25561, 12781, 8521, 83, 5113, 4261, 691, 47]

private theorem subinterval15_16 {n : ℕ} (hl : 25553 ≤ n) (hu : n < 25569)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25553 witnesses15_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_32 : List ℕ := [947, 2557, 281, 2131, 239, 673, 31, 139, 25577, 29, 25579, 1279, 8527, 12791, 25583, 41]

private theorem subinterval15_32 {n : ℕ} (hl : 25569 ≤ n) (hu : n < 25585)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25569 witnesses15_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_48 : List ℕ := [43, 1163, 2843, 6397, 25589, 853, 163, 457, 449, 191, 5119, 79, 179, 12799, 53, 0]

private theorem subinterval15_48 {n : ℕ} (hl : 25585 ≤ n) (hu : n < 25601)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 25585 witnesses15_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval15 {n : ℕ} (hl : 25537 ≤ n) (hu : n < 25601)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 25553
  · exact subinterval15_0 (by omega) h0 hs
  by_cases h16 : n < 25569
  · exact subinterval15_16 (by omega) h16 hs
  by_cases h32 : n < 25585
  · exact subinterval15_32 (by omega) h32 hs
  exact subinterval15_48 (by omega) hu hs

theorem fifteen_support_block_8 {n : ℕ} (hl : 24577 ≤ n) (hu : n < 25601)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 24641
  · exact interval0 (by omega) h0 hs
  by_cases h1 : n < 24705
  · exact interval1 (by omega) h1 hs
  by_cases h2 : n < 24769
  · exact interval2 (by omega) h2 hs
  by_cases h3 : n < 24833
  · exact interval3 (by omega) h3 hs
  by_cases h4 : n < 24897
  · exact interval4 (by omega) h4 hs
  by_cases h5 : n < 24961
  · exact interval5 (by omega) h5 hs
  by_cases h6 : n < 25025
  · exact interval6 (by omega) h6 hs
  by_cases h7 : n < 25089
  · exact interval7 (by omega) h7 hs
  by_cases h8 : n < 25153
  · exact interval8 (by omega) h8 hs
  by_cases h9 : n < 25217
  · exact interval9 (by omega) h9 hs
  by_cases h10 : n < 25281
  · exact interval10 (by omega) h10 hs
  by_cases h11 : n < 25345
  · exact interval11 (by omega) h11 hs
  by_cases h12 : n < 25409
  · exact interval12 (by omega) h12 hs
  by_cases h13 : n < 25473
  · exact interval13 (by omega) h13 hs
  by_cases h14 : n < 25537
  · exact interval14 (by omega) h14 hs
  exact interval15 (by omega) hu hs

end Erdos1160.FiniteRange
