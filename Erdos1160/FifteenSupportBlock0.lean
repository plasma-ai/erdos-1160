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

private def witnesses0_0 : List ℕ := [113, 2731, 2341, 241, 607, 149, 443, 683, 97, 1171, 1093, 4099, 863, 911, 31, 41]

private theorem subinterval0_0 {n : ℕ} (hl : 16385 ≤ n) (hu : n < 16401)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 16385 witnesses0_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_16 : List ℕ := [71, 139, 349, 1367, 193, 631, 1823, 293, 269, 547, 16411, 373, 5471, 283, 67, 0]

private theorem subinterval0_16 {n : ℕ} (hl : 16401 ≤ n) (hu : n < 16417)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 16401 witnesses0_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_32 : List ℕ := [16417, 8209, 421, 821, 16421, 23, 1493, 2053, 73, 191, 16427, 1, 2347, 53, 5477, 79]

private theorem subinterval0_32 {n : ℕ} (hl : 16417 ≤ n) (hu : n < 16433)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 16417 witnesses0_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses0_48 : List ℕ := [16433, 83, 173, 587, 5479, 8219, 967, 137, 401, 8221, 29, 4111, 23, 2741, 16447, 257]

private theorem subinterval0_48 {n : ℕ} (hl : 16433 ≤ n) (hu : n < 16449)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 16433 witnesses0_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval0 {n : ℕ} (hl : 16385 ≤ n) (hu : n < 16449)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 16401
  · exact subinterval0_0 (by omega) h0 hs
  by_cases h16 : n < 16417
  · exact subinterval0_16 (by omega) h16 hs
  by_cases h32 : n < 16433
  · exact subinterval0_32 (by omega) h32 hs
  exact subinterval0_48 (by omega) hu hs

private def witnesses1_0 : List ℕ := [5483, 47, 16451, 457, 16453, 433, 1097, 17, 2351, 211, 151, 823, 59, 8231, 163, 0]

private theorem subinterval1_0 {n : ℕ} (hl : 16449 ≤ n) (hu : n < 16465)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 16449 witnesses1_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_16 : List ℕ := [89, 8233, 499, 179, 383, 61, 181, 71, 19, 8237, 659, 1373, 16477, 107, 1831, 103]

private theorem subinterval1_16 {n : ℕ} (hl : 16465 ≤ n) (hu : n < 16481)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 16465 witnesses1_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_32 : List ℕ := [16481, 67, 311, 317, 157, 8243, 16487, 229, 1499, 97, 239, 31, 16493, 2749, 3299, 1031]

private theorem subinterval1_32 {n : ℕ} (hl : 16481 ≤ n) (hu : n < 16497)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 16481 witnesses1_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses1_48 : List ℕ := [47, 113, 2357, 0, 569, 223, 5501, 2063, 3301, 131, 971, 4127, 5503, 127, 79, 43]

private theorem subinterval1_48 {n : ℕ} (hl : 16497 ≤ n) (hu : n < 16513)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 16497 witnesses1_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval1 {n : ℕ} (hl : 16449 ≤ n) (hu : n < 16513)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 16465
  · exact subinterval1_0 (by omega) h0 hs
  by_cases h16 : n < 16481
  · exact subinterval1_16 (by omega) h16 hs
  by_cases h32 : n < 16497
  · exact subinterval1_32 (by omega) h32 hs
  exact subinterval1_48 (by omega) hu hs

private def witnesses2_0 : List ℕ := [337, 359, 367, 4129, 199, 2753, 16519, 59, 5507, 751, 41, 0, 661, 8263, 787, 1033]

private theorem subinterval2_0 {n : ℕ} (hl : 16513 ≤ n) (hu : n < 16529)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 16513 witnesses2_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_16 : List ℕ := [16529, 29, 271, 4133, 167, 1181, 3307, 53, 719, 8269, 149, 827, 139, 919, 233, 47]

private theorem subinterval2_16 {n : ℕ} (hl : 16529 ≤ n) (hu : n < 16545)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 16529 witnesses2_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_32 : List ℕ := [1103, 8273, 16547, 197, 67, 331, 613, 2069, 16553, 89, 43, 4139, 5519, 487, 571, 0]

private theorem subinterval2_32 {n : ℕ} (hl : 16545 ≤ n) (hu : n < 16561)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 16545 witnesses2_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses2_48 : List ℕ := [16561, 2, 5521, 101, 3313, 251, 16567, 109, 263, 1657, 227, 1381, 16573, 8287, 17, 0]

private theorem subinterval2_48 {n : ℕ} (hl : 16561 ≤ n) (hu : n < 16577)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 16561 witnesses2_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval2 {n : ℕ} (hl : 16513 ≤ n) (hu : n < 16577)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 16529
  · exact subinterval2_0 (by omega) h0 hs
  by_cases h16 : n < 16545
  · exact subinterval2_16 (by omega) h16 hs
  by_cases h32 : n < 16561
  · exact subinterval2_32 (by omega) h32 hs
  exact subinterval2_48 (by omega) hu hs

private def witnesses3_0 : List ℕ := [137, 307, 281, 829, 5527, 8291, 103, 691, 107, 8293, 97, 29, 313, 79, 353, 61]

private theorem subinterval3_0 {n : ℕ} (hl : 16577 ≤ n) (hu : n < 16593)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 16577 witnesses3_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_16 : List ℕ := [5531, 8297, 3319, 461, 2371, 193, 503, 83, 1277, 2767, 16603, 593, 41, 23, 16607, 173]

private theorem subinterval3_16 {n : ℕ} (hl : 16593 ≤ n) (hu : n < 16609)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 16593 witnesses3_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_32 : List ℕ := [977, 151, 113, 4153, 449, 71, 3323, 67, 191, 1187, 16619, 277, 1511, 8311, 1847, 1039]

private theorem subinterval3_32 {n : ℕ} (hl : 16609 ≤ n) (hu : n < 16625)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 16609 witnesses3_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses3_48 : List ℕ := [19, 163, 1279, 4157, 241, 1663, 16631, 0, 16633, 8317, 1109, 4159, 131, 59, 2377, 0]

private theorem subinterval3_48 {n : ℕ} (hl : 16625 ≤ n) (hu : n < 16641)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 16625 witnesses3_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval3 {n : ℕ} (hl : 16577 ≤ n) (hu : n < 16641)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 16593
  · exact subinterval3_0 (by omega) h0 hs
  by_cases h16 : n < 16609
  · exact subinterval3_16 (by omega) h16 hs
  by_cases h32 : n < 16625
  · exact subinterval3_32 (by omega) h32 hs
  exact subinterval3_48 (by omega) hu hs

private def witnesses4_0 : List ℕ := [1, 157, 89, 73, 3329, 41, 179, 2081, 16649, 2, 16651, 181, 61, 757, 3331, 347]

private theorem subinterval4_0 {n : ℕ} (hl : 16641 ≤ n) (hu : n < 16657)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 16641 witnesses4_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_16 : List ℕ := [16657, 8329, 617, 1, 16661, 2777, 877, 2083, 101, 641, 2381, 463, 211, 1667, 5557, 521]

private theorem subinterval4_16 {n : ℕ} (hl : 16657 ≤ n) (hu : n < 16673)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 16657 witnesses4_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_32 : List ℕ := [16673, 397, 29, 379, 109, 269, 1283, 139, 2383, 439, 83, 97, 71, 103, 41, 149]

private theorem subinterval4_32 {n : ℕ} (hl : 16673 ≤ n) (hu : n < 16689)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 16673 witnesses4_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses4_48 : List ℕ := [5563, 1669, 16691, 107, 16693, 491, 53, 2087, 283, 23, 16699, 167, 293, 1193, 16703, 29]

private theorem subinterval4_48 {n : ℕ} (hl : 16689 ≤ n) (hu : n < 16705)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 16689 witnesses4_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval4 {n : ℕ} (hl : 16641 ≤ n) (hu : n < 16705)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 16657
  · exact subinterval4_0 (by omega) h0 hs
  by_cases h16 : n < 16673
  · exact subinterval4_16 (by omega) h16 hs
  by_cases h32 : n < 16689
  · exact subinterval4_32 (by omega) h32 hs
  exact subinterval4_48 (by omega) hu hs

private def witnesses5_0 : List ℕ := [257, 8353, 5569, 4177, 31, 557, 983, 2089, 619, 137, 3343, 199, 229, 643, 5573, 1]

private theorem subinterval5_0 {n : ℕ} (hl : 16705 ≤ n) (hu : n < 16721)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 16705 witnesses5_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_16 : List ℕ := [727, 929, 2389, 113, 223, 8363, 389, 41, 16729, 239, 11, 89, 577, 2789, 3347, 523]

private theorem subinterval5_16 {n : ℕ} (hl : 16721 ≤ n) (hu : n < 16737)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 16721 witnesses5_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_32 : List ℕ := [797, 8369, 881, 31, 16741, 761, 5581, 23, 197, 2791, 16747, 79, 1861, 67, 2393, 349]

private theorem subinterval5_32 {n : ℕ} (hl : 16737 ≤ n) (hu : n < 16753)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 16737 witnesses5_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses5_48 : List ℕ := [1523, 8377, 1117, 71, 1289, 19, 16759, 419, 151, 29, 16763, 127, 479, 101, 23, 131]

private theorem subinterval5_48 {n : ℕ} (hl : 16753 ≤ n) (hu : n < 16769)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 16753 witnesses5_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval5 {n : ℕ} (hl : 16705 ≤ n) (hu : n < 16769)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 16721
  · exact subinterval5_0 (by omega) h0 hs
  by_cases h16 : n < 16737
  · exact subinterval5_16 (by omega) h16 hs
  by_cases h32 : n < 16753
  · exact subinterval5_32 (by omega) h32 hs
  exact subinterval5_48 (by omega) hu hs

private def witnesses6_0 : List ℕ := [409, 5, 541, 599, 5591, 8387, 61, 233, 883, 8389, 47, 839, 173, 2797, 1291, 1049]

private theorem subinterval6_0 {n : ℕ} (hl : 16769 ≤ n) (hu : n < 16785)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 16769 witnesses6_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_16 : List ℕ := [373, 109, 16787, 1399, 163, 73, 193, 2099, 2399, 311, 3359, 19, 509, 227, 157, 0]

private theorem subinterval6_16 {n : ℕ} (hl : 16785 ≤ n) (hu : n < 16801)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 16785 witnesses6_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_32 : List ℕ := [317, 271, 1867, 4201, 3361, 2801, 1, 191, 431, 2, 16811, 467, 43, 1201, 59, 1051]

private theorem subinterval6_32 {n : ℕ} (hl : 16801 ≤ n) (hu : n < 16817)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 16801 witnesses6_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses6_48 : List ℕ := [251, 2803, 139, 1, 89, 647, 16823, 701, 673, 179, 79, 601, 16829, 17, 16831, 263]

private theorem subinterval6_48 {n : ℕ} (hl : 16817 ≤ n) (hu : n < 16833)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 16817 witnesses6_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval6 {n : ℕ} (hl : 16769 ≤ n) (hu : n < 16833)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 16785
  · exact subinterval6_0 (by omega) h0 hs
  by_cases h16 : n < 16801
  · exact subinterval6_16 (by omega) h16 hs
  by_cases h32 : n < 16817
  · exact subinterval6_32 (by omega) h32 hs
  exact subinterval6_48 (by omega) hu hs

private def witnesses7_0 : List ℕ := [181, 443, 37, 61, 149, 8419, 1871, 421, 1531, 401, 16843, 4211, 1123, 8423, 991, 0]

private theorem subinterval7_0 {n : ℕ} (hl : 16833 ≤ n) (hu : n < 16849)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 16833 witnesses7_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_16 : List ℕ := [83, 337, 137, 383, 887, 2, 3371, 43, 1873, 8429, 733, 281, 1297, 8431, 73, 31]

private theorem subinterval7_16 {n : ℕ} (hl : 16849 ≤ n) (hu : n < 16865)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 16849 witnesses7_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_32 : List ℕ := [3373, 937, 167, 4217, 5623, 241, 16871, 19, 359, 59, 1, 4219, 2411, 97, 16879, 211]

private theorem subinterval7_32 {n : ℕ} (hl : 16865 ≤ n) (hu : n < 16881)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 16865 witnesses7_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses7_48 : List ℕ := [331, 367, 16883, 67, 307, 8443, 433, 2111, 16889, 563, 127, 103, 1877, 8447, 109, 0]

private theorem subinterval7_48 {n : ℕ} (hl : 16881 ≤ n) (hu : n < 16897)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 16881 witnesses7_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval7 {n : ℕ} (hl : 16833 ≤ n) (hu : n < 16897)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 16849
  · exact subinterval7_0 (by omega) h0 hs
  by_cases h16 : n < 16865
  · exact subinterval7_16 (by omega) h16 hs
  by_cases h32 : n < 16881
  · exact subinterval7_32 (by omega) h32 hs
  exact subinterval7_48 (by omega) hu hs

private def witnesses8_0 : List ℕ := [277, 71, 131, 1, 16901, 313, 16903, 2113, 23, 107, 53, 1409, 457, 89, 1879, 151]

private theorem subinterval8_0 {n : ℕ} (hl : 16897 ≤ n) (hu : n < 16913)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 16897 witnesses8_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_16 : List ℕ := [1301, 2819, 199, 4229, 5639, 769, 2417, 47, 16921, 8461, 5641, 4231, 677, 31, 16927, 1]

private theorem subinterval8_16 {n : ℕ} (hl : 16913 ≤ n) (hu : n < 16929)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 16913 witnesses8_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_32 : List ℕ := [19, 1693, 16931, 83, 59, 8467, 1129, 73, 16937, 941, 1303, 1, 5647, 197, 16943, 353]

private theorem subinterval8_32 {n : ℕ} (hl : 16929 ≤ n) (hu : n < 16945)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 16929 witnesses8_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses8_48 : List ℕ := [3389, 229, 269, 223, 997, 113, 67, 163, 5651, 173, 3391, 157, 547, 139, 5653, 0]

private theorem subinterval8_48 {n : ℕ} (hl : 16945 ≤ n) (hu : n < 16961)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 16945 witnesses8_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval8 {n : ℕ} (hl : 16897 ≤ n) (hu : n < 16961)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 16913
  · exact subinterval8_0 (by omega) h0 hs
  by_cases h16 : n < 16929
  · exact subinterval8_16 (by omega) h16 hs
  by_cases h32 : n < 16945
  · exact subinterval8_32 (by omega) h32 hs
  exact subinterval8_48 (by omega) hu hs

private def witnesses9_0 : List ℕ := [2423, 257, 16963, 4241, 29, 499, 47, 101, 239, 1697, 5657, 4243, 1543, 41, 97, 1061]

private theorem subinterval9_0 {n : ℕ} (hl : 16961 ≤ n) (hu : n < 16977)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 16961 witnesses9_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_16 : List ℕ := [5659, 653, 16979, 283, 16981, 1213, 37, 193, 79, 149, 16987, 137, 809, 1699, 1307, 59]

private theorem subinterval9_16 {n : ℕ} (hl : 16977 ≤ n) (hu : n < 16993)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 16977 witnesses9_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_32 : List ℕ := [16993, 293, 103, 607, 739, 2833, 191, 17, 1889, 8501, 347, 109, 179, 773, 5669, 1063]

private theorem subinterval9_32 {n : ℕ} (hl : 16993 ≤ n) (hu : n < 17009)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 16993 witnesses9_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses9_48 : List ℕ := [233, 2, 17011, 4253, 107, 181, 83, 709, 17, 127, 61, 37, 17021, 2837, 587, 19]

private theorem subinterval9_48 {n : ℕ} (hl : 17009 ≤ n) (hu : n < 17025)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17009 witnesses9_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval9 {n : ℕ} (hl : 16961 ≤ n) (hu : n < 17025)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 16977
  · exact subinterval9_0 (by omega) h0 hs
  by_cases h16 : n < 16993
  · exact subinterval9_16 (by omega) h16 hs
  by_cases h32 : n < 17009
  · exact subinterval9_32 (by omega) h32 hs
  exact subinterval9_48 (by omega) hu hs

private def witnesses10_0 : List ℕ := [227, 8513, 17027, 11, 17029, 131, 811, 2129, 17033, 167, 3407, 4259, 631, 1217, 1549, 71]

private theorem subinterval10_0 {n : ℕ} (hl : 17025 ≤ n) (hu : n < 17041)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17025 witnesses10_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_16 : List ℕ := [17041, 8521, 23, 4261, 487, 947, 17047, 2131, 5683, 31, 59, 29, 17053, 8527, 379, 41]

private theorem subinterval10_16 {n : ℕ} (hl : 17041 ≤ n) (hu : n < 17057)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17041 witnesses10_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_32 : List ℕ := [461, 2843, 2437, 853, 47, 449, 151, 79, 3413, 53, 5689, 251, 101, 569, 397, 97]

private theorem subinterval10_32 {n : ℕ} (hl : 17057 ≤ n) (hu : n < 17073)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17057 witnesses10_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses10_48 : List ℕ := [271, 8537, 683, 1423, 17077, 8539, 5693, 61, 31, 73, 1553, 4271, 67, 8543, 2441, 89]

private theorem subinterval10_48 {n : ℕ} (hl : 17073 ≤ n) (hu : n < 17089)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17073 witnesses10_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval10 {n : ℕ} (hl : 17025 ≤ n) (hu : n < 17089)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 17041
  · exact subinterval10_0 (by omega) h0 hs
  by_cases h16 : n < 17057
  · exact subinterval10_16 (by omega) h16 hs
  by_cases h32 : n < 17073
  · exact subinterval10_32 (by omega) h32 hs
  exact subinterval10_48 (by omega) hu hs

private def witnesses11_0 : List ℕ := [743, 1709, 211, 4273, 17093, 37, 263, 2137, 139, 103, 17099, 0, 349, 503, 5701, 1069]

private theorem subinterval11_0 {n : ℕ} (hl : 17089 ≤ n) (hu : n < 17105)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17089 witnesses11_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_16 : List ℕ := [311, 2851, 17107, 47, 1901, 59, 241, 31, 157, 199, 163, 389, 17117, 317, 53, 107]

private theorem subinterval11_16 {n : ℕ} (hl : 17105 ≤ n) (hu : n < 17121)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17105 witnesses11_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_32 : List ℕ := [439, 1223, 17123, 1427, 137, 8563, 173, 2141, 2447, 571, 463, 4283, 5711, 659, 149, 0]

private theorem subinterval11_32 {n : ℕ} (hl : 17121 ≤ n) (hu : n < 17137)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17121 witnesses11_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses11_48 : List ℕ := [17137, 41, 197, 857, 281, 2857, 79, 2143, 127, 8573, 1319, 1429, 1559, 2, 5717, 67]

private theorem subinterval11_48 {n : ℕ} (hl : 17137 ≤ n) (hu : n < 17153)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17137 witnesses11_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval11 {n : ℕ} (hl : 17089 ≤ n) (hu : n < 17153)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 17105
  · exact subinterval11_0 (by omega) h0 hs
  by_cases h16 : n < 17121
  · exact subinterval11_16 (by omega) h16 hs
  by_cases h32 : n < 17137
  · exact subinterval11_32 (by omega) h32 hs
  exact subinterval11_48 (by omega) hu hs

private def witnesses12_0 : List ℕ := [1009, 953, 73, 4289, 43, 373, 17159, 0, 1, 8581, 1907, 613, 3433, 2861, 17167, 37]

private theorem subinterval12_0 {n : ℕ} (hl : 17153 ≤ n) (hu : n < 17169)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17153 witnesses12_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_16 : List ℕ := [97, 101, 223, 0, 1321, 277, 229, 113, 193, 409, 419, 859, 83, 71, 17183, 179]

private theorem subinterval12_16 {n : ℕ} (hl : 17169 ≤ n) (hu : n < 17185)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17169 witnesses12_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_32 : List ℕ := [491, 661, 337, 4297, 17189, 191, 17191, 307, 521, 8597, 181, 1433, 593, 8599, 13, 43]

private theorem subinterval12_32 {n : ℕ} (hl : 17185 ≤ n) (hu : n < 17201)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17185 witnesses12_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses12_48 : List ℕ := [167, 61, 17203, 23, 37, 1229, 17207, 239, 17209, 1721, 5737, 331, 2459, 151, 313, 269]

private theorem subinterval12_48 {n : ℕ} (hl : 17201 ≤ n) (hu : n < 17217)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17201 witnesses12_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval12 {n : ℕ} (hl : 17153 ≤ n) (hu : n < 17217)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 17169
  · exact subinterval12_0 (by omega) h0 hs
  by_cases h16 : n < 17185
  · exact subinterval12_16 (by omega) h16 hs
  by_cases h32 : n < 17201
  · exact subinterval12_32 (by omega) h32 hs
  exact subinterval12_48 (by omega) hu hs

private def witnesses13_0 : List ℕ := [1913, 8609, 257, 0, 1013, 109, 5741, 2153, 53, 29, 107, 73, 5743, 1723, 17231, 359]

private theorem subinterval13_0 {n : ℕ} (hl : 17217 ≤ n) (hu : n < 17233)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17217 witnesses13_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_16 : List ℕ := [907, 1231, 383, 139, 1567, 17, 17239, 431, 821, 233, 401, 479, 3449, 8623, 5749, 0]

private theorem subinterval13_16 {n : ℕ} (hl : 17233 ≤ n) (hu : n < 17249)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17233 witnesses13_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_32 : List ℕ := [367, 23, 1327, 227, 71, 8627, 29, 719, 17257, 8629, 523, 863, 421, 137, 283, 83]

private theorem subinterval13_32 {n : ℕ} (hl : 17249 ≤ n) (hu : n < 17265)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17249 witnesses13_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses13_48 : List ℕ := [1151, 97, 557, 1439, 2467, 157, 101, 127, 751, 2879, 691, 617, 443, 163, 467, 0]

private theorem subinterval13_48 {n : ℕ} (hl : 17265 ≤ n) (hu : n < 17281)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17265 witnesses13_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval13 {n : ℕ} (hl : 17217 ≤ n) (hu : n < 17281)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 17233
  · exact subinterval13_0 (by omega) h0 hs
  by_cases h16 : n < 17249
  · exact subinterval13_16 (by omega) h16 hs
  by_cases h32 : n < 17265
  · exact subinterval13_32 (by omega) h32 hs
  exact subinterval13_48 (by omega) hu hs

private def witnesses14_0 : List ℕ := [1571, 8641, 823, 149, 3457, 67, 293, 2161, 113, 19, 17291, 131, 17293, 8647, 1153, 47]

private theorem subinterval14_0 {n : ℕ} (hl : 17281 ≤ n) (hu : n < 17297)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17281 witnesses14_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_16 : List ℕ := [353, 2, 17299, 173, 79, 211, 13, 103, 3461, 509, 641, 4327, 911, 577, 2473, 541]

private theorem subinterval14_16 {n : ℕ} (hl : 17297 ≤ n) (hu : n < 17313)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17297 witnesses14_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_32 : List ℕ := [199, 787, 3463, 37, 17317, 1237, 251, 433, 17321, 2887, 1019, 71, 1, 8663, 17327, 1]

private theorem subinterval14_32 {n : ℕ} (hl : 17313 ≤ n) (hu : n < 17329)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17313 witnesses14_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses14_48 : List ℕ := [43, 1733, 109, 619, 17333, 107, 3467, 197, 5779, 8669, 2477, 0, 17341, 29, 47, 271]

private theorem subinterval14_48 {n : ℕ} (hl : 17329 ≤ n) (hu : n < 17345)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17329 witnesses14_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval14 {n : ℕ} (hl : 17281 ≤ n) (hu : n < 17345)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 17297
  · exact subinterval14_0 (by omega) h0 hs
  by_cases h16 : n < 17313
  · exact subinterval14_16 (by omega) h16 hs
  by_cases h32 : n < 17329
  · exact subinterval14_32 (by omega) h32 hs
  exact subinterval14_48 (by omega) hu hs

private def witnesses15_0 : List ℕ := [3469, 59, 83, 4337, 5783, 347, 17351, 241, 67, 8677, 89, 4339, 1021, 263, 17359, 0]

private theorem subinterval15_0 {n : ℕ} (hl : 17345 ≤ n) (hu : n < 17361)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17345 witnesses15_0 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_16 : List ℕ := [643, 8681, 179, 1447, 151, 457, 827, 167, 1579, 193, 599, 101, 5791, 73, 139, 181]

private theorem subinterval15_16 {n : ℕ} (hl : 17361 ≤ n) (hu : n < 17377)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17361 witnesses15_16 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_32 : List ℕ := [17377, 8689, 1931, 79, 191, 2897, 17383, 53, 61, 8693, 17387, 23, 17389, 47, 17, 1087]

private theorem subinterval15_32 {n : ℕ} (hl : 17377 ≤ n) (hu : n < 17393)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17377 witnesses15_32 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private def witnesses15_48 : List ℕ := [17393, 223, 71, 4349, 1933, 8699, 137, 0, 17401, 113, 5801, 229, 5, 967, 103, 0]

private theorem subinterval15_48 {n : ℕ} (hl : 17393 ≤ n) (hu : n < 17409)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  have hc : supportBlockCheck fifteenCandidateList 17393 witnesses15_48 = true := by
    rw [← smallSupportBlockCheck_eq]
    decide +kernel
  exact supportBlockCheck_sound hc (by omega) hl hu hs

private theorem interval15 {n : ℕ} (hl : 17345 ≤ n) (hu : n < 17409)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 17361
  · exact subinterval15_0 (by omega) h0 hs
  by_cases h16 : n < 17377
  · exact subinterval15_16 (by omega) h16 hs
  by_cases h32 : n < 17393
  · exact subinterval15_32 (by omega) h32 hs
  exact subinterval15_48 (by omega) hu hs

theorem fifteen_support_block_0 {n : ℕ} (hl : 16385 ≤ n) (hu : n < 17409)
    (hs : n ∉ fifteenCandidates) : remainder 15 (2 ^ 138) n = 0 := by
  by_cases h0 : n < 16449
  · exact interval0 (by omega) h0 hs
  by_cases h1 : n < 16513
  · exact interval1 (by omega) h1 hs
  by_cases h2 : n < 16577
  · exact interval2 (by omega) h2 hs
  by_cases h3 : n < 16641
  · exact interval3 (by omega) h3 hs
  by_cases h4 : n < 16705
  · exact interval4 (by omega) h4 hs
  by_cases h5 : n < 16769
  · exact interval5 (by omega) h5 hs
  by_cases h6 : n < 16833
  · exact interval6 (by omega) h6 hs
  by_cases h7 : n < 16897
  · exact interval7 (by omega) h7 hs
  by_cases h8 : n < 16961
  · exact interval8 (by omega) h8 hs
  by_cases h9 : n < 17025
  · exact interval9 (by omega) h9 hs
  by_cases h10 : n < 17089
  · exact interval10 (by omega) h10 hs
  by_cases h11 : n < 17153
  · exact interval11 (by omega) h11 hs
  by_cases h12 : n < 17217
  · exact interval12 (by omega) h12 hs
  by_cases h13 : n < 17281
  · exact interval13 (by omega) h13 hs
  by_cases h14 : n < 17345
  · exact interval14 (by omega) h14 hs
  exact interval15 (by omega) hu hs

end Erdos1160.FiniteRange
