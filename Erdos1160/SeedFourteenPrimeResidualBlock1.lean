module

public import Erdos1160.SeedFourteenPrimeResidualList

@[expose] public section

open Finset

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192

private def witnesses16 : List ℕ := [
    0, 569, 10243, 13, 683, 47, 10247, 61, 37, 41, 17, 11, 10253, 1709, 7, 641,
    13, 23, 10259, 0, 31, 7, 11, 1283, 2053, 59, 10267, 17, 7, 79, 10271, 107,
    10273, 11, 137, 7, 43, 571, 19, 257, 23, 53, 13, 857, 17, 37, 127, 643,
    10289, 0, 41, 31, 47, 5147, 29, 0, 1471, 19, 3433, 103, 10301, 17, 10303, 23,
    229, 5153, 11, 859, 61, 1031, 491, 1289, 10313, 191, 2063, 2579, 19, 67, 17, 43,
    10321, 397, 31, 29, 59, 1721, 23, 1291, 11, 1033, 10331, 0, 10333, 5167, 53, 17,
    10337, 1723, 211, 47, 383, 5171, 10343, 431, 2069, 739, 3449, 13, 79, 23, 11, 647,
    17, 31, 19, 863, 10357, 5179, 1151, 37, 13, 11, 43, 2591, 691, 71, 7, 0]

private theorem interval16 {n : ℕ} (hr : n ∈ residual) (lo : 10241 ≤ n) (hi : n < 10369) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 10241 witnesses16 = true := by decide +kernel
  have hs : primeRowsRetained 10241 witnesses16 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses17 : List ℕ := [
    10369, 17, 3457, 2593, 23, 0, 83, 1297, 1153, 5189, 97, 173, 7, 29, 3461, 11,
    31, 577, 13, 53, 3463, 1039, 10391, 433, 19, 5197, 0, 23, 37, 1733, 10399, 0,
    3467, 743, 101, 0, 2081, 43, 3469, 1301, 7, 347, 29, 19, 13, 41, 2083, 31,
    947, 5209, 23, 521, 613, 193, 7, 1303, 139, 13, 10427, 79, 10429, 7, 19, 163,
    10433, 37, 2087, 2609, 71, 307, 11, 0, 53, 23, 0, 373, 2089, 1741, 31, 653,
    43, 11, 7, 13, 10453, 5227, 41, 1307, 10457, 83, 10459, 523, 11, 5231, 10463, 109,
    7, 5233, 1163, 2617, 29, 349, 37, 0, 3491, 5237, 419, 97, 10477, 31, 7, 131,
    47, 1747, 11, 2621, 233, 107, 10487, 0, 17, 1049, 269, 43, 1499, 11, 2099, 41]

private theorem interval17 {n : ℕ} (hr : n ∈ residual) (lo : 10369 ≤ n) (hi : n < 10497) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 10369 witnesses17 = true := by decide +kernel
  have hs : primeRowsRetained 10369 witnesses17 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses18 : List ℕ := [
    3499, 29, 10499, 0, 10501, 89, 389, 101, 11, 103, 7, 37, 31, 1051, 23, 73,
    10513, 7, 701, 11, 13, 1753, 67, 263, 7, 5261, 17, 877, 421, 19, 29, 47,
    10529, 0, 10531, 2633, 3511, 23, 43, 439, 41, 479, 1171, 17, 83, 251, 13, 659,
    19, 5273, 53, 293, 7, 211, 3517, 1319, 61, 1759, 2111, 29, 23, 5279, 10559, 0,
    59, 5281, 7, 19, 2113, 587, 10567, 1321, 13, 151, 11, 881, 97, 17, 47, 661,
    7, 41, 71, 0, 3527, 11, 19, 0, 29, 67, 3529, 2647, 10589, 353, 17, 331,
    11, 5297, 13, 883, 10597, 757, 3533, 53, 10601, 19, 461, 11, 101, 5303, 10607, 13,
    0, 1061, 131, 379, 10613, 29, 11, 1327, 3539, 5309, 7, 0, 13, 47, 3541, 83]

private theorem interval18 {n : ℕ} (hr : n ∈ residual) (lo : 10497 ≤ n) (hi : n < 10625) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 10497 witnesses18 = true := by decide +kernel
  have hs : primeRowsRetained 10497 witnesses18 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses19 : List ℕ := [
    17, 0, 10627, 2657, 1181, 1063, 10631, 443, 31, 13, 709, 2659, 11, 197, 10639, 0,
    3547, 17, 29, 887, 2129, 5323, 0, 0, 23, 71, 10651, 2663, 53, 7, 2131, 37,
    10657, 0, 17, 41, 7, 1777, 10663, 31, 79, 5333, 10667, 127, 47, 97, 3557, 29,
    13, 593, 7, 17, 3559, 19, 59, 89, 11, 109, 1187, 2671, 2137, 137, 10687, 167,
    509, 1069, 10691, 0, 37, 5347, 31, 191, 19, 1783, 13, 107, 29, 5351, 7, 223,
    2141, 53, 43, 2677, 10709, 0, 10711, 13, 3571, 11, 2143, 19, 7, 23, 397, 67,
    71, 1787, 10723, 7, 11, 31, 17, 149, 10729, 29, 0, 2683, 10733, 1789, 19, 61,
    1193, 59, 10739, 179, 23, 41, 3581, 17, 7, 199, 11, 2687, 3583, 43, 13, 0]

private theorem interval19 {n : ℕ} (hr : n ∈ residual) (lo : 10625 ≤ n) (hi : n < 10753) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 10625 witnesses19 = true := by decide +kernel
  have hs : primeRowsRetained 10625 witnesses19 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses20 : List ℕ := [
    10753, 19, 239, 2689, 31, 11, 29, 269, 17, 5381, 47, 23, 2153, 7, 37, 673,
    89, 359, 10771, 2693, 19, 5387, 431, 449, 13, 17, 3593, 0, 10781, 599, 41, 337,
    719, 5393, 23, 29, 10789, 13, 11, 19, 43, 257, 17, 2699, 59, 5399, 10799, 0,
    7, 11, 13, 37, 2161, 1801, 101, 193, 1201, 47, 19, 17, 11, 5407, 103, 0,
    29, 601, 31, 541, 3607, 7, 79, 41, 433, 5413, 401, 2707, 17, 0, 10831, 677,
    23, 5417, 11, 43, 10837, 5419, 3613, 271, 37, 139, 7, 2711, 241, 17, 10847, 113,
    571, 31, 3617, 2713, 10853, 67, 13, 23, 11, 61, 10859, 181, 10861, 5431, 17, 97,
    41, 1811, 10867, 11, 3623, 1087, 7, 151, 83, 5437, 29, 2719, 73, 37, 23, 17]

private theorem interval20 {n : ℕ} (hr : n ∈ residual) (lo : 10753 ≤ n) (hi : n < 10881) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 10753 witnesses20 = true := by decide +kernel
  have hs : primeRowsRetained 10753 witnesses20 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses21 : List ℕ := [
    31, 5441, 10883, 907, 311, 5443, 191, 1361, 10889, 0, 10891, 389, 3631, 13, 2179, 227,
    17, 5449, 173, 109, 991, 23, 10903, 29, 727, 7, 13, 101, 10909, 1091, 3637, 0,
    7, 17, 37, 2729, 1213, 53, 61, 0, 67, 43, 331, 2731, 23, 607, 223, 683,
    3643, 1093, 17, 911, 13, 11, 0, 1367, 10937, 1823, 10939, 547, 7, 5471, 31, 0,
    199, 13, 41, 17, 10949, 73, 47, 0, 1217, 5477, 7, 83, 10957, 5479, 13, 137,
    97, 0, 19, 2741, 17, 5483, 11, 457, 7, 1097, 23, 13, 10973, 31, 439, 0,
    3659, 11, 10979, 61, 79, 19, 523, 1373, 0, 1831, 10987, 41, 0, 157, 29, 229,
    10993, 23, 733, 2749, 7, 47, 647, 0, 19, 5501, 11003, 131, 31, 5503, 1223, 43]

private theorem interval21 {n : ℕ} (hr : n ∈ residual) (lo : 10881 ≤ n) (hi : n < 11009) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 10881 witnesses21 = true := by decide +kernel
  have hs : primeRowsRetained 10881 witnesses21 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses22 : List ℕ := [
    101, 367, 7, 2753, 3671, 5507, 2203, 0, 23, 7, 3673, 29, 103, 167, 73, 53,
    0, 149, 11027, 919, 41, 1103, 3677, 197, 11, 613, 2207, 31, 13, 5519, 7, 0,
    61, 5521, 409, 11, 0, 263, 11047, 1381, 29, 17, 43, 307, 7, 5527, 67, 691,
    11057, 19, 11059, 79, 1229, 5531, 13, 461, 2213, 11, 7, 2767, 11069, 41, 11071, 173,
    3691, 113, 443, 13, 11, 29, 1231, 277, 1583, 1847, 11083, 17, 739, 23, 11087, 0,
    13, 1109, 3697, 59, 11093, 0, 7, 19, 137, 31, 11, 0, 17, 7, 3701, 347,
    2221, 617, 29, 2777, 7, 11, 41, 463, 11113, 5557, 13, 7, 11117, 17, 11119, 139,
    11, 67, 227, 103, 89, 5563, 3709, 13, 31, 53, 11131, 0, 1237, 19, 17, 29]

private theorem interval22 {n : ℕ} (hr : n ∈ residual) (lo : 11009 ≤ n) (hi : n < 11137) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 11009 witnesses22 = true := by decide +kernel
  have hs : primeRowsRetained 11009 witnesses22 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses23 : List ℕ := [
    37, 5569, 47, 557, 13, 619, 1013, 199, 743, 5573, 71, 929, 11149, 223, 7, 17,
    19, 0, 23, 2789, 3719, 7, 11159, 31, 11161, 5581, 0, 2791, 11, 1861, 859, 349,
    17, 1117, 11171, 19, 11173, 37, 149, 127, 11177, 0, 1597, 0, 3727, 5591, 53, 233,
    2237, 17, 11, 2797, 67, 373, 31, 1399, 41, 29, 2239, 311, 11197, 11, 3733, 0,
    23, 1867, 17, 2801, 83, 13, 7, 467, 11, 59, 37, 2803, 11213, 89, 2243, 701,
    3739, 71, 13, 17, 229, 31, 29, 23, 449, 1871, 103, 401, 19, 1123, 11, 0,
    47, 41, 107, 0, 17, 1873, 11239, 281, 1249, 11, 11243, 937, 13, 5623, 23, 19,
    7, 0, 11251, 29, 31, 17, 2251, 67, 11257, 13, 139, 563, 11261, 1877, 7, 0]

private theorem interval23 {n : ℕ} (hr : n ∈ residual) (lo : 11137 ≤ n) (hi : n < 11265) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 11137 witnesses23 = true := by decide +kernel
  have hs : primeRowsRetained 11137 witnesses23 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses24 : List ℕ := [
    751, 43, 19, 313, 59, 0, 13, 1409, 11273, 1879, 11, 2819, 179, 5639, 11279, 0,
    29, 5641, 3761, 31, 37, 19, 11287, 83, 71, 1129, 7, 941, 23, 5647, 251, 353,
    11, 7, 11299, 113, 3767, 5651, 89, 157, 19, 5653, 3769, 11, 43, 13, 11311, 101,
    419, 5657, 31, 23, 11317, 5659, 11, 283, 11321, 37, 67, 19, 151, 809, 47, 59,
    11329, 11, 1259, 2833, 7, 1889, 2267, 109, 3779, 5669, 17, 0, 11, 107, 19, 709,
    2269, 31, 7, 2837, 13, 227, 11351, 0, 11353, 7, 757, 17, 41, 631, 37, 71,
    7, 13, 11, 947, 2273, 5683, 421, 29, 11369, 379, 83, 2843, 17, 47, 13, 79,
    31, 5689, 3793, 569, 19, 271, 11383, 1423, 23, 5693, 59, 13, 7, 17, 3797, 89]

private theorem interval24 {n : ℕ} (hr : n ∈ residual) (lo : 11265 ≤ n) (hi : n < 11393) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 11265 witnesses24 = true := by decide +kernel
  have hs : primeRowsRetained 11265 witnesses24 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses25 : List ℕ := [
    11393, 211, 43, 37, 29, 41, 11399, 0, 13, 5701, 7, 2851, 2281, 1901, 11, 23,
    3803, 7, 11411, 317, 101, 13, 761, 1427, 233, 11, 19, 571, 47, 5711, 11423, 17,
    457, 29, 13, 2857, 11, 127, 23, 1429, 37, 5717, 2287, 953, 11437, 19, 31, 11,
    17, 1907, 11443, 2861, 109, 59, 11447, 0, 0, 229, 11, 7, 13, 23, 29, 179,
    19, 17, 7, 191, 73, 11, 3821, 1433, 2293, 0, 11467, 47, 3823, 31, 11471, 239,
    11, 5737, 17, 19, 23, 1913, 13, 41, 43, 5741, 11483, 29, 2297, 5743, 547, 359,
    11489, 383, 11491, 0, 1277, 7, 19, 479, 11497, 5749, 3833, 23, 7, 71, 11503, 719,
    59, 523, 37, 137, 17, 1151, 1279, 1439, 29, 19, 47, 2879, 11, 443, 11519, 0]

private theorem interval25 {n : ℕ} (hr : n ∈ residual) (lo : 11393 ≤ n) (hi : n < 11521) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 11393 witnesses25 = true := by decide +kernel
  have hs : primeRowsRetained 11393 witnesses25 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses26 : List ℕ := [
    41, 823, 23, 43, 461, 17, 11527, 11, 61, 1153, 13, 0, 19, 73, 769, 103,
    83, 641, 11, 577, 3847, 29, 7, 37, 2309, 23, 1283, 2887, 11549, 0, 11551, 0,
    3851, 53, 2311, 0, 13, 5779, 3853, 0, 11, 41, 373, 59, 257, 5783, 43, 241,
    23, 13, 29, 11, 71, 643, 463, 1447, 227, 827, 11579, 193, 37, 5791, 11, 181,
    7, 1931, 11587, 2897, 3863, 61, 67, 0, 11593, 0, 773, 13, 11597, 1933, 7, 29,
    1289, 5801, 41, 967, 11, 7, 53, 1451, 13, 43, 17, 2903, 79, 5807, 23, 0,
    11617, 37, 1291, 83, 11621, 13, 59, 1453, 0, 5813, 7, 0, 29, 1163, 3877, 727,
    11633, 277, 13, 2909, 431, 0, 103, 97, 7, 5821, 3881, 41, 137, 647, 19, 0]

private theorem interval26 {n : ℕ} (hr : n ∈ residual) (lo : 11521 ≤ n) (hi : n < 11649) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 11521 witnesses26 = true := by decide +kernel
  have hs : primeRowsRetained 11521 witnesses26 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses27 : List ℕ := [
    353, 233, 61, 971, 43, 5827, 37, 47, 11657, 29, 89, 53, 0, 17, 107, 0,
    2333, 19, 3889, 2917, 1667, 389, 11, 1459, 1297, 449, 467, 139, 11677, 5839, 17, 73,
    11681, 59, 7, 127, 19, 5843, 13, 487, 11689, 7, 433, 37, 11, 1949, 2339, 43,
    7, 5849, 11699, 0, 11701, 5851, 47, 0, 2341, 1951, 23, 2927, 1301, 1171, 239, 61,
    17, 5857, 11, 29, 11717, 0, 11719, 293, 3907, 5861, 19, 977, 7, 11, 1303, 733,
    37, 23, 11731, 7, 3911, 5867, 2347, 163, 97, 5869, 13, 587, 59, 19, 11743, 367,
    29, 7, 17, 89, 31, 47, 3917, 13, 7, 653, 2351, 2939, 3919, 5879, 11, 0,
    19, 5881, 1307, 17, 13, 37, 0, 1471, 3923, 11, 79, 109, 61, 0, 157, 23]

private theorem interval27 {n : ℕ} (hr : n ∈ residual) (lo : 11649 ≤ n) (hi : n < 11777) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 11649 witnesses27 = true := by decide +kernel
  have hs : primeRowsRetained 11649 witnesses27 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses28 : List ℕ := [
    11777, 13, 11779, 31, 11, 43, 11783, 491, 2357, 71, 3929, 421, 11789, 131, 13, 67,
    3931, 5897, 337, 983, 47, 17, 19, 59, 11801, 281, 11, 13, 787, 5903, 11807, 0,
    241, 1181, 31, 2953, 11813, 11, 17, 211, 13, 19, 53, 197, 11821, 23, 7, 739,
    11, 73, 11827, 2957, 3943, 0, 11831, 17, 11833, 61, 263, 11, 7, 1973, 11839, 37,
    3947, 31, 911, 47, 23, 5923, 11, 1481, 41, 79, 7, 2963, 439, 5927, 2371, 0,
    71, 0, 59, 593, 29, 659, 11863, 1483, 113, 349, 11867, 23, 13, 1187, 1319, 53,
    31, 1979, 19, 2969, 37, 5939, 7, 0, 0, 13, 17, 2971, 2377, 7, 11887, 743,
    1321, 29, 47, 991, 7, 19, 61, 1487, 11897, 661, 73, 0, 3967, 11, 11903, 0]

private theorem interval28 {n : ℕ} (hr : n ∈ residual) (lo : 11777 ≤ n) (hi : n < 11905) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 11777 witnesses28 = true := by decide +kernel
  have hs : primeRowsRetained 11777 witnesses28 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses29 : List ℕ := [
    2381, 5953, 0, 13, 11909, 397, 43, 1489, 11, 23, 2383, 331, 17, 59, 29, 149,
    7, 1987, 11923, 11, 53, 67, 11927, 71, 79, 1193, 41, 157, 11933, 0, 31, 373,
    23, 47, 11939, 199, 11941, 7, 1327, 1493, 2389, 11, 13, 29, 7, 239, 17, 83,
    11953, 43, 797, 61, 11, 1993, 11959, 23, 443, 5981, 1709, 997, 2393, 31, 3989, 17,
    11969, 0, 11971, 41, 13, 5987, 479, 499, 59, 53, 0, 599, 11981, 1997, 23, 107,
    17, 13, 11987, 37, 19, 0, 7, 1499, 67, 1999, 2399, 2999, 31, 7, 71, 0,
    11, 17, 4001, 3001, 0, 23, 12007, 19, 4003, 1201, 12011, 0, 41, 6007, 89, 751,
    61, 2003, 7, 601, 4007, 6011, 11, 167, 13, 7, 19, 31, 23, 401, 53, 47]

private theorem interval29 {n : ℕ} (hr : n ∈ residual) (lo : 11905 ≤ n) (hi : n < 12033) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 11905 witnesses29 = true := by decide +kernel
  have hs : primeRowsRetained 11905 witnesses29 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses30 : List ℕ := [
    7, 11, 29, 17, 12037, 13, 4013, 43, 12041, 223, 12043, 3011, 11, 19, 7, 251,
    12049, 241, 13, 23, 17, 0, 2411, 11, 4019, 6029, 31, 67, 1723, 37, 4021, 13,
    19, 2011, 11, 431, 149, 17, 12071, 503, 12073, 6037, 23, 3019, 13, 61, 47, 151,
    4027, 7, 43, 19, 2417, 6043, 17, 1511, 7, 13, 107, 3023, 29, 6047, 41, 0,
    12097, 23, 37, 0, 12101, 2017, 13, 17, 269, 6053, 12107, 1009, 12109, 173, 367, 757,
    12113, 673, 2423, 13, 7, 73, 12119, 101, 17, 29, 449, 7, 97, 43, 67, 379,
    13, 1213, 7, 337, 11, 6067, 809, 37, 53, 7, 61, 607, 19, 13, 12143, 0,
    7, 6073, 4049, 3037, 12149, 0, 29, 31, 4051, 59, 13, 1013, 12157, 6079, 193, 0]

private theorem interval30 {n : ℕ} (hr : n ∈ residual) (lo : 12033 ≤ n) (hi : n < 12161) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 12033 witnesses30 = true := by decide +kernel
  have hs : primeRowsRetained 12033 witnesses30 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses31 : List ℕ := [
    12161, 2027, 12163, 3041, 811, 11, 0, 0, 43, 1217, 4057, 179, 7, 2029, 487, 761,
    11, 6089, 19, 0, 937, 6091, 31, 1523, 2437, 677, 7, 11, 239, 53, 73, 127,
    89, 67, 271, 3049, 12197, 19, 11, 61, 83, 6101, 12203, 113, 2441, 17, 313, 109,
    29, 37, 12211, 43, 23, 31, 7, 509, 19, 41, 4073, 47, 101, 97, 17, 191,
    163, 6113, 12227, 1019, 7, 1223, 151, 139, 13, 2039, 2447, 19, 4079, 29, 12239, 0,
    12241, 6121, 7, 3061, 31, 157, 37, 1531, 1361, 0, 12251, 1021, 12253, 11, 19, 383,
    103, 227, 13, 613, 61, 6131, 12263, 73, 11, 6133, 29, 3067, 12269, 409, 7, 59,
    4091, 17, 491, 31, 12277, 7, 4093, 307, 12281, 23, 71, 37, 0, 6143, 11, 0]

private theorem interval31 {n : ℕ} (hr : n ∈ residual) (lo : 12161 ≤ n) (hi : n < 12289) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 12161 witnesses31 = true := by decide +kernel
  have hs : primeRowsRetained 12161 witnesses31 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

theorem prime_residual_block_1 {n : ℕ} (hr : n ∈ residual) (lo : 10241 ≤ n) (hi : n < 12289) :
    n ∈ primeResidualOrders := by
  by_cases h16 : n < 10369
  · exact interval16 hr (by omega) h16
  by_cases h17 : n < 10497
  · exact interval17 hr (by omega) h17
  by_cases h18 : n < 10625
  · exact interval18 hr (by omega) h18
  by_cases h19 : n < 10753
  · exact interval19 hr (by omega) h19
  by_cases h20 : n < 10881
  · exact interval20 hr (by omega) h20
  by_cases h21 : n < 11009
  · exact interval21 hr (by omega) h21
  by_cases h22 : n < 11137
  · exact interval22 hr (by omega) h22
  by_cases h23 : n < 11265
  · exact interval23 hr (by omega) h23
  by_cases h24 : n < 11393
  · exact interval24 hr (by omega) h24
  by_cases h25 : n < 11521
  · exact interval25 hr (by omega) h25
  by_cases h26 : n < 11649
  · exact interval26 hr (by omega) h26
  by_cases h27 : n < 11777
  · exact interval27 hr (by omega) h27
  by_cases h28 : n < 11905
  · exact interval28 hr (by omega) h28
  by_cases h29 : n < 12033
  · exact interval29 hr (by omega) h29
  by_cases h30 : n < 12161
  · exact interval30 hr (by omega) h30
  exact interval31 hr (by omega) hi

end Erdos1160.SeedFourteen
