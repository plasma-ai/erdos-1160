module

public import Erdos1160.SeedFourteenPrimeResidualList

@[expose] public section

open Finset

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192

private def witnesses48 : List ℕ := [
    59, 67, 13, 239, 14341, 71, 683, 11, 19, 797, 14347, 17, 4783, 41, 113, 0,
    31, 7177, 29, 37, 293, 2393, 83, 359, 4787, 43, 53, 19, 17, 11, 4789, 449,
    14369, 479, 2053, 3593, 1597, 7187, 23, 599, 11, 79, 4793, 719, 73, 47, 19, 29,
    137, 7193, 14387, 109, 14389, 1439, 41, 257, 37, 2399, 2879, 59, 4799, 23, 17, 0,
    14401, 19, 4801, 13, 43, 0, 14407, 1801, 1601, 131, 14411, 1201, 29, 7207, 0, 17,
    13, 89, 14419, 103, 19, 7211, 14423, 601, 577, 7213, 229, 3607, 47, 37, 14431, 11,
    17, 1031, 2887, 401, 14437, 7219, 4813, 0, 2063, 29, 11, 23, 107, 233, 14447, 43,
    14449, 0, 4817, 3613, 97, 11, 59, 13, 61, 7229, 761, 241, 14461, 1033, 1607, 113]

private theorem interval48 {n : ℕ} (hr : n ∈ residual) (lo : 14337 ≤ n) (hi : n < 14465) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 14337 witnesses48 = true := by decide +kernel
  have hs : primeRowsRetained 14337 witnesses48 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses49 : List ℕ := [
    11, 2411, 23, 3617, 53, 1447, 29, 67, 41, 7237, 193, 47, 31, 127, 14479, 181,
    1609, 13, 2069, 71, 2897, 7243, 11, 1811, 14489, 0, 43, 3623, 4831, 7247, 13, 151,
    19, 11, 179, 29, 17, 2417, 14503, 37, 967, 7253, 89, 13, 11, 1451, 691, 907,
    23, 41, 2903, 191, 1613, 17, 14519, 0, 13, 53, 47, 3631, 83, 269, 73, 227,
    29, 1453, 1321, 173, 14533, 43, 0, 23, 14537, 2423, 31, 727, 37, 661, 14543, 101,
    2909, 1039, 373, 3637, 14549, 97, 14551, 17, 0, 19, 41, 1213, 14557, 29, 23, 0,
    14561, 809, 14563, 331, 971, 7283, 2081, 607, 17, 47, 1619, 3643, 13, 347, 53, 911,
    43, 37, 61, 0, 2083, 23, 4861, 1823, 2917, 17, 29, 521, 1621, 1459, 14591, 0]

private theorem interval49 {n : ℕ} (hr : n ∈ residual) (lo : 14465 ≤ n) (hi : n < 14593) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 14465 witnesses49 = true := by decide +kernel
  have hs : primeRowsRetained 14465 witnesses49 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses50 : List ℕ := [
    14593, 7297, 139, 41, 11, 811, 13, 73, 31, 149, 17, 1217, 23, 67, 541, 83,
    2087, 487, 19, 13, 4871, 7307, 37, 29, 47, 7309, 11, 43, 14621, 2437, 2089, 457,
    13, 71, 14627, 23, 14629, 0, 4877, 31, 14633, 271, 2927, 3659, 17, 13, 14639, 61,
    0, 7321, 1627, 523, 29, 2441, 97, 1831, 19, 293, 13, 37, 14653, 17, 977, 229,
    14657, 349, 107, 733, 181, 7331, 11, 13, 419, 7333, 4889, 19, 14669, 163, 17, 131,
    67, 23, 587, 1223, 13, 41, 233, 367, 53, 2447, 14683, 3671, 89, 1049, 19, 0,
    37, 13, 59, 3673, 2099, 31, 2939, 11, 23, 7349, 14699, 0, 61, 7351, 29, 919,
    17, 19, 11, 3677, 4903, 1471, 47, 613, 14713, 1051, 109, 283, 14717, 11, 41, 23]

private theorem interval50 {n : ℕ} (hr : n ∈ residual) (lo : 14593 ≤ n) (hi : n < 14721) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 14593 witnesses50 = true := by decide +kernel
  have hs : primeRowsRetained 14593 witnesses50 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses51 : List ℕ := [
    701, 17, 14723, 409, 19, 37, 4909, 263, 11, 491, 14731, 29, 1637, 53, 421, 307,
    14737, 7369, 0, 67, 14741, 0, 23, 19, 983, 73, 14747, 1229, 43, 59, 11, 461,
    14753, 2459, 13, 31, 4919, 47, 14759, 41, 29, 61, 19, 3691, 2953, 23, 14767, 13,
    547, 211, 14771, 1231, 17, 83, 197, 1847, 2111, 821, 14779, 739, 13, 19, 14783, 0,
    2957, 7393, 31, 3697, 23, 0, 2113, 0, 4931, 13, 11, 137, 14797, 151, 4933, 37,
    41, 2467, 113, 3701, 47, 11, 13, 617, 59, 1481, 4937, 0, 14813, 823, 2963, 463,
    11, 31, 29, 13, 14821, 7411, 61, 17, 593, 353, 14827, 11, 4943, 1483, 14831, 103,
    13, 7417, 0, 3709, 37, 2473, 11, 53, 17, 41, 14843, 1237, 2969, 13, 101, 29]

private theorem interval51 {n : ℕ} (hr : n ∈ residual) (lo : 14721 ≤ n) (hi : n < 14849) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 14721 witnesses51 = true := by decide +kernel
  have hs : primeRowsRetained 14721 witnesses51 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses52 : List ℕ := [
    31, 0, 14851, 47, 4951, 1061, 2971, 619, 83, 17, 13, 743, 11, 2477, 89, 929,
    991, 7433, 14867, 59, 14869, 1487, 4957, 11, 107, 37, 0, 3719, 19, 173, 14879, 0,
    23, 1063, 41, 0, 229, 827, 14887, 1861, 709, 1489, 14891, 17, 53, 677, 331, 19,
    14897, 191, 47, 149, 4967, 7451, 2129, 0, 11, 29, 4969, 3727, 17, 71, 13, 233,
    1657, 7457, 19, 113, 2131, 7459, 4973, 373, 43, 829, 14923, 41, 199, 17, 23, 311,
    14929, 1493, 79, 3733, 109, 19, 29, 1867, 13, 11, 14939, 83, 67, 31, 17, 467,
    0, 47, 14947, 37, 11, 13, 14951, 89, 19, 7477, 997, 3739, 14957, 277, 2137, 17,
    4987, 7481, 13, 29, 41, 1069, 1663, 1871, 14969, 499, 11, 19, 31, 7487, 599, 0]

private theorem interval52 {n : ℕ} (hr : n ∈ residual) (lo : 14849 ≤ n) (hi : n < 14977) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 14849 witnesses52 = true := by decide +kernel
  have hs : primeRowsRetained 14849 witnesses52 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses53 : List ℕ := [
    17, 7489, 4993, 107, 71, 11, 14983, 1873, 37, 59, 2141, 1249, 13, 1499, 19, 937,
    11, 0, 2999, 23, 4999, 7499, 53, 0, 2143, 13, 1667, 31, 3001, 41, 43, 67,
    5003, 19, 17, 139, 15013, 7507, 0, 1877, 15017, 2503, 23, 751, 1669, 29, 83, 313,
    601, 683, 5009, 13, 19, 167, 15031, 1879, 5011, 7517, 31, 179, 11, 73, 557, 47,
    89, 23, 307, 3761, 59, 7523, 41, 19, 101, 43, 29, 53, 15053, 193, 3011, 941,
    239, 7529, 11, 251, 15061, 443, 5021, 269, 23, 31, 13, 3767, 5023, 11, 2153, 157,
    15073, 7537, 67, 3769, 15077, 359, 17, 29, 11, 7541, 15083, 419, 431, 19, 47, 23,
    79, 503, 15091, 11, 43, 7547, 3019, 0, 31, 7549, 719, 151, 15101, 839, 11, 59]

private theorem interval53 {n : ℕ} (hr : n ∈ residual) (lo : 14977 ≤ n) (hi : n < 15105) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 14977 witnesses53 = true := by decide +kernel
  have hs : primeRowsRetained 14977 witnesses53 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses54 : List ℕ := [
    19, 83, 15107, 1259, 29, 1511, 23, 1889, 17, 11, 3023, 3779, 5039, 7559, 13, 0,
    15121, 7561, 0, 19, 0, 2521, 2161, 31, 0, 17, 15131, 13, 37, 47, 1009, 0,
    15137, 0, 15139, 757, 103, 67, 19, 631, 13, 7573, 11, 541, 15149, 101, 109, 947,
    5051, 7577, 433, 421, 23, 11, 31, 379, 15161, 0, 59, 17, 337, 7583, 523, 79,
    11, 37, 13, 3793, 15173, 281, 607, 271, 5059, 7589, 43, 23, 17, 7591, 241, 13,
    3037, 2531, 15187, 3797, 61, 31, 11, 211, 15193, 107, 1013, 131, 13, 17, 15199, 0,
    563, 11, 23, 181, 3041, 7603, 37, 1901, 67, 0, 41, 3803, 11, 7607, 17, 317,
    15217, 1087, 89, 761, 31, 43, 1171, 11, 0, 23, 15227, 47, 97, 1523, 5077, 17]

private theorem interval54 {n : ℕ} (hr : n ∈ residual) (lo : 15105 ≤ n) (hi : n < 15233) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 15105 witnesses54 = true := by decide +kernel
  have hs : primeRowsRetained 15105 witnesses54 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses55 : List ℕ := [
    15233, 2539, 11, 293, 1693, 19, 311, 127, 15241, 7621, 5081, 37, 3049, 0, 79, 953,
    23, 61, 101, 31, 2179, 29, 113, 1907, 19, 2543, 15259, 109, 5087, 13, 15263, 53,
    43, 17, 727, 347, 15269, 509, 15271, 23, 1697, 1091, 47, 67, 15277, 7639, 463, 191,
    37, 283, 17, 3821, 1019, 7643, 15287, 0, 15289, 11, 1699, 3823, 41, 2549, 23, 239,
    5099, 7649, 15299, 0, 11, 1093, 5101, 1913, 3061, 2551, 15307, 43, 0, 1531, 61, 0,
    15313, 13, 1021, 547, 53, 23, 15319, 383, 5107, 47, 199, 1277, 613, 79, 131, 479,
    15329, 73, 15331, 3833, 19, 41, 3067, 0, 313, 7669, 5113, 59, 29, 2557, 67, 137,
    31, 7673, 103, 1279, 15349, 307, 17, 19, 13, 853, 37, 11, 5119, 1097, 15359, 0]

private theorem interval55 {n : ℕ} (hr : n ∈ residual) (lo : 15233 ≤ n) (hi : n < 15361) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 15233 witnesses55 = true := by decide +kernel
  have hs : primeRowsRetained 15233 witnesses55 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses56 : List ℕ := [
    15361, 7681, 569, 167, 439, 13, 127, 17, 47, 29, 19, 61, 15373, 7687, 41, 0,
    15377, 233, 0, 769, 1709, 7691, 15383, 641, 17, 157, 23, 3847, 11, 19, 15391, 37,
    733, 43, 3079, 1283, 89, 7699, 59, 0, 15401, 17, 73, 3851, 79, 7703, 71, 107,
    19, 23, 11, 3853, 15413, 367, 3083, 41, 571, 13, 17, 257, 2203, 11, 53, 241,
    617, 857, 15427, 29, 37, 1543, 13, 643, 23, 7717, 0, 17, 43, 83, 15439, 193,
    5147, 1103, 15443, 0, 3089, 7723, 19, 1931, 2207, 103, 15451, 3863, 17, 7727, 11, 0,
    13, 59, 5153, 773, 15461, 859, 0, 1933, 1031, 11, 15467, 1289, 31, 0, 191, 967,
    15473, 2579, 619, 53, 67, 71, 23, 43, 113, 7741, 13, 79, 19, 29, 17, 0]

private theorem interval56 {n : ℕ} (hr : n ∈ residual) (lo : 15361 ≤ n) (hi : n < 15489) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 15361 witnesses56 = true := by decide +kernel
  have hs : primeRowsRetained 15361 witnesses56 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses57 : List ℕ := [
    1721, 1549, 2213, 1291, 15493, 61, 1033, 13, 15497, 0, 1409, 0, 5167, 23, 37, 17,
    443, 7753, 1723, 3877, 13, 0, 15511, 277, 5171, 7757, 29, 431, 59, 7759, 739, 97,
    11, 13, 43, 3881, 23, 1109, 15527, 647, 53, 1553, 31, 353, 317, 863, 13, 971,
    5179, 17, 41, 37, 15541, 409, 11, 29, 3109, 2591, 2221, 23, 71, 311, 15551, 0,
    103, 11, 17, 3889, 47, 2593, 15559, 389, 0, 31, 79, 1297, 11, 43, 5189, 139,
    15569, 173, 23, 17, 29, 599, 89, 59, 37, 7789, 577, 41, 15581, 53, 15583, 487,
    1039, 7793, 11, 433, 17, 1559, 5197, 1949, 31, 23, 3119, 557, 1733, 11, 19, 0,
    15601, 29, 743, 47, 3121, 0, 15607, 1951, 43, 223, 67, 1301, 13, 37, 347, 61]

private theorem interval57 {n : ℕ} (hr : n ∈ residual) (lo : 15489 ≤ n) (hi : n < 15617) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 15489 witnesses57 = true := by decide +kernel
  have hs : primeRowsRetained 15489 witnesses57 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses58 : List ℕ := [
    23, 19, 15619, 71, 41, 73, 919, 0, 0, 13, 5209, 3907, 15629, 521, 11, 977,
    193, 7817, 53, 1303, 19, 1117, 13, 23, 15641, 79, 15643, 3911, 149, 7823, 15647, 163,
    15649, 313, 37, 43, 11, 2609, 31, 19, 307, 7829, 2237, 0, 15661, 41, 23, 89,
    13, 373, 15667, 3917, 1741, 1567, 15671, 653, 2239, 17, 11, 3919, 61, 13, 15679, 0,
    5227, 7841, 15683, 1307, 3137, 23, 83, 37, 29, 523, 13, 3923, 5231, 19, 43, 109,
    11, 47, 5233, 157, 2243, 2617, 41, 13, 349, 7853, 113, 0, 23, 1571, 5237, 491,
    19, 97, 449, 3929, 31, 29, 11, 131, 79, 1123, 1747, 3931, 17, 2621, 15727, 983,
    107, 0, 15731, 19, 15733, 7867, 1049, 281, 15737, 43, 15739, 787, 53, 17, 13, 41]

private theorem interval58 {n : ℕ} (hr : n ∈ residual) (lo : 15617 ≤ n) (hi : n < 15745) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 15617 witnesses58 = true := by decide +kernel
  have hs : primeRowsRetained 15617 witnesses58 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses59 : List ℕ := [
    47, 7873, 29, 31, 15749, 0, 19, 179, 59, 7877, 23, 101, 2251, 7879, 103, 197,
    15761, 37, 11, 563, 1051, 7883, 15767, 73, 13, 19, 751, 3943, 15773, 11, 631, 17,
    1753, 23, 31, 263, 43, 13, 5261, 1973, 41, 877, 15787, 3947, 19, 1579, 15791, 0,
    17, 53, 0, 11, 15797, 2633, 37, 79, 23, 7901, 15803, 439, 29, 1129, 11, 13,
    15809, 17, 97, 59, 251, 7907, 3163, 659, 15817, 11, 5273, 113, 13, 293, 15823, 23,
    211, 41, 17, 1319, 11, 1583, 1759, 1979, 71, 29, 3167, 37, 5279, 7919, 47, 0,
    31, 0, 5281, 17, 3169, 19, 23, 283, 587, 317, 131, 1321, 83, 7927, 151, 991,
    101, 881, 15859, 13, 17, 103, 29, 661, 19, 7933, 41, 3967, 2267, 0, 59, 0]

private theorem interval59 {n : ℕ} (hr : n ∈ residual) (lo : 15745 ≤ n) (hi : n < 15873) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 15745 witnesses59 = true := by decide +kernel
  have hs : primeRowsRetained 15745 witnesses59 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses60 : List ℕ := [
    13, 7937, 127, 0, 15877, 17, 67, 397, 15881, 2647, 2269, 11, 353, 47, 15887, 331,
    15889, 227, 5297, 29, 691, 883, 11, 1987, 757, 7949, 1223, 53, 15901, 7951, 31, 71,
    3181, 11, 15907, 41, 5303, 37, 2273, 0, 15913, 73, 1061, 173, 11, 379, 15919, 199,
    29, 419, 15923, 1327, 13, 7963, 5309, 11, 17, 59, 179, 569, 47, 31, 3187, 83,
    15937, 13, 0, 797, 19, 2657, 107, 1993, 1063, 17, 37, 443, 41, 11, 13, 997,
    43, 2659, 3191, 3989, 197, 79, 15959, 0, 11, 23, 17, 13, 31, 887, 2281, 499,
    5323, 1597, 15971, 0, 15973, 163, 71, 1997, 13, 2663, 19, 47, 761, 61, 1453, 37,
    139, 7993, 0, 571, 59, 13, 15991, 1999, 1777, 727, 457, 31, 17, 19, 5333, 0]

private theorem interval60 {n : ℕ} (hr : n ∈ residual) (lo : 15873 ≤ n) (hi : n < 16001) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 15873 witnesses60 = true := by decide +kernel
  have hs : primeRowsRetained 15873 witnesses60 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses61 : List ℕ := [
    16001, 127, 13, 4001, 97, 53, 16007, 0, 2287, 1601, 593, 4003, 67, 17, 3203, 0,
    19, 8009, 83, 0, 37, 8011, 109, 2003, 641, 2671, 11, 4007, 13, 229, 17, 167,
    16033, 8017, 1069, 19, 29, 0, 43, 401, 5347, 13, 61, 191, 3209, 71, 1783, 17,
    11, 107, 2293, 4013, 5351, 23, 19, 223, 16057, 31, 53, 11, 16061, 2677, 16063, 251,
    0, 29, 16067, 103, 16069, 1607, 11, 41, 16073, 19, 643, 4019, 23, 8039, 2297, 67,
    13, 43, 1787, 4021, 3217, 383, 16087, 2011, 31, 1609, 16091, 149, 0, 13, 29, 503,
    16097, 2683, 17, 0, 1789, 83, 16103, 61, 3221, 8053, 13, 4027, 89, 179, 16111, 19,
    41, 1151, 11, 17, 71, 8059, 199, 31, 47, 2687, 23, 29, 43, 11, 16127, 0]

private theorem interval61 {n : ℕ} (hr : n ∈ residual) (lo : 16001 ≤ n) (hi : n < 16129) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 16001 witnesses61 = true := by decide +kernel
  have hs : primeRowsRetained 16001 witnesses61 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses62 : List ℕ := [
    0, 1613, 19, 37, 13, 2689, 461, 2017, 11, 8069, 16139, 269, 16141, 1153, 5381, 1009,
    3229, 23, 67, 11, 769, 17, 31, 673, 29, 41, 359, 577, 107, 2693, 11, 101,
    5387, 8081, 2309, 449, 53, 59, 17, 43, 19, 0, 103, 13, 599, 8087, 647, 337,
    2311, 8089, 5393, 809, 11, 29, 16183, 0, 13, 8093, 16187, 19, 16189, 1619, 257, 23,
    16193, 2699, 41, 4049, 5399, 89, 97, 0, 953, 8101, 11, 4051, 463, 37, 19, 1013,
    1801, 1621, 13, 193, 31, 67, 47, 2027, 16217, 53, 331, 811, 5407, 8111, 16223, 0,
    59, 19, 601, 4057, 16229, 541, 16231, 2029, 773, 8117, 17, 41, 1249, 23, 5413, 29,
    109, 2707, 37, 31, 0, 8123, 11, 677, 16249, 0, 5417, 239, 16253, 43, 3251, 0]

private theorem interval62 {n : ℕ} (hr : n ∈ residual) (lo : 16129 ≤ n) (hi : n < 16257) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 16129 witnesses62 = true := by decide +kernel
  have hs : primeRowsRetained 16129 witnesses62 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses63 : List ℕ := [
    5419, 11, 71, 271, 23, 47, 139, 107, 3253, 2711, 16267, 83, 11, 1627, 53, 113,
    16273, 79, 31, 313, 41, 2713, 73, 11, 67, 1163, 19, 23, 3257, 17, 61, 509,
    13, 181, 11, 4073, 5431, 8147, 3259, 97, 43, 29, 1811, 163, 16301, 0, 137, 1019,
    1087, 31, 23, 151, 47, 233, 5437, 2039, 11, 2719, 13, 4079, 37, 41, 16319, 0,
    19, 8161, 5441, 11, 653, 907, 29, 157, 5443, 23, 2333, 1361, 16333, 8167, 0, 1021,
    17, 389, 16339, 43, 13, 8171, 59, 227, 467, 743, 5449, 61, 16349, 109, 83, 73,
    23, 13, 3271, 29, 11, 8179, 19, 409, 16361, 101, 16363, 4091, 1091, 167, 13, 0,
    16369, 1637, 17, 4093, 2339, 2729, 131, 23, 53, 19, 11, 0, 16381, 8191, 43]

private theorem interval63 {n : ℕ} (hr : n ∈ residual) (lo : 16257 ≤ n) (hi : n < 16384) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 16257 witnesses63 = true := by decide +kernel
  have hs : primeRowsRetained 16257 witnesses63 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

theorem prime_residual_block_3 {n : ℕ} (hr : n ∈ residual) (lo : 14337 ≤ n) (hi : n < 16384) :
    n ∈ primeResidualOrders := by
  by_cases h48 : n < 14465
  · exact interval48 hr (by omega) h48
  by_cases h49 : n < 14593
  · exact interval49 hr (by omega) h49
  by_cases h50 : n < 14721
  · exact interval50 hr (by omega) h50
  by_cases h51 : n < 14849
  · exact interval51 hr (by omega) h51
  by_cases h52 : n < 14977
  · exact interval52 hr (by omega) h52
  by_cases h53 : n < 15105
  · exact interval53 hr (by omega) h53
  by_cases h54 : n < 15233
  · exact interval54 hr (by omega) h54
  by_cases h55 : n < 15361
  · exact interval55 hr (by omega) h55
  by_cases h56 : n < 15489
  · exact interval56 hr (by omega) h56
  by_cases h57 : n < 15617
  · exact interval57 hr (by omega) h57
  by_cases h58 : n < 15745
  · exact interval58 hr (by omega) h58
  by_cases h59 : n < 15873
  · exact interval59 hr (by omega) h59
  by_cases h60 : n < 16001
  · exact interval60 hr (by omega) h60
  by_cases h61 : n < 16129
  · exact interval61 hr (by omega) h61
  by_cases h62 : n < 16257
  · exact interval62 hr (by omega) h62
  exact interval63 hr (by omega) hi

end Erdos1160.SeedFourteen
