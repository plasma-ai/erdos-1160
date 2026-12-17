module

public import Erdos1160.SeedFourteenPrimeResidualList

@[expose] public section

open Finset

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192

private def witnesses32 : List ℕ := [
    12289, 1229, 17, 7, 647, 683, 2459, 29, 4099, 11, 251, 41, 12301, 6151, 1367, 769,
    23, 293, 31, 17, 11, 1231, 13, 0, 7, 47, 821, 3079, 109, 2053, 97, 0,
    0, 61, 12323, 79, 17, 6163, 7, 23, 12329, 137, 11, 3083, 4111, 7, 2467, 257,
    73, 31, 457, 617, 41, 17, 12343, 1543, 823, 6173, 12347, 0, 53, 19, 23, 193,
    1123, 29, 353, 3089, 1373, 167, 17, 103, 47, 883, 13, 281, 2473, 229, 83, 773,
    19, 1237, 89, 1031, 12373, 23, 0, 0, 12377, 2063, 12379, 619, 4127, 41, 29, 43,
    2477, 11, 4129, 19, 13, 59, 12391, 1549, 17, 6197, 37, 1033, 23, 6199, 4133, 31,
    12401, 53, 79, 443, 827, 6203, 19, 47, 12409, 17, 197, 29, 12413, 2069, 13, 97]

private theorem interval32 {n : ℕ} (hr : n ∈ residual) (lo : 12289 ≤ n) (hi : n < 12417) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 12289 witnesses32 = true := by decide +kernel
  have hs : primeRowsRetained 12289 witnesses32 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses33 : List ℕ := [
    4139, 7, 11, 23, 12421, 6211, 41, 1553, 71, 19, 43, 13, 1381, 11, 31, 0,
    12433, 6217, 829, 3109, 12437, 691, 7, 311, 11, 6221, 23, 61, 19, 127, 461, 389,
    59, 83, 12451, 11, 593, 13, 47, 173, 12457, 6229, 4153, 89, 17, 31, 103, 19,
    277, 23, 7, 1039, 37, 29, 4157, 1559, 12473, 0, 499, 3119, 4159, 17, 12479, 0,
    7, 0, 19, 3121, 11, 2081, 12487, 223, 23, 1249, 12491, 347, 13, 6247, 0, 11,
    12497, 2083, 29, 0, 463, 19, 12503, 521, 41, 37, 11, 53, 7, 139, 12511, 17,
    43, 6257, 2503, 149, 12517, 11, 107, 313, 19, 2087, 7, 101, 167, 6263, 12527, 29,
    17, 179, 4177, 241, 83, 2089, 23, 1567, 7, 6269, 12539, 0, 12541, 6271, 37, 0]

private theorem interval33 {n : ℕ} (hr : n ∈ residual) (lo : 12417 ≤ n) (hi : n < 12545) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 12417 witnesses33 = true := by decide +kernel
  have hs : primeRowsRetained 12417 witnesses33 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses34 : List ℕ := [
    13, 41, 12547, 3137, 47, 251, 11, 523, 12553, 6277, 31, 43, 29, 23, 19, 157,
    53, 11, 17, 349, 7, 61, 59, 1571, 12569, 419, 13, 449, 11, 6287, 503, 131,
    12577, 19, 7, 17, 23, 233, 12583, 13, 839, 29, 41, 1049, 12589, 1259, 1399, 787,
    257, 2099, 229, 47, 13, 6299, 43, 0, 12601, 6301, 4201, 23, 2521, 191, 7, 197,
    467, 13, 12611, 1051, 12613, 17, 0, 19, 11, 701, 12619, 631, 7, 6311, 13, 263,
    101, 59, 23, 41, 73, 421, 17, 1579, 4211, 6317, 7, 0, 12637, 71, 11, 0,
    12641, 43, 47, 109, 281, 6323, 12647, 17, 13, 23, 4217, 3163, 12653, 0, 2531, 113,
    4219, 6329, 12659, 211, 11, 13, 67, 1583, 17, 2111, 53, 3167, 41, 7, 12671, 0]

private theorem interval34 {n : ℕ} (hr : n ∈ residual) (lo : 12545 ≤ n) (hi : n < 12673) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 12545 witnesses34 = true := by decide +kernel
  have hs : primeRowsRetained 12545 witnesses34 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses35 : List ℕ := [
    19, 6337, 0, 3169, 7, 2113, 31, 317, 1409, 17, 11, 151, 43, 6343, 4229, 61,
    12689, 47, 37, 19, 4231, 11, 2539, 0, 12697, 907, 17, 127, 13, 73, 12703, 397,
    0, 6353, 97, 353, 71, 31, 19, 227, 12713, 163, 2543, 0, 157, 6359, 7, 53,
    12721, 6361, 4241, 3181, 509, 7, 13, 37, 4243, 67, 29, 1061, 7, 6367, 283, 199,
    47, 193, 12739, 0, 31, 277, 12743, 59, 2549, 6373, 607, 3187, 11, 0, 41, 797,
    13, 911, 2551, 1063, 12757, 6379, 4253, 0, 7, 709, 12763, 3191, 37, 13, 17, 0,
    0, 1277, 11, 31, 53, 2129, 73, 1597, 4259, 6389, 13, 71, 12781, 83, 4261, 47,
    2557, 2131, 19, 139, 29, 1279, 12791, 13, 11, 6397, 853, 457, 67, 79, 12799, 0]

private theorem interval35 {n : ℕ} (hr : n ∈ residual) (lo : 12673 ≤ n) (hi : n < 12801) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 12673 witnesses35 = true := by decide +kernel
  have hs : primeRowsRetained 12673 witnesses35 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses36 : List ℕ := [
    17, 37, 7, 97, 13, 19, 1423, 1601, 12809, 61, 23, 3203, 4271, 43, 11, 89,
    7, 13, 4273, 641, 12821, 2137, 12823, 229, 19, 53, 101, 1069, 12829, 1283, 13, 401,
    41, 31, 17, 3209, 389, 131, 37, 107, 12841, 6421, 1427, 19, 367, 2141, 29, 73,
    4283, 257, 71, 0, 12853, 6427, 857, 1607, 23, 2143, 7, 643, 1429, 59, 19, 67,
    31, 7, 4289, 3217, 17, 0, 61, 1609, 7, 41, 103, 29, 79, 47, 53, 0,
    11, 19, 13, 3221, 859, 17, 263, 179, 12889, 1289, 4297, 11, 12893, 307, 2579, 0,
    1433, 6449, 12899, 43, 7, 6451, 23, 1613, 29, 239, 12907, 7, 13, 1291, 12911, 269,
    37, 11, 41, 3229, 12917, 2153, 12919, 17, 59, 71, 12923, 359, 11, 23, 31, 101]

private theorem interval36 {n : ℕ} (hr : n ∈ residual) (lo : 12801 ≤ n) (hi : n < 12929) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 12801 witnesses36 = true := by decide +kernel
  have hs : primeRowsRetained 12801 witnesses36 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses37 : List ℕ := [
    7, 431, 67, 53, 479, 29, 13, 0, 17, 6469, 19, 647, 12941, 719, 0, 809,
    863, 6473, 107, 13, 23, 37, 1439, 1619, 12953, 17, 2591, 41, 617, 19, 12959, 0,
    13, 6481, 29, 463, 2593, 2161, 12967, 1621, 11, 1297, 7, 47, 12973, 13, 173, 811,
    19, 103, 12979, 11, 4327, 6491, 12983, 541, 53, 151, 37, 17, 31, 433, 11, 29,
    61, 73, 23, 0, 41, 67, 7, 0, 13001, 11, 13003, 3251, 0, 7, 13007, 271,
    13009, 1301, 4337, 3253, 11, 241, 137, 1627, 4339, 23, 47, 31, 29, 383, 1447, 11,
    521, 167, 7, 3257, 43, 1303, 83, 181, 13033, 0, 11, 3259, 13037, 41, 13, 163,
    23, 6521, 13043, 1087, 2609, 11, 4349, 233, 13049, 0, 31, 13, 229, 61, 7, 0]

private theorem interval37 {n : ℕ} (hr : n ∈ residual) (lo : 12929 ≤ n) (hi : n < 13057) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 12929 witnesses37 = true := by decide +kernel
  have hs : primeRowsRetained 12929 witnesses37 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses38 : List ℕ := [
    11, 6529, 1451, 653, 37, 7, 13063, 23, 13, 47, 73, 0, 7, 1307, 4357, 43,
    17, 2179, 523, 7, 1453, 13, 29, 109, 103, 31, 89, 3271, 2617, 727, 23, 409,
    4363, 0, 19, 1091, 13093, 6547, 97, 1637, 7, 37, 13099, 131, 397, 6551, 13103, 0,
    2621, 6553, 17, 29, 13109, 23, 7, 149, 31, 79, 43, 1093, 13, 7, 4373, 41,
    13121, 0, 11, 17, 0, 6563, 13127, 547, 19, 13, 1459, 67, 23, 199, 37, 821,
    29, 6569, 1877, 73, 17, 6571, 13, 31, 11, 313, 13147, 19, 487, 263, 13151, 137,
    7, 6577, 877, 23, 59, 43, 13159, 47, 41, 6581, 13163, 1097, 2633, 29, 0, 823,
    13, 439, 13171, 37, 4391, 7, 17, 61, 13177, 11, 23, 659, 269, 0, 13183, 103]

private theorem interval38 {n : ℕ} (hr : n ∈ residual) (lo : 13057 ≤ n) (hi : n < 13185) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 13057 witnesses38 = true := by decide +kernel
  have hs : primeRowsRetained 13057 witnesses38 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses39 : List ℕ := [
    293, 19, 13187, 157, 109, 1319, 4397, 17, 79, 733, 29, 3299, 53, 6599, 67, 0,
    43, 7, 163, 3301, 19, 31, 47, 127, 7, 1321, 11, 367, 73, 6607, 881, 59,
    13217, 2203, 13219, 661, 113, 11, 7, 29, 0, 17, 4409, 3307, 13229, 0, 101, 827,
    11, 13, 2647, 1103, 31, 6619, 1471, 331, 13241, 2207, 17, 11, 883, 37, 13, 0,
    13249, 53, 631, 3313, 29, 0, 11, 1657, 491, 7, 13259, 0, 89, 19, 4421, 829,
    379, 67, 13267, 31, 4423, 1327, 23, 79, 13, 6637, 59, 3319, 11, 2213, 271, 83,
    19, 29, 37, 41, 2657, 73, 43, 11, 97, 443, 13291, 3323, 211, 23, 2659, 277,
    13297, 61, 11, 0, 283, 739, 53, 1663, 887, 6653, 7, 1109, 13309, 0, 29, 0]

private theorem interval39 {n : ℕ} (hr : n ∈ residual) (lo : 13185 ≤ n) (hi : n < 13313) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 13185 witnesses39 = true := by decide +kernel
  have hs : primeRowsRetained 13185 witnesses39 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses40 : List ℕ := [
    13313, 7, 2663, 3329, 23, 6659, 19, 37, 7, 6661, 4441, 3331, 13, 2221, 13327, 0,
    1481, 31, 13331, 101, 67, 59, 127, 1667, 13337, 0, 13339, 29, 4447, 953, 11, 139,
    17, 6673, 1483, 71, 7, 89, 79, 1669, 4451, 11, 2671, 53, 37, 6679, 61, 167,
    31, 17, 7, 257, 0, 41, 13367, 557, 29, 7, 4457, 3343, 43, 743, 107, 11,
    13, 6689, 17, 223, 13381, 6691, 1487, 239, 2677, 23, 11, 3347, 4463, 13, 7, 31,
    59, 37, 19, 17, 13397, 11, 13399, 67, 1489, 6701, 13, 1117, 7, 6703, 41, 419,
    23, 149, 13411, 7, 17, 19, 2683, 13, 13417, 6709, 71, 61, 13421, 2237, 31, 839,
    179, 137, 29, 373, 13, 17, 37, 23, 19, 2239, 2687, 3359, 1493, 6719, 89, 0]

private theorem interval40 {n : ℕ} (hr : n ∈ residual) (lo : 13313 ≤ n) (hi : n < 13441) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 13313 witnesses40 = true := by decide +kernel
  have hs : primeRowsRetained 13313 witnesses40 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses41 : List ℕ := [
    13441, 13, 4481, 3361, 2689, 83, 17, 0, 4483, 269, 13451, 19, 11, 7, 13, 0,
    13457, 2243, 43, 673, 7, 53, 13463, 0, 2693, 6733, 0, 37, 13469, 449, 19, 421,
    499, 6737, 11, 1123, 13477, 23, 4493, 337, 13, 107, 97, 3371, 0, 11, 13487, 281,
    7, 19, 1499, 3373, 103, 13, 2699, 241, 11, 17, 13499, 0, 23, 43, 7, 211,
    37, 2251, 13, 11, 19, 193, 59, 563, 13513, 233, 17, 109, 7, 751, 11, 0,
    4507, 6761, 13523, 23, 541, 6763, 167, 19, 83, 11, 1933, 17, 347, 101, 2707, 0,
    13537, 967, 4513, 677, 11, 37, 29, 1693, 43, 521, 19, 1129, 17, 271, 4517, 0,
    13553, 251, 2711, 3389, 4519, 6779, 7, 113, 71, 6781, 137, 3391, 2713, 17, 13567, 53]

private theorem interval41 {n : ℕ} (hr : n ∈ residual) (lo : 13441 ≤ n) (hi : n < 13569) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 13441 witnesses41 = true := by decide +kernel
  have hs : primeRowsRetained 13441 witnesses41 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses42 : List ℕ := [
    4523, 23, 41, 0, 277, 617, 181, 1697, 13577, 31, 37, 97, 503, 6791, 47, 283,
    11, 6793, 7, 43, 107, 151, 13591, 1699, 23, 7, 2719, 103, 13597, 13, 1511, 0,
    29, 2267, 61, 19, 907, 6803, 11, 0, 31, 1361, 13, 83, 13613, 2269, 7, 23,
    17, 11, 13619, 227, 53, 139, 19, 131, 109, 757, 13627, 3407, 59, 29, 43, 71,
    13633, 17, 101, 487, 13, 2273, 23, 31, 4547, 19, 7, 379, 2729, 6823, 4549, 853,
    13649, 0, 11, 3413, 37, 6827, 2731, 569, 7, 6829, 29, 683, 19, 23, 13, 61,
    911, 6833, 79, 17, 13669, 1367, 0, 1709, 113, 43, 547, 13, 47, 977, 13679, 0,
    13681, 6841, 4561, 311, 23, 2281, 13687, 59, 0, 0, 13691, 163, 13693, 41, 11, 107]

private theorem interval42 {n : ℕ} (hr : n ∈ residual) (lo : 13569 ≤ n) (hi : n < 13697) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 13569 witnesses42 = true := by decide +kernel
  have hs : primeRowsRetained 13569 witnesses42 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses43 : List ℕ := [
    13697, 761, 7, 137, 4567, 17, 71, 571, 2741, 89, 1523, 23, 13709, 457, 13711, 857,
    7, 6857, 13, 127, 11, 0, 17, 0, 13721, 2287, 13723, 47, 61, 6863, 53, 0,
    13729, 1373, 23, 3433, 31, 109, 41, 17, 241, 6869, 11, 229, 7, 6871, 509, 859,
    2749, 29, 59, 491, 4583, 11, 13751, 191, 17, 13, 131, 181, 13757, 2293, 13759, 43,
    11, 7, 13763, 31, 2753, 6883, 13, 1721, 281, 0, 47, 11, 4591, 71, 19, 0,
    599, 0, 1531, 53, 13781, 2297, 7, 1723, 919, 61, 17, 383, 13789, 197, 4597, 431,
    13, 19, 31, 3449, 7, 6899, 13799, 0, 37, 67, 43, 17, 251, 59, 13807, 863,
    4603, 1381, 7, 1151, 19, 6907, 307, 157, 41, 47, 13, 691, 17, 6911, 23, 0]

private theorem interval43 {n : ℕ} (hr : n ∈ residual) (lo : 13697 ≤ n) (hi : n < 13825) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 13697 witnesses43 = true := by decide +kernel
  have hs : primeRowsRetained 13697 witnesses43 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses44 : List ℕ := [
    79, 31, 419, 3457, 13829, 461, 13831, 19, 29, 6917, 2767, 1153, 101, 17, 659, 173,
    13841, 769, 109, 3461, 13, 23, 61, 577, 11, 277, 19, 3463, 7, 2309, 17, 433,
    31, 41, 13859, 0, 167, 29, 4621, 1733, 47, 2311, 283, 3467, 23, 19, 11, 0,
    13873, 991, 0, 3469, 13877, 257, 13879, 347, 7, 11, 13883, 89, 2777, 53, 1543, 0,
    19, 463, 29, 23, 11, 6947, 7, 193, 13, 6949, 41, 139, 13901, 7, 13903, 11,
    103, 409, 13907, 19, 7, 13, 4637, 37, 13913, 773, 23, 71, 4639, 6959, 31, 0,
    13921, 6961, 13, 0, 557, 211, 19, 1741, 4643, 199, 13931, 43, 13933, 6967, 929, 13,
    7, 23, 53, 41, 1549, 6971, 73, 0, 2789, 19, 4649, 11, 13, 31, 7, 109]

private theorem interval44 {n : ℕ} (hr : n ∈ residual) (lo : 13825 ≤ n) (hi : n < 13953) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 13825 witnesses44 = true := by decide +kernel
  have hs : primeRowsRetained 13825 witnesses44 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses45 : List ℕ := [
    4651, 6977, 2791, 1163, 17, 7, 11, 349, 23, 13, 13963, 3491, 19, 6983, 13967, 97,
    61, 127, 4657, 499, 89, 137, 13, 1747, 1553, 29, 7, 233, 11, 6991, 79, 19,
    2797, 37, 71, 13, 4663, 1399, 17, 53, 7, 6997, 311, 3499, 13997, 2333, 13999, 0,
    13, 7001, 19, 389, 2801, 47, 23, 103, 14009, 467, 14011, 31, 173, 11, 2803, 73,
    107, 43, 4673, 701, 2003, 19, 37, 1753, 11, 7013, 83, 167, 14029, 23, 1559, 877,
    14033, 2339, 7, 29, 4679, 7019, 101, 0, 19, 7, 31, 3511, 0, 2341, 1277, 439,
    7, 281, 14051, 1171, 13, 7027, 937, 251, 14057, 71, 17, 0, 43, 79, 41, 293,
    29, 13, 521, 3517, 11, 67, 14071, 1759, 4691, 31, 563, 23, 7, 7039, 13, 0]

private theorem interval45 {n : ℕ} (hr : n ∈ residual) (lo : 13953 ≤ n) (hi : n < 14081) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 13953 witnesses45 = true := by decide +kernel
  have hs : primeRowsRetained 13953 witnesses45 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses46 : List ℕ := [
    14081, 2347, 14083, 7, 313, 7043, 14087, 587, 73, 1409, 11, 13, 17, 29, 2819, 881,
    37, 0, 23, 47, 59, 11, 1567, 41, 13, 2351, 14107, 3527, 4703, 17, 103, 0,
    11, 7057, 941, 3529, 19, 13, 2017, 353, 523, 23, 29, 107, 113, 1009, 17, 883,
    71, 157, 13, 3533, 673, 37, 11, 31, 67, 7069, 1571, 101, 79, 2357, 14143, 13,
    23, 11, 43, 131, 14149, 283, 53, 29, 14153, 337, 19, 3539, 13, 7079, 14159, 0,
    0, 73, 4721, 3541, 2833, 787, 31, 23, 4723, 13, 37, 1181, 14173, 19, 0, 443,
    14177, 139, 11, 709, 29, 7, 13, 197, 2837, 41, 4729, 3547, 7, 43, 23, 887,
    19, 47, 17, 0, 14197, 31, 4733, 71, 11, 263, 7, 53, 947, 7103, 14207, 37]

private theorem interval46 {n : ℕ} (hr : n ∈ residual) (lo : 14081 ≤ n) (hi : n < 14209) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 14081 witnesses46 = true := by decide +kernel
  have hs : primeRowsRetained 14081 witnesses46 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses47 : List ℕ := [
    1093, 29, 1579, 17, 61, 23, 2843, 1777, 677, 7109, 59, 79, 14221, 547, 11, 127,
    569, 2371, 41, 3557, 17, 1423, 7, 593, 43, 11, 73, 3559, 23, 113, 29, 89,
    47, 7121, 14243, 1187, 11, 17, 1583, 137, 14249, 19, 14251, 7, 4751, 7127, 2851, 0,
    53, 7129, 97, 23, 13, 2377, 17, 1783, 317, 1019, 11, 29, 19, 1427, 67, 223,
    7, 61, 571, 43, 4759, 59, 109, 0, 14281, 37, 0, 3571, 2857, 2381, 7, 19,
    433, 1429, 31, 397, 14293, 7, 953, 1787, 17, 2383, 79, 13, 7, 7151, 14303, 149,
    2861, 311, 19, 73, 41, 0, 11, 1789, 13, 17, 409, 1193, 103, 7159, 37, 179,
    14321, 11, 14323, 3581, 191, 13, 14327, 199, 7, 1433, 17, 3583, 11, 2389, 47, 0]

private theorem interval47 {n : ℕ} (hr : n ∈ residual) (lo : 14209 ≤ n) (hi : n < 14337) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 14209 witnesses47 = true := by decide +kernel
  have hs : primeRowsRetained 14209 witnesses47 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

theorem prime_residual_block_2 {n : ℕ} (hr : n ∈ residual) (lo : 12289 ≤ n) (hi : n < 14337) :
    n ∈ primeResidualOrders := by
  by_cases h32 : n < 12417
  · exact interval32 hr (by omega) h32
  by_cases h33 : n < 12545
  · exact interval33 hr (by omega) h33
  by_cases h34 : n < 12673
  · exact interval34 hr (by omega) h34
  by_cases h35 : n < 12801
  · exact interval35 hr (by omega) h35
  by_cases h36 : n < 12929
  · exact interval36 hr (by omega) h36
  by_cases h37 : n < 13057
  · exact interval37 hr (by omega) h37
  by_cases h38 : n < 13185
  · exact interval38 hr (by omega) h38
  by_cases h39 : n < 13313
  · exact interval39 hr (by omega) h39
  by_cases h40 : n < 13441
  · exact interval40 hr (by omega) h40
  by_cases h41 : n < 13569
  · exact interval41 hr (by omega) h41
  by_cases h42 : n < 13697
  · exact interval42 hr (by omega) h42
  by_cases h43 : n < 13825
  · exact interval43 hr (by omega) h43
  by_cases h44 : n < 13953
  · exact interval44 hr (by omega) h44
  by_cases h45 : n < 14081
  · exact interval45 hr (by omega) h45
  by_cases h46 : n < 14209
  · exact interval46 hr (by omega) h46
  exact interval47 hr (by omega) hi

end Erdos1160.SeedFourteen
