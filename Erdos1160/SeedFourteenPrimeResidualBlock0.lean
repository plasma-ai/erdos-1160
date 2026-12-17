module

public import Erdos1160.SeedFourteenPrimeResidualList

@[expose] public section

open Finset

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192

private def witnesses0 : List ℕ := [
    2731, 17, 11, 683, 7, 4099, 911, 41, 59, 1367, 13, 7, 547, 11, 29, 19,
    8209, 821, 7, 2053, 43, 0, 31, 79, 11, 7, 8219, 137, 8221, 4111, 2741, 257,
    7, 457, 19, 17, 13, 823, 8231, 0, 8233, 23, 61, 29, 8237, 1373, 107, 103,
    41, 13, 8243, 229, 5, 19, 2749, 1031, 73, 0, 223, 2063, 131, 4127, 13, 43,
    23, 4129, 2753, 59, 11, 0, 8263, 1033, 19, 4133, 7, 53, 8269, 5, 919, 47,
    8273, 197, 331, 2069, 31, 4139, 17, 0, 0, 41, 11, 19, 5, 1381, 8287, 0,
    307, 5, 8291, 691, 8293, 11, 79, 17, 8297, 461, 43, 83, 2767, 7, 23, 173,
    11, 4153, 13, 31, 7, 277, 8311, 1039, 17, 4157, 5, 0, 8317, 4159, 47, 0]

private theorem interval0 {n : ℕ} (hr : n ∈ residual) (lo : 8193 ≤ n) (hi : n < 8321) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 8193 witnesses0 = true := by decide +kernel
  have hs : primeRowsRetained 8193 witnesses0 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses1 : List ℕ := [
    53, 73, 29, 2081, 0, 23, 11, 347, 8329, 0, 2777, 2083, 13, 463, 5, 521,
    397, 11, 31, 139, 19, 43, 103, 149, 5, 13, 17, 2087, 23, 167, 7, 29,
    8353, 4177, 557, 2089, 61, 7, 13, 0, 929, 37, 8363, 17, 5, 47, 2789, 523,
    8369, 31, 11, 23, 2791, 53, 67, 349, 8377, 59, 19, 419, 29, 127, 83, 131,
    5, 599, 8387, 233, 8389, 5, 2797, 1049, 7, 1399, 5, 2099, 311, 13, 37, 0,
    31, 4201, 2801, 11, 0, 467, 7, 1051, 2803, 0, 13, 701, 47, 7, 17, 263,
    19, 23, 8419, 421, 7, 4211, 8423, 0, 337, 11, 0, 43, 8429, 281, 8431, 17,
    937, 4217, 241, 19, 11, 4219, 97, 211, 23, 67, 8443, 2111, 5, 103, 8447, 0]

private theorem interval1 {n : ℕ} (hr : n ∈ residual) (lo : 8321 ≤ n) (hi : n < 8449) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 8321 witnesses1 = true := by decide +kernel
  have hs : primeRowsRetained 8321 witnesses1 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses2 : List ℕ := [
    17, 0, 313, 2113, 79, 1409, 19, 151, 2819, 4229, 11, 47, 8461, 4231, 7, 0,
    5, 17, 8467, 73, 941, 0, 43, 353, 37, 19, 113, 163, 173, 157, 61, 0,
    257, 4241, 17, 101, 5, 4243, 41, 1061, 13, 283, 7, 193, 19, 31, 5, 59,
    29, 7, 2833, 17, 8501, 13, 11, 1063, 0, 4253, 47, 709, 67, 37, 2837, 19,
    8513, 11, 131, 2129, 17, 4259, 7, 71, 8521, 4261, 947, 2131, 31, 29, 8527, 13,
    2843, 853, 19, 79, 23, 17, 5, 11, 8537, 1423, 8539, 61, 13, 4271, 8543, 89,
    5, 4273, 37, 2137, 83, 19, 17, 1069, 2851, 7, 59, 31, 43, 11, 317, 107,
    7, 1427, 8563, 2141, 571, 4283, 13, 0, 11, 5, 2857, 2143, 8573, 1429, 0, 67]

private theorem interval2 {n : ℕ} (hr : n ∈ residual) (lo : 8449 ≤ n) (hi : n < 8577) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 8449 witnesses2 = true := by decide +kernel
  have hs : primeRowsRetained 8449 witnesses2 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses3 : List ℕ := [
    953, 4289, 23, 0, 8581, 613, 2861, 29, 17, 0, 31, 19, 7, 5, 71, 179,
    13, 4297, 191, 7, 8597, 1433, 8599, 43, 47, 17, 7, 239, 1721, 13, 19, 269,
    8609, 0, 79, 2153, 11, 59, 5, 359, 7, 31, 17, 431, 37, 479, 8623, 0,
    23, 19, 8627, 719, 8629, 863, 137, 83, 89, 1439, 11, 17, 2879, 617, 53, 0,
    8641, 29, 43, 2161, 7, 11, 8647, 47, 0, 173, 41, 103, 17, 4327, 577, 541,
    11, 37, 7, 433, 2887, 61, 8663, 0, 5, 7, 107, 11, 8669, 0, 13, 271,
    59, 4337, 347, 241, 8677, 4339, 11, 0, 8681, 1447, 457, 13, 5, 43, 7, 181,
    8689, 11, 2897, 41, 8693, 23, 5, 1087, 13, 4349, 8699, 0, 11, 229, 967, 0]

private theorem interval3 {n : ℕ} (hr : n ∈ residual) (lo : 8577 ≤ n) (hi : n < 8705) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 8577 witnesses3 = true := by decide +kernel
  have hs : primeRowsRetained 8577 witnesses3 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses4 : List ℕ := [
    1741, 1451, 8707, 7, 2903, 13, 31, 0, 8713, 4357, 83, 2179, 23, 1453, 8719, 109,
    0, 89, 13, 727, 349, 4363, 2909, 1091, 29, 97, 8731, 37, 41, 397, 5, 0,
    8737, 17, 971, 23, 8741, 47, 7, 1093, 53, 4373, 8747, 0, 13, 0, 2917, 547,
    8753, 1459, 103, 199, 7, 29, 19, 73, 8761, 13, 23, 7, 5, 487, 11, 137,
    37, 5, 179, 43, 31, 41, 0, 1097, 67, 0, 8779, 439, 2927, 4391, 8783, 61,
    7, 23, 29, 0, 11, 293, 59, 157, 977, 4397, 5, 733, 19, 53, 7, 0,
    677, 163, 8803, 31, 587, 7, 8807, 367, 23, 881, 89, 2203, 7, 113, 41, 29,
    2939, 4409, 8819, 0, 8821, 11, 17, 1103, 353, 1471, 13, 2207, 109, 883, 8831, 0]

private theorem interval4 {n : ℕ} (hr : n ∈ residual) (lo : 8705 ≤ n) (hi : n < 8833) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 8705 witnesses4 = true := by decide +kernel
  have hs : primeRowsRetained 8705 witnesses4 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses5 : List ℕ := [
    73, 631, 19, 0, 8837, 491, 8839, 0, 421, 4421, 37, 67, 29, 4423, 983, 79,
    8849, 59, 53, 2213, 13, 19, 23, 41, 17, 43, 2953, 443, 8861, 211, 8863, 277,
    197, 11, 8867, 739, 181, 5, 2957, 1109, 19, 29, 71, 317, 11, 23, 13, 37,
    83, 4441, 0, 2221, 5, 1481, 8887, 11, 2963, 5, 17, 13, 8893, 4447, 5, 139,
    7, 1483, 11, 89, 23, 4451, 29, 53, 13, 61, 2969, 17, 59, 0, 7, 557,
    2971, 4457, 5, 743, 37, 0, 991, 223, 11, 1487, 8923, 23, 0, 4463, 79, 0,
    8929, 19, 13, 11, 8933, 1489, 5, 1117, 331, 41, 7, 149, 8941, 17, 11, 13,
    5, 71, 23, 2237, 19, 179, 8951, 373, 7, 37, 199, 2239, 53, 1493, 31, 0]

private theorem interval5 {n : ℕ} (hr : n ∈ residual) (lo : 8833 ≤ n) (hi : n < 8961) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 8833 witnesses5 = true := by decide +kernel
  have hs : primeRowsRetained 8833 witnesses5 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses6 : List ℕ := [
    29, 4481, 8963, 83, 163, 4483, 61, 19, 8969, 23, 8971, 2243, 997, 641, 359, 0,
    47, 0, 41, 449, 7, 499, 13, 1123, 5, 4493, 11, 107, 89, 29, 37, 281,
    17, 1499, 5, 13, 2999, 11, 8999, 0, 9001, 7, 3001, 2251, 1801, 19, 9007, 563,
    11, 17, 9011, 751, 9013, 4507, 601, 0, 71, 167, 29, 11, 31, 13, 1289, 0,
    0, 4513, 17, 37, 9029, 43, 11, 1129, 3011, 4517, 5, 251, 7, 4519, 23, 113,
    9041, 11, 9043, 17, 0, 4523, 83, 13, 9049, 181, 7, 31, 11, 503, 1811, 283,
    3019, 7, 9059, 151, 13, 23, 19, 11, 5, 1511, 9067, 2267, 3023, 5, 47, 0,
    43, 13, 0, 2269, 29, 17, 7, 227, 1009, 19, 31, 757, 5, 59, 13, 71]

private theorem interval6 {n : ℕ} (hr : n ∈ residual) (lo : 8961 ≤ n) (hi : n < 9089) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 8961 witnesses6 = true := by decide +kernel
  have hs : primeRowsRetained 8961 witnesses6 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses7 : List ℕ := [
    61, 101, 9091, 2273, 7, 4547, 5, 379, 11, 4549, 337, 0, 19, 37, 9103, 569,
    607, 29, 7, 23, 9109, 911, 3037, 17, 13, 31, 5, 43, 1013, 47, 11, 0,
    1303, 4561, 3041, 2281, 73, 0, 9127, 163, 17, 83, 23, 761, 9133, 4567, 29, 571,
    9137, 1523, 19, 5, 11, 7, 41, 127, 31, 17, 3049, 2287, 7, 61, 9151, 11,
    113, 23, 1831, 109, 9157, 19, 43, 229, 9161, 509, 11, 29, 47, 4583, 89, 191,
    53, 131, 1019, 2293, 9173, 11, 367, 31, 19, 13, 67, 0, 9181, 4591, 3061, 41,
    11, 1531, 9187, 2297, 1021, 5, 7, 383, 29, 4597, 5, 19, 17, 7, 9199, 23,
    3067, 43, 9203, 59, 7, 4603, 31, 1151, 9209, 307, 61, 47, 37, 17, 5, 0]

private theorem interval7 {n : ℕ} (hr : n ∈ residual) (lo : 9089 ≤ n) (hi : n < 9217) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 9089 witnesses7 = true := by decide +kernel
  have hs : primeRowsRetained 9089 witnesses7 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses8 : List ℕ := [
    13, 419, 439, 461, 9221, 29, 23, 1153, 41, 659, 9227, 769, 11, 13, 17, 577,
    7, 19, 5, 2309, 3079, 31, 9239, 0, 9241, 4621, 79, 2311, 5, 23, 7, 0,
    3083, 37, 11, 257, 19, 7, 617, 13, 9257, 1543, 47, 463, 0, 11, 59, 193,
    5, 41, 3089, 331, 13, 103, 73, 19, 11, 4637, 7, 773, 9277, 4639, 1031, 0,
    9281, 0, 9283, 11, 5, 4643, 37, 0, 7, 5, 19, 23, 9293, 1549, 11, 83,
    1033, 4649, 17, 31, 71, 4651, 7, 1163, 1861, 11, 41, 179, 29, 19, 9311, 97,
    67, 4657, 23, 137, 0, 1553, 9319, 233, 13, 59, 9323, 37, 373, 4663, 3109, 53,
    19, 311, 31, 2333, 17, 13, 5, 389, 9337, 23, 11, 5, 9341, 173, 9343, 73]

private theorem interval8 {n : ℕ} (hr : n ∈ residual) (lo : 9217 ≤ n) (hi : n < 9345) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 9217 witnesses8 = true := by decide +kernel
  have hs : primeRowsRetained 9217 witnesses8 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses9 : List ℕ := [
    89, 4673, 13, 19, 9349, 17, 1039, 167, 47, 1559, 1871, 2339, 3119, 4679, 191, 0,
    23, 31, 3121, 2341, 5, 223, 17, 1171, 347, 5, 9371, 71, 7, 43, 0, 293,
    9377, 521, 83, 67, 53, 4691, 11, 0, 5, 13, 7, 2347, 41, 313, 9391, 587,
    31, 61, 5, 29, 9397, 37, 13, 47, 7, 1567, 9403, 2351, 0, 4703, 23, 0,
    0, 941, 3137, 13, 9413, 523, 5, 11, 43, 17, 9419, 157, 9421, 673, 349, 31,
    13, 1571, 11, 2357, 449, 23, 9431, 131, 9433, 53, 17, 337, 9437, 0, 9439, 59,
    1049, 4721, 19, 787, 5, 4723, 47, 1181, 859, 0, 13, 17, 23, 29, 31, 197,
    193, 4729, 1051, 0, 9461, 19, 9463, 0, 631, 4733, 9467, 263, 17, 5, 7, 37]

private theorem interval9 {n : ℕ} (hr : n ∈ residual) (lo : 9345 ≤ n) (hi : n < 9473) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 9345 witnesses9 = true := by decide +kernel
  have hs : primeRowsRetained 9345 witnesses9 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses10 : List ℕ := [
    9473, 1579, 379, 23, 0, 7, 9479, 79, 19, 11, 29, 2371, 7, 31, 53, 593,
    3163, 73, 9491, 113, 11, 47, 211, 1187, 9497, 1583, 7, 0, 3167, 4751, 13, 0,
    1901, 0, 3169, 2377, 37, 317, 9511, 29, 151, 67, 11, 61, 31, 4759, 19, 0,
    9521, 0, 89, 2381, 127, 11, 7, 397, 13, 953, 353, 2383, 9533, 7, 5, 149,
    11, 19, 9539, 53, 29, 13, 3181, 1193, 5, 37, 9547, 11, 1061, 191, 9551, 199,
    41, 281, 0, 2389, 19, 59, 79, 239, 3187, 683, 73, 797, 5, 4783, 1063, 0,
    7, 0, 17, 2393, 3191, 4787, 383, 19, 61, 4789, 31, 479, 13, 1597, 7, 599,
    71, 4793, 9587, 47, 43, 5, 139, 11, 53, 13, 19, 2399, 7, 4799, 29, 0]

private theorem interval10 {n : ℕ} (hr : n ∈ residual) (lo : 9473 ≤ n) (hi : n < 9601) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 9473 witnesses10 = true := by decide +kernel
  have hs : primeRowsRetained 9473 witnesses10 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses11 : List ℕ := [
    9601, 4801, 11, 0, 17, 1601, 13, 1201, 3203, 0, 1373, 89, 9613, 19, 641, 601,
    59, 229, 9619, 13, 1069, 17, 9623, 401, 7, 4813, 3209, 29, 9629, 107, 9631, 43,
    0, 4817, 41, 73, 23, 61, 7, 241, 311, 1607, 9643, 2411, 5, 53, 11, 67,
    9649, 193, 3217, 19, 197, 1609, 1931, 17, 29, 11, 13, 0, 9661, 4831, 3221, 151,
    5, 179, 7, 2417, 11, 5, 19, 0, 17, 7, 43, 41, 9677, 1613, 9679, 0,
    7, 47, 23, 269, 5, 29, 3229, 173, 9689, 17, 881, 2423, 359, 37, 5, 101,
    9697, 13, 53, 97, 89, 0, 31, 1213, 647, 23, 17, 809, 19, 971, 13, 607,
    11, 1619, 5, 347, 41, 43, 9719, 0, 9721, 4861, 463, 13, 389, 1621, 71, 19]

private theorem interval11 {n : ℕ} (hr : n ∈ residual) (lo : 9601 ≤ n) (hi : n < 9729) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 9601 witnesses11 = true := by decide +kernel
  have hs : primeRowsRetained 9601 witnesses11 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses12 : List ℕ := [
    47, 7, 37, 811, 9733, 31, 59, 1217, 7, 541, 9739, 5, 17, 4871, 9743, 29,
    5, 11, 0, 2437, 9749, 13, 199, 23, 3251, 4877, 1951, 271, 11, 17, 3253, 61,
    43, 1627, 13, 2441, 0, 257, 9767, 37, 9769, 5, 3257, 7, 29, 181, 17, 13,
    3259, 4889, 11, 163, 9781, 67, 1087, 1223, 5, 7, 9787, 2447, 13, 89, 9791, 0,
    7, 59, 5, 31, 97, 23, 41, 0, 0, 29, 9803, 43, 37, 4903, 467, 613,
    17, 109, 9811, 223, 3271, 701, 151, 409, 9817, 4909, 1091, 491, 7, 1637, 11, 307,
    131, 0, 31, 0, 9829, 983, 29, 1229, 9833, 149, 281, 2459, 1093, 4919, 9839, 41,
    13, 7, 193, 23, 11, 547, 43, 1231, 67, 197, 9851, 821, 59, 13, 73, 0]

private theorem interval12 {n : ℕ} (hr : n ∈ residual) (lo : 9729 ≤ n) (hi : n < 9857) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 9729 witnesses12 = true := by decide +kernel
  have hs : primeRowsRetained 9729 witnesses12 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses13 : List ℕ := [
    9857, 31, 9859, 29, 19, 4931, 7, 137, 5, 4933, 13, 2467, 71, 47, 9871, 617,
    1097, 4937, 79, 823, 7, 11, 37, 0, 41, 61, 9883, 7, 5, 4943, 9887, 103,
    11, 23, 7, 2473, 13, 17, 5, 1237, 3299, 101, 19, 0, 9901, 4951, 3301, 619,
    283, 13, 9907, 2477, 367, 991, 11, 59, 23, 4957, 661, 37, 47, 29, 7, 0,
    3307, 41, 9923, 827, 397, 7, 1103, 17, 9929, 331, 9931, 13, 43, 4967, 5, 0,
    19, 4969, 3313, 71, 9941, 1657, 61, 113, 13, 4973, 29, 829, 9949, 199, 31, 311,
    37, 79, 11, 19, 3319, 13, 23, 83, 7, 17, 41, 47, 5, 11, 9967, 89,
    3323, 5, 59, 277, 9973, 4987, 19, 29, 11, 1663, 17, 499, 1109, 7, 67, 0]

private theorem interval13 {n : ℕ} (hr : n ∈ residual) (lo : 9857 ≤ n) (hi : n < 9985) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 9857 witnesses13 = true := by decide +kernel
  have hs : primeRowsRetained 9857 witnesses13 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses14 : List ℕ := [
    5, 4993, 3329, 11, 7, 37, 97, 1249, 3331, 19, 5, 17, 13, 4999, 11, 0,
    73, 1667, 1429, 41, 23, 5003, 10007, 139, 10009, 11, 47, 2503, 17, 1669, 5, 313,
    53, 5009, 43, 167, 11, 5011, 13, 179, 401, 557, 37, 23, 3343, 17, 7, 19,
    79, 29, 5, 13, 10037, 239, 10039, 251, 3347, 5021, 83, 31, 41, 5023, 17, 157,
    13, 67, 19, 359, 1117, 457, 2011, 419, 89, 47, 7, 503, 10061, 13, 29, 17,
    11, 7, 10067, 839, 10069, 19, 373, 1259, 7, 73, 13, 11, 3359, 5039, 10079, 0,
    17, 0, 3361, 2521, 5, 0, 7, 13, 19, 5, 10091, 0, 10093, 103, 5, 631,
    23, 0, 10099, 101, 13, 5051, 10103, 421, 43, 31, 1123, 0, 11, 337, 10111, 79]

private theorem interval14 {n : ℕ} (hr : n ∈ residual) (lo : 9985 ≤ n) (hi : n < 10113) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 9985 witnesses14 = true := by decide +kernel
  have hs : primeRowsRetained 9985 witnesses14 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses15 : List ℕ := [
    3371, 13, 5, 281, 67, 5059, 3373, 23, 349, 7, 53, 2531, 0, 61, 13, 211,
    7, 1013, 11, 149, 10133, 563, 5, 181, 31, 37, 10139, 0, 10141, 11, 23, 317,
    5, 89, 73, 43, 17, 0, 10151, 47, 11, 5077, 677, 2539, 7, 1693, 10159, 127,
    1129, 5081, 10163, 0, 5, 17, 3389, 31, 10169, 113, 7, 2543, 3391, 5087, 37, 53,
    10177, 7, 0, 509, 10181, 1697, 17, 67, 97, 463, 61, 283, 23, 5, 43, 0,
    10193, 1699, 5, 2549, 103, 5099, 31, 0, 0, 5101, 19, 2551, 157, 0, 59, 0,
    83, 1021, 10211, 23, 7, 5107, 227, 1277, 17, 131, 11, 73, 3407, 19, 10223, 0,
    409, 5113, 7, 2557, 53, 31, 13, 1279, 379, 43, 5, 853, 29, 5119, 3413, 0]

private theorem interval15 {n : ℕ} (hr : n ∈ residual) (lo : 10113 ≤ n) (hi : n < 10241) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 10113 witnesses15 = true := by decide +kernel
  have hs : primeRowsRetained 10113 witnesses15 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

theorem prime_residual_block_0 {n : ℕ} (hr : n ∈ residual) (lo : 8193 ≤ n) (hi : n < 10241) :
    n ∈ primeResidualOrders := by
  by_cases h0 : n < 8321
  · exact interval0 hr (by omega) h0
  by_cases h1 : n < 8449
  · exact interval1 hr (by omega) h1
  by_cases h2 : n < 8577
  · exact interval2 hr (by omega) h2
  by_cases h3 : n < 8705
  · exact interval3 hr (by omega) h3
  by_cases h4 : n < 8833
  · exact interval4 hr (by omega) h4
  by_cases h5 : n < 8961
  · exact interval5 hr (by omega) h5
  by_cases h6 : n < 9089
  · exact interval6 hr (by omega) h6
  by_cases h7 : n < 9217
  · exact interval7 hr (by omega) h7
  by_cases h8 : n < 9345
  · exact interval8 hr (by omega) h8
  by_cases h9 : n < 9473
  · exact interval9 hr (by omega) h9
  by_cases h10 : n < 9601
  · exact interval10 hr (by omega) h10
  by_cases h11 : n < 9729
  · exact interval11 hr (by omega) h11
  by_cases h12 : n < 9857
  · exact interval12 hr (by omega) h12
  by_cases h13 : n < 9985
  · exact interval13 hr (by omega) h13
  by_cases h14 : n < 10113
  · exact interval14 hr (by omega) h14
  exact interval15 hr (by omega) hi

end Erdos1160.SeedFourteen
