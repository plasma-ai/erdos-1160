module

public import Erdos1160.PrimeResidualCertificateBlock

@[expose] public section

open Finset

set_option maxRecDepth 8192

namespace Erdos1160.SeedThirteen

def primeResidualList : List ℕ := [
    4107, 4116, 4125, 4144, 4160, 4200, 4205, 4212, 4224, 4225, 4232, 4284,
    4290, 4312, 4320, 4332, 4335, 4350, 4352, 4356, 4368, 4374, 4389, 4394,
    4400, 4410, 4416, 4418, 4420, 4455, 4480, 4489, 4500, 4512, 4536, 4550,
    4560, 4563, 4590, 4608, 4620, 4624, 4680, 4704, 4725, 4732, 4752, 4760,
    4761, 4784, 4800, 4802, 4805, 4830, 4840, 4851, 4860, 4896, 4900, 4913,
    4914, 4928, 4950, 4960, 4968, 5000, 5040, 5041, 5043, 5046, 5054, 5070,
    5075, 5082, 5096, 5103, 5104, 5112, 5120, 5145, 5148, 5166, 5184, 5200,
    5202, 5220, 5236, 5250, 5265, 5280, 5290, 5292, 5313, 5320, 5324, 5329,
    5346, 5355, 5376, 5400, 5408, 5415, 5445, 5460, 5472, 5476, 5488, 5500,
    5508, 5520, 5544, 5547, 5550, 5577, 5590, 5600, 5616, 5618, 5625, 5632,
    5670, 5676, 5700, 5724, 5760, 5766, 5776, 5780, 5808, 5814, 5819, 5824,
    5832, 5852, 5880, 5887, 5915, 5928, 5929, 5940, 5950, 5952, 6000, 6006,
    6048, 6050, 6072, 6075, 6080, 6084, 6090, 6120, 6125, 6144, 6156, 6160,
    6174, 6188, 6240, 6241, 6250, 6272, 6300, 6318, 6320, 6336, 6348, 6358,
    6370, 6375, 6400, 6426, 6435, 6440, 6468, 6480, 6498, 6517, 6534, 6545,
    6552, 6561, 6591, 6600, 6615, 6624, 6627, 6655, 6656, 6664, 6669, 6720,
    6724, 6728, 6732, 6750, 6760, 6768, 6776, 6786, 6804, 6825, 6840, 6845,
    6859, 6860, 6864, 6888, 6889, 6900, 6912, 6930, 6936, 6944, 6960, 6962,
    6972, 7000, 7020, 7040, 7056, 7080, 7098, 7128, 7140, 7168, 7176, 7200,
    7203, 7220, 7225, 7260, 7280, 7290, 7296, 7315, 7344, 7350, 7371, 7392,
    7396, 7406, 7425, 7442, 7452, 7488, 7500, 7560, 7569, 7581, 7600, 7605,
    7623, 7644, 7650, 7656, 7680, 7688, 7700, 7722, 7728, 7744, 7750, 7776,
    7800, 7803, 7812, 7830, 7840, 7854, 7875, 7920, 7921, 7935, 7936, 7938,
    7956, 7980, 7986, 8000, 8008, 8010, 8019, 8050, 8064, 8092, 8100, 8112,
    8125, 8160, 8190]

def primeResidualOrders : Finset ℕ := ⟨primeResidualList, by decide +kernel⟩

theorem card_primeResidualOrders : primeResidualOrders.card = 291 := by rfl

private def witnesses0 : List ℕ :=
  [
    241, 683, 4099, 41, 1367, 293, 373, 19, 821, 2053, 0, 79, 587, 137, 4111, 257,
    457, 17, 823, 0, 179, 71, 1373, 103, 317, 229, 31, 1031, 0, 2063, 4127, 43,
    4129, 59, 17, 1033, 4133, 53, 827, 47, 197, 2069, 4139, 23, 101, 109, 1381, 0,
    829, 691, 29, 61, 461, 83, 593, 173, 4153, 67, 277, 1039, 4157, 11, 4159, 0,
    73, 2081, 181, 347, 5, 2083, 463, 521, 379, 139, 97, 149, 107, 2087, 167, 29,
    4177, 2089, 199, 11, 113, 41, 89, 523, 31, 23, 79, 349, 71, 419, 127, 131,
    599, 233, 839, 1049, 1399, 2099, 19, 0, 4201, 191, 467, 1051, 0, 701, 601, 263,
    61, 421, 4211, 0, 383, 43, 281, 31, 4217, 19, 4219, 211, 67, 2111, 103, 0]

private theorem interval0 {n : ℕ} (hr : n ∈ residual) (lo : 4097 ≤ n) (hi : n < 4225) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 4097 witnesses0 = true := by decide +kernel
  have hs : primeRowsRetained 4097 witnesses0 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses1 : List ℕ :=
  [
    0, 2113, 1409, 151, 4229, 47, 4231, 0, 83, 73, 7, 353, 223, 163, 157, 53,
    4241, 101, 4243, 1061, 283, 193, 137, 59, 607, 17, 109, 1063, 4253, 709, 37, 19,
    43, 2129, 4259, 71, 4261, 2131, 29, 41, 853, 79, 251, 97, 1423, 61, 4271, 89,
    4273, 2137, 19, 1069, 47, 31, 389, 107, 1427, 2141, 4283, 0, 857, 2143, 1429, 67,
    4289, 0, 613, 37, 53, 113, 859, 179, 4297, 307, 1433, 43, 23, 239, 331, 269,
    41, 2153, 73, 359, 139, 431, 479, 0, 227, 719, 863, 83, 1439, 127, 617, 0,
    149, 2161, 131, 47, 173, 103, 4327, 541, 37, 433, 71, 0, 619, 197, 0, 271,
    4337, 241, 4339, 31, 1447, 167, 101, 181, 79, 53, 23, 1087, 4349, 0, 229, 0]

private theorem interval1 {n : ℕ} (hr : n ∈ residual) (lo : 4225 ≤ n) (hi : n < 4353) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 4225 witnesses1 = true := by decide +kernel
  have hs : primeRowsRetained 4225 witnesses1 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses2 : List ℕ :=
  [
    1451, 311, 67, 0, 4357, 2179, 1453, 109, 89, 727, 4363, 1091, 97, 59, 397, 0,
    257, 23, 47, 1093, 4373, 0, 7, 547, 1459, 199, 151, 73, 337, 313, 487, 137,
    877, 43, 107, 1097, 0, 439, 4391, 61, 191, 0, 293, 157, 4397, 733, 83, 0,
    163, 71, 37, 367, 881, 2203, 113, 29, 4409, 0, 401, 1103, 1471, 2207, 883, 0,
    631, 0, 491, 0, 4421, 67, 4423, 79, 59, 2213, 233, 41, 103, 443, 211, 277,
    31, 739, 887, 1109, 29, 317, 193, 37, 4441, 2221, 1481, 101, 127, 13, 4447, 139,
    1483, 89, 4451, 53, 73, 131, 0, 557, 4457, 743, 13, 223, 1487, 97, 4463, 31,
    19, 29, 1489, 1117, 109, 149, 263, 43, 71, 2237, 179, 373, 37, 2239, 1493, 0]

private theorem interval2 {n : ℕ} (hr : n ∈ residual) (lo : 4353 ≤ n) (hi : n < 4481) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 4353 witnesses2 = true := by decide +kernel
  have hs : primeRowsRetained 4353 witnesses2 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses3 : List ℕ :=
  [
    4481, 83, 4483, 59, 23, 2243, 641, 17, 0, 449, 499, 1123, 4493, 107, 31, 281,
    1499, 173, 409, 0, 643, 2251, 79, 563, 53, 751, 4507, 23, 167, 41, 347, 0,
    4513, 61, 43, 1129, 4517, 251, 4519, 113, 137, 19, 4523, 29, 181, 73, 503, 283,
    647, 151, 197, 103, 1511, 2267, 907, 0, 349, 2269, 89, 227, 239, 757, 59, 71,
    101, 2273, 4547, 379, 4549, 0, 41, 569, 157, 23, 911, 17, 31, 53, 97, 0,
    4561, 2281, 0, 163, 83, 761, 4567, 571, 1523, 457, 653, 127, 269, 2287, 61, 11,
    199, 109, 241, 229, 509, 79, 4583, 191, 131, 2293, 139, 37, 353, 0, 4591, 41,
    1531, 2297, 919, 383, 4597, 19, 73, 23, 107, 59, 4603, 1151, 307, 47, 271, 0]

private theorem interval3 {n : ℕ} (hr : n ∈ residual) (lo : 4481 ≤ n) (hi : n < 4609) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 4481 witnesses3 = true := by decide +kernel
  have hs : primeRowsRetained 4481 witnesses3 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses4 : List ℕ :=
  [
    419, 461, 53, 1153, 659, 769, 71, 577, 19, 2309, 149, 0, 4621, 2311, 67, 0,
    37, 257, 661, 89, 1543, 463, 421, 193, 113, 331, 103, 61, 4637, 773, 4639, 29,
    13, 211, 4643, 43, 929, 101, 1549, 83, 4649, 31, 4651, 1163, 47, 179, 19, 97,
    4657, 137, 1553, 233, 79, 37, 4663, 53, 311, 2333, 359, 389, 29, 467, 173, 73,
    4673, 41, 17, 167, 1559, 2339, 4679, 0, 151, 2341, 223, 1171, 937, 71, 109, 293,
    521, 67, 4691, 23, 13, 2347, 313, 587, 61, 29, 127, 47, 1567, 2351, 4703, 0,
    941, 181, 523, 107, 277, 157, 673, 31, 1571, 2357, 41, 131, 89, 337, 13, 59,
    4721, 787, 4723, 1181, 0, 139, 163, 197, 4729, 43, 83, 0, 4733, 263, 947, 37]

private theorem interval4 {n : ℕ} (hr : n ∈ residual) (lo : 4609 ≤ n) (hi : n < 4737) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 4609 witnesses4 = true := by decide +kernel
  have hs : primeRowsRetained 4609 witnesses4 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses5 : List ℕ :=
  [
    1579, 103, 677, 79, 431, 2371, 31, 593, 73, 113, 101, 1187, 1583, 19, 4751, 0,
    97, 2377, 317, 41, 71, 61, 4759, 0, 0, 2381, 433, 397, 953, 2383, 227, 149,
    251, 53, 367, 1193, 43, 31, 191, 199, 281, 2389, 59, 239, 683, 797, 4783, 0,
    29, 2393, 4787, 19, 4789, 479, 1597, 599, 4793, 47, 137, 109, 41, 2399, 4799, 0,
    4801, 0, 1601, 1201, 0, 89, 23, 601, 229, 37, 283, 401, 4813, 83, 107, 43,
    4817, 73, 79, 241, 1607, 2411, 53, 67, 193, 127, 1609, 71, 439, 0, 4831, 151,
    179, 2417, 967, 13, 691, 59, 1613, 0, 103, 269, 167, 173, 19, 2423, 131, 101,
    373, 97, 0, 1213, 211, 809, 971, 607, 1619, 347, 113, 0, 4861, 17, 1621, 19]

private theorem interval5 {n : ℕ} (hr : n ∈ residual) (lo : 4737 ≤ n) (hi : n < 4865) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 4737 witnesses5 = true := by decide +kernel
  have hs : primeRowsRetained 4737 witnesses5 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses6 : List ℕ :=
  [
    139, 811, 157, 1217, 541, 487, 4871, 29, 443, 2437, 13, 53, 4877, 271, 41, 61,
    1627, 2441, 257, 37, 977, 349, 181, 47, 4889, 163, 73, 1223, 233, 2447, 89, 0,
    83, 79, 71, 0, 29, 43, 4903, 613, 109, 223, 701, 409, 4909, 491, 1637, 307,
    0, 0, 983, 1229, 149, 2459, 4919, 41, 37, 107, 547, 1231, 197, 821, 379, 0,
    53, 29, 4931, 137, 4933, 2467, 47, 617, 4937, 823, 449, 13, 61, 353, 4943, 103,
    43, 2473, 97, 1237, 101, 0, 4951, 619, 127, 2477, 991, 59, 4957, 67, 29, 0,
    41, 827, 709, 73, 331, 191, 4967, 0, 4969, 71, 1657, 113, 4973, 829, 199, 311,
    79, 131, 383, 83, 293, 53, 151, 89, 997, 277, 4987, 43, 1663, 499, 31, 13]

private theorem interval6 {n : ℕ} (hr : n ∈ residual) (lo : 4865 ≤ n) (hi : n < 4993) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 4865 witnesses6 = true := by decide +kernel
  have hs : primeRowsRetained 4865 witnesses6 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses7 : List ℕ :=
  [
    4993, 227, 37, 1249, 263, 17, 4999, 0, 1667, 61, 5003, 139, 13, 2503, 1669, 313,
    5009, 167, 5011, 179, 557, 109, 59, 19, 173, 193, 239, 251, 5021, 31, 5023, 157,
    67, 359, 457, 419, 107, 503, 43, 37, 719, 839, 53, 1259, 73, 229, 5039, 0,
    0, 2521, 0, 97, 1009, 0, 103, 631, 17, 101, 5051, 421, 163, 0, 337, 79,
    389, 281, 5059, 23, 241, 2531, 83, 211, 1013, 149, 563, 181, 137, 0, 461, 317,
    89, 59, 0, 47, 5077, 2539, 1693, 127, 5081, 0, 23, 31, 113, 2543, 5087, 53,
    727, 509, 1697, 67, 463, 283, 1019, 0, 1699, 2549, 5099, 17, 5101, 2551, 0, 0,
    1021, 37, 5107, 1277, 131, 73, 269, 0, 5113, 2557, 31, 1279, 43, 853, 5119, 0]

private theorem interval7 {n : ℕ} (hr : n ∈ residual) (lo : 4993 ≤ n) (hi : n < 5121) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 4993 witnesses7 = true := by decide +kernel
  have hs : primeRowsRetained 4993 witnesses7 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses8 : List ℕ :=
  [
    569, 197, 109, 61, 41, 233, 1709, 641, 223, 19, 733, 1283, 59, 151, 79, 107,
    467, 367, 571, 257, 97, 857, 139, 643, 0, 83, 5147, 0, 271, 103, 101, 23,
    5153, 859, 1031, 1289, 191, 2579, 67, 43, 397, 89, 1721, 1291, 1033, 0, 5167, 19,
    1723, 47, 5171, 431, 739, 199, 23, 647, 167, 863, 5179, 37, 157, 2591, 73, 0,
    61, 2593, 13, 1297, 5189, 173, 179, 59, 577, 53, 1039, 433, 5197, 113, 1733, 0,
    743, 0, 43, 1301, 347, 137, 127, 31, 5209, 521, 193, 1303, 401, 79, 149, 163,
    47, 2609, 307, 0, 227, 373, 1741, 653, 19, 67, 5227, 1307, 83, 523, 5231, 109,
    5233, 2617, 349, 0, 5237, 97, 31, 131, 1747, 2621, 107, 23, 1049, 61, 53, 41]

private theorem interval8 {n : ℕ} (hr : n ∈ residual) (lo : 5121 ≤ n) (hi : n < 5249) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 5121 witnesses8 = true := by decide +kernel
  have hs : primeRowsRetained 5121 witnesses8 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses9 : List ℕ :=
  [
    181, 0, 89, 101, 103, 71, 1051, 73, 751, 239, 1753, 263, 5261, 877, 277, 47,
    0, 2633, 229, 439, 479, 31, 251, 659, 5273, 293, 211, 1319, 1759, 29, 5279, 0,
    5281, 139, 587, 1321, 151, 881, 311, 661, 43, 0, 37, 0, 79, 2647, 353, 331,
    5297, 883, 757, 53, 31, 241, 5303, 13, 1061, 379, 61, 1327, 5309, 59, 113, 83,
    0, 2657, 1063, 443, 409, 2659, 197, 0, 313, 887, 5323, 0, 71, 2663, 761, 37,
    0, 41, 1777, 43, 5333, 127, 97, 29, 593, 157, 281, 89, 109, 2671, 137, 167,
    1069, 0, 5347, 191, 1783, 107, 5351, 223, 101, 2677, 0, 103, 487, 47, 233, 67,
    1787, 383, 173, 149, 37, 2683, 1789, 61, 59, 179, 131, 79, 199, 2687, 43, 0]

private theorem interval9 {n : ℕ} (hr : n ∈ residual) (lo : 5249 ≤ n) (hi : n < 5377) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 5249 witnesses9 = true := by decide +kernel
  have hs : primeRowsRetained 5249 witnesses9 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses10 : List ℕ :=
  [
    283, 2689, 163, 269, 5381, 23, 769, 673, 359, 2693, 5387, 449, 317, 11, 599, 337,
    5393, 31, 83, 71, 257, 2699, 5399, 0, 491, 37, 1801, 193, 47, 53, 5407, 0,
    601, 541, 773, 41, 5413, 2707, 0, 677, 5417, 43, 5419, 271, 139, 2711, 29, 113,
    31, 2713, 67, 59, 89, 181, 5431, 97, 1811, 11, 1087, 151, 5437, 2719, 37, 17,
    5441, 907, 5443, 1361, 0, 389, 419, 227, 5449, 109, 79, 47, 41, 101, 1091, 31,
    107, 2729, 103, 0, 127, 2731, 607, 683, 1093, 911, 71, 1367, 1823, 547, 5471, 0,
    421, 23, 73, 0, 5477, 83, 5479, 137, 29, 2741, 5483, 457, 1097, 211, 59, 0,
    499, 61, 19, 1373, 1831, 67, 157, 229, 239, 2749, 47, 0, 5501, 131, 5503, 43]

private theorem interval10 {n : ℕ} (hr : n ∈ residual) (lo : 5377 ≤ n) (hi : n < 5505) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 5377 witnesses10 = true := by decide +kernel
  have hs : primeRowsRetained 5377 witnesses10 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses11 : List ℕ :=
  [
    367, 2753, 5507, 0, 787, 29, 167, 53, 149, 919, 1103, 197, 613, 89, 5519, 0,
    5521, 251, 263, 1381, 17, 307, 5527, 691, 97, 79, 5531, 461, 503, 2767, 41, 173,
    113, 71, 191, 277, 1847, 163, 241, 0, 1109, 59, 0, 73, 179, 0, 61, 347,
    617, 2777, 101, 463, 5557, 397, 109, 139, 83, 103, 5563, 107, 53, 23, 293, 29,
    5569, 557, 619, 199, 5573, 929, 223, 41, 0, 2789, 797, 31, 5581, 2791, 1861, 349,
    1117, 19, 151, 127, 23, 0, 5591, 233, 47, 2797, 373, 1399, 193, 311, 509, 0,
    1867, 2801, 431, 467, 59, 2803, 89, 701, 79, 17, 181, 61, 1871, 401, 1123, 0,
    137, 0, 1873, 281, 73, 937, 5623, 19, 0, 97, 331, 67, 433, 563, 1877, 0]

private theorem interval11 {n : ℕ} (hr : n ∈ residual) (lo : 5505 ≤ n) (hi : n < 5633) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 5505 witnesses11 = true := by decide +kernel
  have hs : primeRowsRetained 5505 witnesses11 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses12 : List ℕ :=
  [
    131, 313, 23, 1409, 1879, 2819, 5639, 47, 5641, 31, 19, 83, 1129, 941, 5647, 353,
    269, 113, 5651, 157, 5653, 257, 29, 101, 5657, 41, 5659, 283, 37, 149, 809, 59,
    103, 2833, 1889, 109, 5669, 0, 107, 709, 61, 2837, 227, 0, 811, 167, 631, 71,
    23, 947, 5683, 29, 379, 2843, 47, 79, 5689, 569, 271, 1423, 5693, 73, 67, 89,
    211, 37, 139, 0, 5701, 2851, 1901, 31, 163, 317, 439, 1427, 173, 571, 5711, 17,
    197, 2857, 127, 1429, 5717, 953, 43, 11, 1907, 2861, 97, 0, 229, 409, 83, 179,
    337, 191, 521, 1433, 13, 61, 37, 239, 5737, 151, 1913, 41, 5741, 29, 5743, 359,
    383, 17, 821, 479, 5749, 23, 71, 719, 523, 137, 1151, 1439, 101, 2879, 443, 0]

private theorem interval12 {n : ℕ} (hr : n ∈ residual) (lo : 5633 ≤ n) (hi : n < 5761) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 5633 witnesses12 = true := by decide +kernel
  have hs : primeRowsRetained 5633 witnesses12 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses13 : List ℕ :=
  [
    823, 67, 113, 131, 1153, 0, 79, 103, 641, 577, 199, 37, 251, 2887, 11, 0,
    109, 107, 5779, 0, 47, 59, 5783, 241, 89, 263, 643, 1447, 827, 193, 5791, 181,
    1931, 2897, 61, 23, 11, 223, 1933, 29, 5801, 967, 829, 1451, 43, 2903, 5807, 0,
    157, 83, 149, 1453, 5813, 0, 1163, 727, 277, 2909, 0, 97, 5821, 71, 647, 0,
    233, 971, 5827, 47, 67, 53, 17, 0, 307, 2917, 389, 1459, 449, 139, 5839, 73,
    59, 127, 5843, 487, 167, 79, 1949, 43, 5849, 13, 5851, 0, 1951, 2927, 1171, 61,
    5857, 101, 7, 293, 5861, 977, 41, 733, 23, 419, 5867, 163, 5869, 587, 103, 367,
    839, 89, 47, 113, 653, 2939, 5879, 0, 5881, 173, 53, 1471, 107, 109, 0, 23]

private theorem interval13 {n : ℕ} (hr : n ∈ residual) (lo : 5761 ≤ n) (hi : n < 5889) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 5761 witnesses13 = true := by decide +kernel
  have hs : primeRowsRetained 5761 witnesses13 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses14 : List ℕ :=
  [
    151, 31, 137, 491, 83, 421, 131, 67, 5897, 983, 347, 59, 281, 227, 5903, 41,
    1181, 2953, 179, 211, 311, 197, 257, 739, 73, 2957, 0, 17, 97, 269, 1973, 37,
    191, 47, 5923, 1481, 79, 2963, 5927, 0, 0, 593, 659, 1483, 349, 43, 1187, 53,
    1979, 2969, 5939, 0, 457, 2971, 283, 743, 41, 991, 313, 1487, 661, 0, 541, 0,
    5953, 229, 397, 1489, 37, 331, 101, 149, 1987, 271, 89, 71, 1193, 157, 17, 373,
    127, 199, 853, 1493, 181, 103, 239, 83, 139, 61, 1993, 23, 5981, 997, 193, 17,
    19, 73, 5987, 499, 113, 599, 1997, 107, 461, 37, 109, 1499, 1999, 2999, 857, 0,
    353, 3001, 29, 79, 1201, 0, 6007, 751, 2003, 601, 6011, 167, 859, 97, 401, 47]

private theorem interval14 {n : ℕ} (hr : n ∈ residual) (lo : 5889 ≤ n) (hi : n < 6017) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 5889 witnesses14 = true := by decide +kernel
  have hs : primeRowsRetained 5889 witnesses14 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses15 : List ℕ :=
  [
    547, 59, 463, 43, 223, 3011, 317, 251, 241, 131, 41, 137, 6029, 67, 163, 29,
    2011, 431, 71, 503, 6037, 3019, 61, 151, 863, 53, 6043, 1511, 31, 3023, 6047, 0,
    263, 0, 2017, 89, 6053, 1009, 173, 757, 673, 233, 83, 101, 29, 433, 47, 379,
    1213, 337, 6067, 41, 7, 607, 467, 0, 6073, 3037, 0, 31, 103, 1013, 6079, 0,
    2027, 3041, 79, 0, 1217, 179, 2029, 761, 6089, 0, 6091, 1523, 677, 277, 53, 127,
    67, 3049, 107, 61, 6101, 113, 359, 109, 37, 71, 197, 509, 149, 47, 97, 191,
    6113, 1019, 1223, 139, 2039, 23, 211, 0, 6121, 3061, 157, 1531, 0, 1021, 557, 383,
    227, 613, 6131, 73, 6133, 3067, 409, 59, 17, 31, 877, 307, 89, 83, 6143, 0]

private theorem interval15 {n : ℕ} (hr : n ∈ residual) (lo : 6017 ≤ n) (hi : n < 6145) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 6017 witnesses15 = true := by decide +kernel
  have hs : primeRowsRetained 6017 witnesses15 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses16 : List ℕ :=
  [
    1229, 439, 683, 53, 43, 41, 6151, 769, 293, 181, 1231, 0, 131, 3079, 2053, 0,
    101, 79, 6163, 67, 137, 3083, 881, 257, 199, 617, 17, 1543, 6173, 0, 19, 193,
    71, 3089, 167, 103, 883, 281, 229, 773, 1237, 1031, 269, 0, 2063, 619, 151, 43,
    563, 163, 59, 1549, 6197, 1033, 6199, 31, 53, 443, 6203, 47, 73, 107, 2069, 97,
    887, 23, 6211, 1553, 109, 239, 113, 37, 6217, 3109, 691, 311, 6221, 61, 127, 389,
    83, 283, 479, 173, 6229, 89, 67, 41, 271, 1039, 43, 1559, 11, 3119, 367, 0,
    0, 3121, 2081, 223, 1249, 347, 6247, 71, 2083, 0, 47, 521, 37, 59, 139, 23,
    6257, 149, 569, 313, 2087, 101, 6263, 29, 179, 241, 2089, 1567, 6269, 19, 6271, 0]

private theorem interval16 {n : ℕ} (hr : n ∈ residual) (lo : 6145 ≤ n) (hi : n < 6273) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 6145 witnesses16 = true := by decide +kernel
  have hs : primeRowsRetained 6145 witnesses16 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses17 : List ℕ :=
  [
    41, 3137, 251, 523, 6277, 73, 23, 157, 571, 349, 103, 1571, 419, 449, 6287, 131,
    331, 37, 233, 13, 31, 1049, 1259, 787, 2099, 67, 6299, 0, 6301, 137, 191, 197,
    97, 1051, 53, 83, 701, 631, 6311, 263, 107, 41, 421, 1579, 6317, 0, 89, 0,
    43, 109, 6323, 31, 23, 3163, 37, 113, 6329, 211, 487, 1583, 2111, 3167, 181, 0,
    6337, 3169, 2113, 317, 373, 151, 6343, 61, 47, 167, 577, 0, 907, 127, 73, 397,
    6353, 353, 41, 227, 163, 0, 6359, 53, 6361, 3181, 101, 43, 67, 1061, 6367, 199,
    193, 0, 277, 59, 6373, 3187, 0, 797, 911, 1063, 6379, 29, 709, 3191, 491, 19,
    1277, 103, 2129, 1597, 6389, 71, 83, 47, 2131, 139, 1279, 41, 6397, 457, 79, 0]

private theorem interval17 {n : ℕ} (hr : n ∈ residual) (lo : 6273 ≤ n) (hi : n < 6401) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 6273 witnesses17 = true := by decide +kernel
  have hs : primeRowsRetained 6273 witnesses17 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses18 : List ℕ :=
  [
    173, 97, 337, 1601, 61, 3203, 149, 89, 29, 641, 2137, 229, 53, 1069, 1283, 401,
    31, 3209, 131, 107, 6421, 19, 2141, 73, 257, 0, 6427, 1607, 2143, 643, 109, 67,
    919, 3217, 0, 1609, 157, 37, 137, 0, 113, 3221, 379, 179, 1289, 293, 307, 31,
    6449, 43, 6451, 1613, 239, 461, 1291, 269, 587, 3229, 2153, 17, 71, 359, 281, 101,
    431, 61, 223, 0, 6469, 647, 719, 809, 6473, 83, 37, 1619, 127, 79, 31, 0,
    6481, 463, 2161, 1621, 1297, 47, 499, 811, 103, 59, 6491, 541, 151, 191, 433, 29,
    89, 0, 97, 13, 197, 3251, 929, 271, 1301, 3253, 241, 1627, 283, 31, 383, 37,
    167, 3257, 1303, 181, 0, 3259, 53, 163, 6521, 1087, 593, 233, 29, 251, 107, 17]

private theorem interval18 {n : ℕ} (hr : n ∈ residual) (lo : 6401 ≤ n) (hi : n < 6529) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 6401 witnesses18 = true := by decide +kernel
  have hs : primeRowsRetained 6401 witnesses18 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses19 : List ℕ :=
  [
    6529, 653, 311, 71, 139, 0, 1307, 43, 2179, 467, 503, 109, 211, 3271, 727, 409,
    0, 1091, 6547, 1637, 59, 131, 6551, 0, 6553, 113, 23, 149, 83, 1093, 937, 41,
    0, 193, 6563, 547, 101, 67, 199, 821, 6569, 73, 6571, 53, 313, 173, 263, 137,
    6577, 23, 43, 47, 6581, 1097, 227, 823, 439, 89, 941, 61, 599, 659, 0, 103,
    347, 157, 1319, 97, 733, 3299, 6599, 0, 41, 3301, 71, 127, 1321, 367, 6607, 59,
    2203, 661, 601, 29, 389, 3307, 0, 827, 509, 1103, 6619, 331, 2207, 43, 179, 0,
    53, 3313, 0, 1657, 947, 17, 349, 829, 67, 107, 1327, 79, 6637, 3319, 2213, 83,
    229, 41, 73, 151, 443, 3323, 23, 277, 109, 19, 739, 1663, 6653, 1109, 0, 0]

private theorem interval19 {n : ℕ} (hr : n ∈ residual) (lo : 6529 ≤ n) (hi : n < 6657) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 6529 witnesses19 = true := by decide +kernel
  have hs : primeRowsRetained 6529 witnesses19 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses20 : List ℕ :=
  [
    317, 3329, 6659, 37, 6661, 3331, 2221, 0, 43, 101, 113, 1667, 0, 29, 953, 139,
    6673, 71, 89, 1669, 607, 53, 6679, 167, 131, 257, 163, 557, 191, 3343, 743, 19,
    6689, 223, 6691, 239, 97, 3347, 103, 31, 181, 197, 29, 67, 6701, 1117, 6703, 419,
    149, 479, 353, 43, 6709, 61, 2237, 839, 137, 373, 79, 73, 2239, 3359, 6719, 0,
    47, 3361, 83, 0, 269, 59, 7, 0, 2243, 673, 127, 0, 6733, 37, 449, 421,
    6737, 1123, 293, 337, 107, 3371, 613, 281, 71, 3373, 173, 241, 397, 0, 157, 211,
    2251, 307, 193, 563, 233, 109, 751, 0, 6761, 23, 6763, 89, 11, 199, 101, 0,
    967, 677, 61, 1693, 521, 1129, 271, 0, 251, 3389, 6779, 113, 6781, 3391, 19, 53]

private theorem interval20 {n : ℕ} (hr : n ∈ residual) (lo : 6657 ≤ n) (hi : n < 6785) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 6657 witnesses20 = true := by decide +kernel
  have hs : primeRowsRetained 6657 witnesses20 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses21 : List ℕ :=
  [
    59, 0, 617, 1697, 73, 97, 6791, 283, 6793, 79, 151, 1699, 971, 103, 523, 17,
    2267, 179, 6803, 0, 1361, 83, 2269, 37, 619, 227, 139, 131, 757, 3407, 47, 71,
    401, 487, 2273, 31, 359, 379, 6823, 853, 0, 3413, 6827, 569, 6829, 683, 23, 61,
    6833, 67, 1367, 1709, 53, 263, 977, 0, 6841, 311, 2281, 59, 0, 163, 167, 107,
    761, 137, 31, 571, 89, 149, 457, 857, 6857, 127, 0, 0, 2287, 73, 6863, 0,
    1373, 3433, 109, 101, 6869, 229, 6871, 859, 79, 491, 11, 191, 13, 181, 2293, 43,
    983, 31, 6883, 1721, 17, 313, 97, 0, 0, 53, 2297, 1723, 113, 383, 197, 431,
    19, 3449, 6899, 0, 103, 29, 59, 863, 1381, 1151, 6907, 157, 47, 691, 6911, 0]

private theorem interval21 {n : ℕ} (hr : n ∈ residual) (lo : 6785 ≤ n) (hi : n < 6913) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 6785 witnesses21 = true := by decide +kernel
  have hs : primeRowsRetained 6785 witnesses21 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses22 : List ℕ :=
  [
    223, 3457, 461, 19, 6917, 1153, 37, 173, 769, 3461, 43, 577, 277, 3463, 2309, 433,
    41, 0, 239, 1733, 2311, 3467, 73, 0, 991, 3469, 257, 347, 631, 89, 131, 0,
    463, 151, 6947, 193, 6949, 139, 331, 79, 409, 61, 107, 47, 773, 71, 6959, 0,
    6961, 0, 211, 1741, 199, 43, 6967, 67, 101, 41, 6971, 0, 367, 317, 31, 109,
    6977, 1163, 997, 349, 179, 3491, 6983, 97, 127, 499, 137, 1747, 241, 233, 6991, 23,
    37, 269, 1399, 53, 6997, 3499, 2333, 0, 7001, 389, 149, 103, 467, 113, 13, 73,
    163, 701, 41, 1753, 7013, 167, 61, 877, 2339, 29, 7019, 0, 17, 3511, 2341, 439,
    281, 1171, 7027, 251, 71, 19, 89, 293, 541, 3517, 67, 1759, 227, 23, 7039, 0]

private theorem interval22 {n : ℕ} (hr : n ∈ residual) (lo : 6913 ≤ n) (hi : n < 7041) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 6913 witnesses22 = true := by decide +kernel
  have hs : primeRowsRetained 6913 witnesses22 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses23 : List ℕ :=
  [
    2347, 503, 7043, 587, 1409, 271, 29, 881, 53, 47, 641, 43, 2351, 3527, 83, 0,
    7057, 3529, 181, 353, 307, 107, 1009, 883, 157, 3533, 191, 31, 7069, 101, 2357, 13,
    643, 131, 283, 61, 337, 3539, 7079, 0, 97, 3541, 787, 23, 109, 1181, 373, 443,
    139, 709, 1013, 197, 173, 3547, 43, 887, 151, 0, 229, 71, 263, 67, 7103, 37,
    29, 19, 103, 1777, 7109, 79, 547, 127, 2371, 3557, 1423, 593, 647, 3559, 113, 89,
    7121, 1187, 419, 137, 19, 509, 7127, 0, 7129, 31, 2377, 1783, 1019, 41, 1427, 223,
    61, 83, 59, 0, 193, 3571, 2381, 47, 1429, 397, 1021, 1787, 2383, 13, 7151, 149,
    311, 73, 53, 1789, 421, 1193, 7159, 179, 31, 3581, 29, 199, 1433, 3583, 2389, 0]

private theorem interval23 {n : ℕ} (hr : n ∈ residual) (lo : 7041 ≤ n) (hi : n < 7169) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 7041 witnesses23 = true := by decide +kernel
  have hs : primeRowsRetained 7041 witnesses23 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses24 : List ℕ :=
  [
    107, 239, 101, 163, 797, 211, 41, 0, 7177, 97, 2393, 359, 167, 19, 653, 449,
    479, 3593, 7187, 599, 79, 719, 47, 31, 7193, 109, 1439, 257, 2399, 61, 313, 0,
    379, 277, 0, 1801, 131, 1201, 7207, 53, 89, 103, 7211, 601, 7213, 3607, 37, 41,
    1031, 401, 7219, 0, 83, 157, 233, 43, 0, 3613, 73, 139, 7229, 241, 1033, 113,
    2411, 3617, 1447, 67, 7237, 47, 127, 181, 557, 71, 7243, 1811, 23, 3623, 7247, 151,
    659, 29, 2417, 37, 7253, 31, 1451, 907, 59, 191, 61, 0, 137, 3631, 269, 227,
    1453, 173, 43, 79, 2423, 727, 661, 101, 1039, 3637, 97, 107, 383, 1213, 251, 0,
    809, 331, 7283, 607, 47, 3643, 347, 911, 197, 0, 317, 1823, 17, 521, 1459, 0]

private theorem interval24 {n : ℕ} (hr : n ∈ residual) (lo : 7169 ≤ n) (hi : n < 7297) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 7169 witnesses24 = true := by decide +kernel
  have hs : primeRowsRetained 7169 witnesses24 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses25 : List ℕ :=
  [
    7297, 89, 811, 73, 149, 1217, 109, 83, 487, 281, 7307, 29, 7309, 43, 2437, 457,
    103, 53, 0, 59, 271, 3659, 563, 61, 7321, 523, 2441, 1831, 293, 37, 431, 229,
    349, 733, 7331, 47, 7333, 193, 163, 131, 29, 1223, 179, 367, 2447, 3671, 1049, 0,
    113, 3673, 79, 167, 7349, 0, 7351, 919, 43, 3677, 1471, 613, 1051, 283, 223, 23,
    433, 409, 199, 263, 491, 127, 139, 307, 7369, 67, 0, 97, 101, 1229, 59, 461,
    2459, 31, 157, 41, 61, 3691, 107, 71, 211, 1231, 89, 1847, 821, 739, 389, 0,
    7393, 3697, 29, 0, 569, 137, 151, 37, 2467, 3701, 673, 617, 1481, 0, 823, 463,
    239, 13, 7411, 109, 353, 337, 1483, 103, 7417, 3709, 2473, 53, 181, 1237, 571, 29]

private theorem interval25 {n : ℕ} (hr : n ∈ residual) (lo : 7297 ≤ n) (hi : n < 7425) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 7297 witnesses25 = true := by decide +kernel
  have hs : primeRowsRetained 7297 witnesses25 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses26 : List ℕ :=
  [
    0, 79, 1061, 619, 19, 743, 2477, 929, 7433, 59, 1487, 11, 67, 3719, 173, 31,
    1063, 0, 827, 1861, 1489, 73, 677, 19, 191, 149, 7451, 0, 257, 3727, 71, 233,
    7457, 113, 7459, 373, 829, 41, 439, 311, 1493, 3733, 131, 1867, 97, 83, 241, 467,
    53, 101, 23, 89, 7477, 3739, 277, 17, 7481, 29, 1069, 1871, 499, 197, 7487, 0,
    7489, 107, 227, 1873, 127, 1249, 1499, 937, 17, 163, 7499, 0, 577, 31, 41, 67,
    79, 139, 7507, 1877, 2503, 751, 37, 313, 683, 13, 167, 1879, 7517, 179, 103, 47,
    109, 3761, 7523, 19, 43, 71, 193, 941, 7529, 251, 443, 269, 31, 3767, 137, 157,
    7537, 3769, 359, 29, 7541, 419, 397, 41, 503, 11, 7547, 37, 7549, 151, 839, 59]

private theorem interval26 {n : ℕ} (hr : n ∈ residual) (lo : 7425 ≤ n) (hi : n < 7553) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 7425 witnesses26 = true := by decide +kernel
  have hs : primeRowsRetained 7425 witnesses26 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses27 : List ℕ :=
  [
    83, 1259, 1511, 1889, 229, 3779, 7559, 0, 7561, 199, 2521, 31, 89, 97, 47, 11,
    0, 757, 113, 631, 7573, 541, 101, 947, 7577, 421, 53, 379, 0, 223, 7583, 79,
    41, 3793, 281, 271, 7589, 23, 7591, 73, 2531, 3797, 31, 211, 107, 131, 149, 0,
    691, 181, 7603, 1901, 0, 3803, 7607, 317, 1087, 761, 59, 173, 331, 47, 1523, 17,
    2539, 293, 401, 127, 7621, 103, 0, 953, 61, 41, 263, 1907, 2543, 109, 587, 53,
    449, 347, 509, 83, 1091, 67, 7639, 191, 283, 3821, 7643, 0, 139, 3823, 2549, 239,
    7649, 0, 1093, 1913, 2551, 89, 1531, 0, 31, 547, 37, 383, 163, 1277, 97, 479,
    73, 3833, 41, 71, 7669, 59, 2557, 137, 7673, 1279, 307, 101, 853, 349, 1097, 0]

private theorem interval27 {n : ℕ} (hr : n ∈ residual) (lo : 7553 ≤ n) (hi : n < 7681) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 7553 witnesses27 = true := by decide +kernel
  have hs : primeRowsRetained 7553 witnesses27 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses28 : List ℕ :=
  [
    7681, 167, 197, 113, 53, 61, 7687, 0, 233, 769, 7691, 641, 157, 3847, 19, 37,
    179, 1283, 7699, 0, 151, 3851, 7703, 107, 67, 3853, 367, 47, 593, 257, 701, 241,
    857, 29, 1543, 643, 7717, 227, 83, 193, 1103, 0, 7723, 1931, 103, 3863, 7727, 0,
    131, 773, 859, 1933, 37, 1289, 13, 967, 2579, 73, 109, 43, 7741, 79, 89, 0,
    1549, 1291, 127, 149, 41, 0, 337, 19, 7753, 3877, 47, 277, 7757, 431, 7759, 97,
    199, 3881, 1109, 647, 1553, 353, 863, 971, 457, 37, 409, 67, 2591, 23, 311, 0,
    101, 3889, 2593, 389, 251, 1297, 181, 139, 173, 229, 599, 59, 7789, 41, 53, 487,
    7793, 433, 1559, 1949, 113, 557, 709, 0, 269, 83, 0, 1951, 223, 1301, 211, 61]

private theorem interval28 {n : ℕ} (hr : n ∈ residual) (lo : 7681 ≤ n) (hi : n < 7809) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 7681 witnesses28 = true := by decide +kernel
  have hs : primeRowsRetained 7681 witnesses28 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses29 : List ℕ :=
  [
    137, 71, 107, 0, 601, 3907, 521, 977, 7817, 1303, 1117, 23, 79, 3911, 7823, 163,
    313, 43, 2609, 103, 7829, 0, 191, 89, 373, 3917, 1567, 653, 461, 3919, 67, 0,
    7841, 1307, 31, 53, 523, 3923, 59, 109, 167, 157, 2617, 151, 7853, 0, 1571, 491,
    97, 3929, 271, 131, 1123, 3931, 2621, 983, 13, 23, 7867, 281, 61, 787, 463, 41,
    7873, 127, 0, 179, 7877, 101, 7879, 197, 71, 563, 7883, 73, 83, 3943, 239, 29,
    23, 263, 607, 1973, 877, 3947, 1579, 47, 149, 359, 2633, 79, 7901, 439, 1129, 19,
    31, 67, 7907, 659, 719, 113, 293, 43, 193, 1319, 1583, 1979, 29, 107, 7919, 0,
    0, 233, 139, 283, 317, 1321, 7927, 991, 881, 61, 103, 661, 7933, 3967, 0, 0]

private theorem interval29 {n : ℕ} (hr : n ∈ residual) (lo : 7809 ≤ n) (hi : n < 7937) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 7809 witnesses29 = true := by decide +kernel
  have hs : primeRowsRetained 7809 witnesses29 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses30 : List ℕ :=
  [
    7937, 0, 467, 397, 2647, 11, 47, 331, 227, 137, 883, 1987, 7949, 53, 7951, 71,
    241, 97, 43, 0, 109, 173, 379, 199, 419, 1327, 7963, 181, 59, 569, 257, 83,
    613, 797, 2657, 1993, 67, 443, 29, 997, 2659, 3989, 101, 0, 347, 307, 887, 499,
    1597, 0, 163, 1997, 2663, 47, 131, 37, 7993, 571, 41, 1999, 727, 43, 421, 0,
    127, 4001, 151, 29, 1601, 4003, 157, 0, 8009, 0, 8011, 2003, 2671, 4007, 229, 167,
    8017, 211, 0, 401, 617, 191, 113, 59, 107, 4013, 349, 223, 37, 73, 2677, 251,
    277, 103, 1607, 41, 47, 4019, 8039, 67, 43, 4021, 383, 2011, 1609, 149, 619, 503,
    2683, 0, 97, 61, 8053, 4027, 179, 53, 1151, 79, 8059, 31, 2687, 139, 733, 0]

private theorem interval30 {n : ℕ} (hr : n ∈ residual) (lo : 7937 ≤ n) (hi : n < 8065) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 7937 witnesses30 = true := by decide +kernel
  have hs : primeRowsRetained 7937 witnesses30 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

private def witnesses31 : List ℕ :=
  [
    1613, 109, 2689, 2017, 8069, 269, 1153, 1009, 23, 367, 19, 673, 197, 577, 2693, 101,
    8081, 449, 137, 47, 11, 311, 8087, 337, 8089, 809, 31, 0, 8093, 71, 1619, 23,
    2699, 4049, 89, 0, 8101, 4051, 73, 1013, 1621, 193, 67, 2027, 53, 811, 8111, 0,
    61, 4057, 541, 2029, 8117, 41, 353, 29, 2707, 131, 8123, 677, 0, 239, 43, 127,
    739, 271, 173, 107, 2711, 83, 1627, 113, 103, 313, 2713, 37, 1163, 59, 479, 509,
    181, 4073, 8147, 97, 281, 163, 11, 1019, 263, 151, 233, 2039, 2719, 4079, 199, 0,
    8161, 53, 907, 157, 71, 1361, 8167, 1021, 389, 43, 8171, 227, 743, 67, 109, 73,
    37, 47, 8179, 409, 101, 4091, 167, 31, 1637, 4093, 2729, 89, 431, 0, 8191]

private theorem interval31 {n : ℕ} (hr : n ∈ residual) (lo : 8065 ≤ n) (hi : n < 8192) :
    n ∈ primeResidualOrders := by
  have hc : primeRowsCheck 8065 witnesses31 = true := by decide +kernel
  have hs : primeRowsRetained 8065 witnesses31 ⊆ primeResidualOrders := by decide +kernel
  exact hs (mem_primeRowsRetained_of_check hc hr lo hi)

theorem residual_subset_primeResidualOrders : residual ⊆ primeResidualOrders := by
  intro n hr
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp (residual_subset_upper hr)
  by_cases h0 : n < 4225
  · exact interval0 hr (by omega) h0
  by_cases h1 : n < 4353
  · exact interval1 hr (by omega) h1
  by_cases h2 : n < 4481
  · exact interval2 hr (by omega) h2
  by_cases h3 : n < 4609
  · exact interval3 hr (by omega) h3
  by_cases h4 : n < 4737
  · exact interval4 hr (by omega) h4
  by_cases h5 : n < 4865
  · exact interval5 hr (by omega) h5
  by_cases h6 : n < 4993
  · exact interval6 hr (by omega) h6
  by_cases h7 : n < 5121
  · exact interval7 hr (by omega) h7
  by_cases h8 : n < 5249
  · exact interval8 hr (by omega) h8
  by_cases h9 : n < 5377
  · exact interval9 hr (by omega) h9
  by_cases h10 : n < 5505
  · exact interval10 hr (by omega) h10
  by_cases h11 : n < 5633
  · exact interval11 hr (by omega) h11
  by_cases h12 : n < 5761
  · exact interval12 hr (by omega) h12
  by_cases h13 : n < 5889
  · exact interval13 hr (by omega) h13
  by_cases h14 : n < 6017
  · exact interval14 hr (by omega) h14
  by_cases h15 : n < 6145
  · exact interval15 hr (by omega) h15
  by_cases h16 : n < 6273
  · exact interval16 hr (by omega) h16
  by_cases h17 : n < 6401
  · exact interval17 hr (by omega) h17
  by_cases h18 : n < 6529
  · exact interval18 hr (by omega) h18
  by_cases h19 : n < 6657
  · exact interval19 hr (by omega) h19
  by_cases h20 : n < 6785
  · exact interval20 hr (by omega) h20
  by_cases h21 : n < 6913
  · exact interval21 hr (by omega) h21
  by_cases h22 : n < 7041
  · exact interval22 hr (by omega) h22
  by_cases h23 : n < 7169
  · exact interval23 hr (by omega) h23
  by_cases h24 : n < 7297
  · exact interval24 hr (by omega) h24
  by_cases h25 : n < 7425
  · exact interval25 hr (by omega) h25
  by_cases h26 : n < 7553
  · exact interval26 hr (by omega) h26
  by_cases h27 : n < 7681
  · exact interval27 hr (by omega) h27
  by_cases h28 : n < 7809
  · exact interval28 hr (by omega) h28
  by_cases h29 : n < 7937
  · exact interval29 hr (by omega) h29
  by_cases h30 : n < 8065
  · exact interval30 hr (by omega) h30
  exact interval31 hr (by omega) hu

end Erdos1160.SeedThirteen
