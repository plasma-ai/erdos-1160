module

public import Erdos1160.OrderEightEncoding
public import Erdos1160.TernaryDiagonalCertificate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Ternary plane actions of groups of order eight

The first three generator images determine an action. A finite certificate
checks the admissible triples against a chart of conjugacy representatives.
-/

@[expose] public section

namespace Erdos1160

/-- The generator labels in each order-eight multiplication table. -/
def orderEightGen (i : Fin 5) (j : Fin 3) : OrderEightParent i :=
  (![![1, 0, 0], ![1, 4, 0], ![1, 2, 4], ![1, 4, 0], ![1, 4, 0]] : Fin 5 → Fin 3 → Fin 8) i j

/-- The exponents in the ordered generator word for a table element. -/
def orderEightExp (i : Fin 5) (x : OrderEightParent i) (j : Fin 3) : ℕ :=
  if i = 0 then ![x.val, 0, 0] j
  else if i = 2 then ![x.val % 2, x.val / 2 % 2, x.val / 4] j
  else ![x.val % 4, x.val / 4, 0] j

/-- The representative word evaluates to the original table element. -/
theorem orderEight_gen_factorization : ∀ (i : Fin 5) (x : Fin 8),
    (x : OrderEightParent i) =
      orderEightGen i 2 ^ orderEightExp i x 2 *
        (orderEightGen i 1 ^ orderEightExp i x 1 * orderEightGen i 0 ^ orderEightExp i x 0) := by
  decide +kernel

/-- Repeated column composition. -/
def ternaryColumnsPow (a : TernaryColumns) : ℕ → TernaryColumns
  | 0 => ternaryColumnsId
  | n + 1 => ternaryColumnsComp (ternaryColumnsPow a n) a

/-- Reconstruct the matrix of a table element from the three generator images. -/
def orderEightActionMatrix (i : Fin 5) (t : Fin 3 → TernaryColumns)
    (x : OrderEightParent i) : TernaryColumns :=
  ternaryColumnsComp (ternaryColumnsPow (t 2) (orderEightExp i x 2))
    (ternaryColumnsComp (ternaryColumnsPow (t 1) (orderEightExp i x 1))
      (ternaryColumnsPow (t 0) (orderEightExp i x 0)))


/-- A matrix code stores its four column entries as base-three digits. -/
def decodeTernaryColumns (n : Fin 81) : TernaryColumns :=
  ((↑(n.val / 27), ↑(n.val / 9 % 3)), (↑(n.val / 3 % 3), ↑(n.val % 3)))

/-- Matrix codes for one representative of each target-conjugacy class. -/
def ternaryEightCodes : Array (Fin 5 × (Fin 81 × Fin 81 × Fin 81)) :=
  #[
    (0, (12, 28, 28)), (0, (13, 28, 28)), (0, (14, 28, 28)), (0, (15, 28, 28)),
    (0, (28, 28, 28)), (0, (56, 28, 28)), (1, (12, 12, 28)), (1, (12, 24, 28)),
    (1, (12, 28, 28)), (1, (12, 56, 28)), (1, (15, 28, 28)), (1, (15, 56, 28)),
    (1, (28, 12, 28)), (1, (28, 28, 28)), (1, (28, 56, 28)), (1, (56, 12, 28)),
    (1, (56, 28, 28)), (1, (56, 56, 28)), (2, (12, 12, 12)), (2, (12, 12, 24)),
    (2, (12, 12, 28)), (2, (12, 12, 56)), (2, (12, 24, 12)), (2, (12, 24, 24)),
    (2, (12, 24, 28)), (2, (12, 24, 56)), (2, (12, 28, 12)), (2, (12, 28, 24)),
    (2, (12, 28, 28)), (2, (12, 28, 56)), (2, (12, 56, 12)), (2, (12, 56, 24)),
    (2, (12, 56, 28)), (2, (12, 56, 56)), (2, (28, 12, 12)), (2, (28, 12, 24)),
    (2, (28, 12, 28)), (2, (28, 12, 56)), (2, (28, 28, 12)), (2, (28, 28, 28)),
    (2, (28, 28, 56)), (2, (28, 56, 12)), (2, (28, 56, 28)), (2, (28, 56, 56)),
    (2, (56, 12, 12)), (2, (56, 12, 24)), (2, (56, 12, 28)), (2, (56, 12, 56)),
    (2, (56, 28, 12)), (2, (56, 28, 28)), (2, (56, 28, 56)), (2, (56, 56, 12)),
    (2, (56, 56, 28)), (2, (56, 56, 56)), (3, (12, 12, 28)), (3, (12, 24, 28)),
    (3, (12, 28, 28)), (3, (12, 56, 28)), (3, (15, 12, 28)), (3, (28, 12, 28)),
    (3, (28, 28, 28)), (3, (28, 56, 28)), (3, (56, 12, 28)), (3, (56, 28, 28)),
    (3, (56, 56, 28)), (4, (12, 12, 28)), (4, (12, 24, 28)), (4, (12, 28, 28)),
    (4, (12, 56, 28)), (4, (15, 41, 28)), (4, (28, 12, 28)), (4, (28, 28, 28)),
    (4, (28, 56, 28)), (4, (56, 12, 28)), (4, (56, 28, 28)), (4, (56, 56, 28))
  ]

/-- A chart entry gives its group table index and the three generator matrices. -/
def ternaryEightRepresentative (r : Fin 76) : Fin 5 × (Fin 3 → TernaryColumns) :=
  let entry := ternaryEightCodes[r.val]?.getD (0, (0, 0, 0))
  (entry.1, ![decodeTernaryColumns entry.2.1, decodeTernaryColumns entry.2.2.1,
    decodeTernaryColumns entry.2.2.2])

/-- The generator matrices extend to a map preserving the identity and multiplication. -/
def TernaryEightValid (i : Fin 5) (t : Fin 3 → TernaryColumns) : Prop :=
  orderEightActionMatrix i t (0 : Fin 8) = ternaryColumnsId ∧
    ∀ x y : Fin 8, orderEightActionMatrix i t (parentMul i x y) =
      ternaryColumnsComp (orderEightActionMatrix i t x) (orderEightActionMatrix i t y)

private def conjugatorDet (s : TernaryColumns) : ZMod 3 :=
  s.1.1 * s.2.2 - s.1.2 * s.2.1

private theorem conjugator_trivial_kernel :
    ∀ s : TernaryColumns, conjugatorDet s ≠ 0 →
      ∀ x : TernaryPlane, ternaryColumnsApply s x = 0 → x = 0 := by
  decide +kernel

private def TernaryEightMatch (i : Fin 5) (t : Fin 3 → TernaryColumns) : Prop :=
  ∃ r : Fin 76, (ternaryEightRepresentative r).1 = i ∧
    ∃ s : TernaryColumns, conjugatorDet s ≠ 0 ∧
      ∀ j : Fin 3, ternaryColumnsComp (t j) s =
        ternaryColumnsComp s ((ternaryEightRepresentative r).2 j)

-- The key identifies the parent index and three base-three matrix codes.
-- Each value combines a representative index and the matrix code of a conjugator.
private def ternaryEightWitnesses : Array (ℕ × ℕ) :=
  #[
    (81028, 12), (87589, 94), (94150, 176), (100711, 258), (140077, 255),
    (159760, 15), (166321, 97), (172882, 179), (186004, 336), (192565, 41),
    (212248, 14), (231931, 17), (251614, 31), (258175, 93), (271297, 257),
    (284419, 178), (310663, 32), (323785, 175), (336907, 96), (350029, 260),
    (363151, 43), (369712, 417), (382834, 13), (402517, 16), (422200, 34),
    (435322, 174), (441883, 256), (468127, 98), (481249, 35), (507493, 95),
    (514054, 177), (520615, 259), (611173, 498), (612145, 579), (612469, 660),
    (614737, 741), (632152, 825), (634420, 906), (671518, 822), (673786, 903),
    (689905, 582), (690877, 501), (691201, 663), (693469, 744), (716149, 984),
    (717121, 987), (717445, 1065), (717526, 1013), (717769, 986), (718012, 989),
    (718255, 1003), (718984, 1004), (719632, 1015), (719713, 1146), (719875, 985),
    (720118, 988), (720361, 1006), (721090, 1007), (724006, 689), (724087, 527),
    (726193, 608), (726274, 770), (743689, 662), (744013, 500), (745957, 743),
    (746362, 581), (763372, 665), (763939, 503), (765640, 746), (765802, 584),
    (783055, 679), (783865, 517), (785323, 760), (786700, 598), (802738, 824),
    (805006, 905), (842104, 680), (843643, 518), (844372, 761), (845020, 599),
    (881470, 827), (883738, 908), (894592, 691), (894673, 610), (896779, 529),
    (896860, 772), (899857, 1227), (900829, 1230), (901153, 1308), (901234, 1256),
    (901477, 1229), (901720, 1232), (901963, 1246), (902692, 1247), (903340, 1258),
    (903421, 1389), (903583, 1228), (903826, 1231), (904069, 1249), (904798, 1250),
    (914275, 661), (914842, 580), (916543, 742), (916705, 499), (933958, 664),
    (934282, 583), (936226, 745), (936631, 502), (953641, 682), (955180, 601),
    (955909, 763), (956557, 520), (973324, 823), (975592, 904), (1012690, 683),
    (1013500, 602), (1014958, 764), (1016335, 521), (1052056, 826), (1054324, 907),
    (1142598, 1470), (1142610, 1551), (1142614, 1632), (1142642, 1713), (1143570, 1794),
    (1143582, 1875), (1143586, 1956), (1143614, 2037), (1143894, 2118), (1143906, 2199),
    (1143910, 2280), (1143938, 2361), (1146162, 2442), (1146174, 2523), (1146178, 2604),
    (1146206, 2685), (1221330, 1878), (1221342, 1797), (1221346, 1959), (1221374, 2040),
    (1222302, 1554), (1222314, 1473), (1222318, 1635), (1222346, 1716), (1222626, 2202),
    (1222638, 2121), (1222642, 2283), (1222670, 2364), (1224894, 2526), (1224906, 2445),
    (1224910, 2607), (1224938, 2688), (1247574, 2766), (1247586, 2847), (1247590, 2928),
    (1247618, 3009), (1248546, 2850), (1248558, 2769), (1248562, 2931), (1248590, 3012),
    (1248870, 3090), (1248882, 3093), (1248886, 3171), (1248887, 3119), (1248890, 3092),
    (1248893, 3095), (1248896, 3109), (1248905, 3110), (1248913, 3121), (1248914, 3252),
    (1248916, 3091), (1248919, 3094), (1248922, 3112), (1248931, 3113), (1248967, 2957),
    (1248968, 2795), (1248994, 2876), (1248995, 3038), (1249210, 2930), (1249214, 2768),
    (1249238, 3011), (1249243, 2849), (1249453, 2933), (1249460, 2771), (1249481, 3014),
    (1249483, 2852), (1249696, 2947), (1249706, 2785), (1249724, 3028), (1249741, 2866),
    (1250425, 2948), (1250444, 2786), (1250453, 3029), (1250461, 2867), (1251073, 2959),
    (1251074, 2878), (1251100, 2797), (1251101, 3040), (1251138, 3333), (1251150, 3336),
    (1251154, 3414), (1251155, 3362), (1251158, 3335), (1251161, 3338), (1251164, 3352),
    (1251173, 3353), (1251181, 3364), (1251182, 3495), (1251184, 3334), (1251187, 3337),
    (1251190, 3355), (1251199, 3356), (1251316, 2929), (1251323, 2848), (1251344, 3010),
    (1251346, 2767), (1251559, 2932), (1251563, 2851), (1251587, 3013), (1251592, 2770),
    (1251802, 2950), (1251821, 2869), (1251830, 3031), (1251838, 2788), (1252531, 2951),
    (1252541, 2870), (1252559, 3032), (1252576, 2789), (1255447, 2309), (1255448, 2147),
    (1255474, 2228), (1255475, 2390), (1255528, 1661), (1255529, 1499), (1255555, 1580),
    (1255556, 1742), (1257634, 1985), (1257635, 1823), (1257661, 1904), (1257662, 2066),
    (1257715, 2633), (1257716, 2471), (1257742, 2552), (1257743, 2714), (1275130, 2282),
    (1275134, 2120), (1275158, 2363), (1275163, 2201), (1275454, 1634), (1275458, 1472),
    (1275482, 1715), (1275487, 1553), (1277398, 2606), (1277402, 2444), (1277426, 2687),
    (1277431, 2525), (1277803, 1958), (1277807, 1796), (1277831, 2039), (1277836, 1877),
    (1294813, 2285), (1294820, 2123), (1294841, 2366), (1294843, 2204), (1295380, 1637),
    (1295387, 1475), (1295408, 1718), (1295410, 1556), (1297081, 2609), (1297088, 2447),
    (1297109, 2690), (1297111, 2528), (1297243, 1961), (1297250, 1799), (1297271, 2042),
    (1297273, 1880), (1314496, 2299), (1314506, 2137), (1314524, 2380), (1314541, 2218),
    (1315306, 1651), (1315316, 1489), (1315334, 1732), (1315351, 1570), (1316764, 2623),
    (1316774, 2461), (1316792, 2704), (1316809, 2542), (1318141, 1975), (1318151, 1813),
    (1318169, 2056), (1318186, 1894), (1373545, 2300), (1373564, 2138), (1373573, 2381),
    (1373581, 2219), (1375084, 1652), (1375103, 1490), (1375112, 1733), (1375120, 1571),
    (1375813, 2624), (1375832, 2462), (1375841, 2705), (1375849, 2543), (1376461, 1976),
    (1376480, 1814), (1376489, 2057), (1376497, 1895), (1426033, 2311), (1426034, 2230),
    (1426060, 2149), (1426061, 2392), (1426114, 1987), (1426115, 1906), (1426141, 1825),
    (1426142, 2068), (1428220, 1663), (1428221, 1582), (1428247, 1501), (1428248, 1744),
    (1428301, 2635), (1428302, 2554), (1428328, 2473), (1428329, 2716), (1431282, 3576),
    (1431294, 3657), (1431298, 3738), (1431326, 3819), (1432254, 3660), (1432266, 3579),
    (1432270, 3741), (1432298, 3822), (1432578, 3900), (1432590, 3903), (1432594, 3981),
    (1432595, 3929), (1432598, 3902), (1432601, 3905), (1432604, 3919), (1432613, 3920),
    (1432621, 3931), (1432622, 4062), (1432624, 3901), (1432627, 3904), (1432630, 3922),
    (1432639, 3923), (1432675, 3767), (1432676, 3605), (1432702, 3686), (1432703, 3848),
    (1432918, 3740), (1432922, 3578), (1432946, 3821), (1432951, 3659), (1433161, 3743),
    (1433168, 3581), (1433189, 3824), (1433191, 3662), (1433404, 3757), (1433414, 3595),
    (1433432, 3838), (1433449, 3676), (1434133, 3758), (1434152, 3596), (1434161, 3839),
    (1434169, 3677), (1434781, 3769), (1434782, 3688), (1434808, 3607), (1434809, 3850),
    (1434846, 4143), (1434858, 4146), (1434862, 4224), (1434863, 4172), (1434866, 4145),
    (1434869, 4148), (1434872, 4162), (1434881, 4163), (1434889, 4174), (1434890, 4305),
    (1434892, 4144), (1434895, 4147), (1434898, 4165), (1434907, 4166), (1435024, 3739),
    (1435031, 3658), (1435052, 3820), (1435054, 3577), (1435267, 3742), (1435271, 3661),
    (1435295, 3823), (1435300, 3580), (1435510, 3760), (1435529, 3679), (1435538, 3841),
    (1435546, 3598), (1436239, 3761), (1436249, 3680), (1436267, 3842), (1436284, 3599),
    (1445716, 2281), (1445723, 2200), (1445744, 2362), (1445746, 2119), (1446283, 1957),
    (1446290, 1876), (1446311, 2038), (1446313, 1795), (1447984, 2605), (1447991, 2524),
    (1448012, 2686), (1448014, 2443), (1448146, 1633), (1448153, 1552), (1448174, 1714),
    (1448176, 1471), (1465399, 2284), (1465403, 2203), (1465427, 2365), (1465432, 2122),
    (1465723, 1960), (1465727, 1879), (1465751, 2041), (1465756, 1798), (1467667, 2608),
    (1467671, 2527), (1467695, 2689), (1467700, 2446), (1468072, 1636), (1468076, 1555),
    (1468100, 1717), (1468105, 1474), (1485082, 2302), (1485101, 2221), (1485110, 2383),
    (1485118, 2140), (1486621, 1978), (1486640, 1897), (1486649, 2059), (1486657, 1816),
    (1487350, 2626), (1487369, 2545), (1487378, 2707), (1487386, 2464), (1487998, 1654),
    (1488017, 1573), (1488026, 1735), (1488034, 1492), (1544131, 2303), (1544141, 2222),
    (1544159, 2384), (1544176, 2141), (1544941, 1979), (1544951, 1898), (1544969, 2060),
    (1544986, 1817), (1546399, 2627), (1546409, 2546), (1546427, 2708), (1546444, 2465),
    (1547776, 1655), (1547786, 1574), (1547804, 1736), (1547821, 1493), (1674055, 4386),
    (1675027, 4467), (1675351, 4548), (1677619, 4629), (1693738, 4726), (1694710, 4713),
    (1695115, 4747), (1697221, 4741), (1733104, 4710), (1734076, 4727), (1734481, 4739),
    (1736587, 4751), (1752787, 4470), (1753759, 4389), (1754083, 4551), (1756351, 4632),
    (1779031, 4791), (1780003, 4794), (1780327, 4872), (1780408, 4820), (1780651, 4793),
    (1780894, 4796), (1781137, 4810), (1781866, 4811), (1782514, 4822), (1782595, 4953),
    (1782757, 4792), (1783000, 4795), (1783243, 4813), (1783972, 4814), (1786888, 4577),
    (1786969, 4415), (1789075, 4496), (1789156, 4658), (1806571, 4550), (1806895, 4388),
    (1808839, 4631), (1809244, 4469), (1826254, 4553), (1826821, 4391), (1828522, 4634),
    (1828684, 4472), (1845937, 4567), (1846747, 4405), (1848205, 4648), (1849582, 4486),
    (1865944, 4712), (1866430, 4729), (1868293, 4745), (1869265, 4740), (1904986, 4568),
    (1906525, 4406), (1907254, 4649), (1907902, 4487), (1944919, 4715), (1945891, 4730),
    (1946782, 4735), (1947268, 4749), (1957474, 4579), (1957555, 4498), (1959661, 4417),
    (1959742, 4660), (1962739, 5034), (1963711, 5037), (1964035, 5115), (1964116, 5063),
    (1964359, 5036), (1964602, 5039), (1964845, 5053), (1965574, 5054), (1966222, 5065),
    (1966303, 5196), (1966465, 5035), (1966708, 5038), (1966951, 5056), (1967680, 5057),
    (1977157, 4549), (1977724, 4468), (1979425, 4630), (1979587, 4387), (1996840, 4552),
    (1997164, 4471), (1999108, 4633), (1999513, 4390), (2016523, 4570), (2018062, 4489),
    (2018791, 4651), (2019439, 4408), (2036773, 4736), (2037745, 4746), (2038636, 4711),
    (2039122, 4732), (2075572, 4571), (2076382, 4490), (2077840, 4652), (2079217, 4409),
    (2115262, 4744), (2115748, 4737), (2117611, 4714), (2118583, 4733), (2205496, 5277),
    (2206468, 5358), (2206792, 5439), (2209060, 5520), (2227528, 5617), (2228500, 5638),
    (2229634, 5632), (2230606, 5604), (2266894, 5630), (2267866, 5618), (2269000, 5601),
    (2269972, 5642), (2284228, 5361), (2285200, 5280), (2285524, 5442), (2287792, 5523),
    (2310472, 5682), (2311444, 5685), (2311768, 5763), (2311849, 5711), (2312092, 5684),
    (2312335, 5687), (2312578, 5701), (2313307, 5702), (2313955, 5713), (2314036, 5844),
    (2314198, 5683), (2314441, 5686), (2314684, 5704), (2315413, 5705), (2318329, 5468),
    (2318410, 5306), (2320516, 5387), (2320597, 5549), (2338012, 5441), (2338336, 5279),
    (2340280, 5522), (2340685, 5360), (2357695, 5444), (2358262, 5282), (2359963, 5525),
    (2360125, 5363), (2377378, 5458), (2378188, 5296), (2379646, 5539), (2381023, 5377),
    (2396008, 5636), (2396494, 5603), (2399086, 5631), (2400220, 5620), (2436427, 5459),
    (2437966, 5297), (2438695, 5540), (2439343, 5378), (2474740, 5606), (2475226, 5626),
    (2476846, 5640), (2479924, 5621), (2488915, 5470), (2488996, 5389), (2491102, 5308),
    (2491183, 5551), (2494180, 5925), (2495152, 5928), (2495476, 6006), (2495557, 5954),
    (2495800, 5927), (2496043, 5930), (2496286, 5944), (2497015, 5945), (2497663, 5956),
    (2497744, 6087), (2497906, 5926), (2498149, 5929), (2498392, 5947), (2499121, 5948),
    (2508598, 5440), (2509165, 5359), (2510866, 5521), (2511028, 5278), (2528281, 5443),
    (2528605, 5362), (2530549, 5524), (2530954, 5281), (2547964, 5461), (2549503, 5380),
    (2550232, 5542), (2550880, 5299), (2566594, 5623), (2567080, 5637), (2568700, 5602),
    (2571778, 5627), (2607013, 5462), (2607823, 5381), (2609281, 5543), (2610658, 5300),
    (2645326, 5628), (2645812, 5624), (2648404, 5605), (2649538, 5635)
  ]

private def encodeTernaryColumns (m : TernaryColumns) : ℕ :=
  27 * m.1.1.val + 9 * m.1.2.val + 3 * m.2.1.val + m.2.2.val

private def lookupTernaryEightWitness (key : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, start, stop =>
    if start < stop then
      let middle := (start + stop) / 2
      let entry := ternaryEightWitnesses[middle]?.getD (0, 0)
      if entry.1 < key then lookupTernaryEightWitness key fuel (middle + 1) stop
      else if key < entry.1 then lookupTernaryEightWitness key fuel start middle
      else entry.2
    else 0

private def ternaryEightWitness (i : Fin 5) (t : Fin 3 → TernaryColumns) :
    Fin 76 × TernaryColumns :=
  let key := ((i.val * 81 + encodeTernaryColumns (t 0)) * 81 +
    encodeTernaryColumns (t 1)) * 81 + encodeTernaryColumns (t 2)
  let value := lookupTernaryEightWitness key 11 0 ternaryEightWitnesses.size
  (Fin.ofNat 76 (value / 81), decodeTernaryColumns (Fin.ofNat 81 value))

private def TernaryEightWitnessChecks (i : Fin 5) (t : Fin 3 → TernaryColumns) : Prop :=
  let w := ternaryEightWitness i t
  (ternaryEightRepresentative w.1).1 = i ∧ conjugatorDet w.2 ≠ 0 ∧
    ∀ j : Fin 3, ternaryColumnsComp (t j) w.2 =
      ternaryColumnsComp w.2 ((ternaryEightRepresentative w.1).2 j)

private instance (i : Fin 5) (t : Fin 3 → TernaryColumns) :
    Decidable (TernaryEightWitnessChecks i t) := by
  unfold TernaryEightWitnessChecks
  let w := ternaryEightWitness i t
  change Decidable ((ternaryEightRepresentative w.1).1 = i ∧ conjugatorDet w.2 ≠ 0 ∧ _)
  infer_instance

private theorem ternaryEightMatch_of_witness {i : Fin 5} {t : Fin 3 → TernaryColumns}
    (h : TernaryEightWitnessChecks i t) : TernaryEightMatch i t := by
  let w := ternaryEightWitness i t
  change (ternaryEightRepresentative w.1).1 = i ∧ conjugatorDet w.2 ≠ 0 ∧ _ at h
  exact ⟨w.1, h.1, w.2, h.2⟩

private def ternaryRootCount (k : Fin 3) : ℕ := ![14, 20, 32] k

private def ternaryRootColumns (k : Fin 3) (i : Fin (ternaryRootCount k)) : TernaryColumns :=
  decodeTernaryColumns (if k = 0 then
      (![12, 24, 28, 29, 32, 35, 38, 47, 55, 56, 58, 61, 64, 73] : Fin 14 → Fin 81) (Fin.ofNat 14 i.val)
    else if k = 1 then
      (![12, 15, 21, 24, 28, 29, 32, 35, 38, 41, 47, 53, 55, 56, 58, 61, 64, 67, 73, 79] : Fin 20 → Fin 81) (Fin.ofNat 20 i.val)
    else
      (![12, 13, 14, 15, 21, 24, 25, 26, 28, 29, 32, 35, 38, 39, 41, 43, 47, 49, 51, 53, 55, 56, 58, 61, 64, 66, 67, 71, 73, 77, 78, 79] : Fin 32 → Fin 81) (Fin.ofNat 32 i.val))

private theorem ternaryRootColumns_complete : ∀ (k : Fin 3) (a : TernaryColumns),
    ternaryColumnsPow a (2 ^ (k.val + 1)) = ternaryColumnsId →
      ∃ i : Fin (ternaryRootCount k), ternaryRootColumns k i = a := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ternaryEight_search_cyclic : ∀ a : Fin (ternaryRootCount 2),
    TernaryEightWitnessChecks 0 ![ternaryRootColumns 2 a, ternaryColumnsId, ternaryColumnsId] := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ternaryEight_search_product : ∀ (a : Fin (ternaryRootCount 1)) (b : Fin (ternaryRootCount 0)),
    let a' := ternaryRootColumns 1 a
    let b' := ternaryRootColumns 0 b
    ternaryColumnsComp a' b' = ternaryColumnsComp b' a' →
      TernaryEightWitnessChecks 1 ![a', b', ternaryColumnsId] := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ternaryEight_search_elementary : ∀ (a b c : Fin (ternaryRootCount 0)),
    let a' := ternaryRootColumns 0 a
    let b' := ternaryRootColumns 0 b
    let c' := ternaryRootColumns 0 c
    ternaryColumnsComp a' b' = ternaryColumnsComp b' a' →
    ternaryColumnsComp a' c' = ternaryColumnsComp c' a' →
    ternaryColumnsComp b' c' = ternaryColumnsComp c' b' →
      TernaryEightWitnessChecks 2 ![a', b', c'] := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ternaryEight_search_dihedral : ∀ (a : Fin (ternaryRootCount 1)) (b : Fin (ternaryRootCount 0)),
    let a' := ternaryRootColumns 1 a
    let b' := ternaryRootColumns 0 b
    ternaryColumnsComp b' a' = ternaryColumnsComp (ternaryColumnsPow a' 3) b' →
      TernaryEightWitnessChecks 3 ![a', b', ternaryColumnsId] := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ternaryEight_search_quaternion : ∀ (a b : Fin (ternaryRootCount 1)),
    let a' := ternaryRootColumns 1 a
    let b' := ternaryRootColumns 1 b
    ternaryColumnsComp b' a' = ternaryColumnsComp (ternaryColumnsPow a' 3) b' →
    ternaryColumnsPow b' 2 = ternaryColumnsPow a' 2 →
      TernaryEightWitnessChecks 4 ![a', b', ternaryColumnsId] := by
  decide +kernel

private theorem ternary_comp_id_left (a : TernaryColumns) :
    ternaryColumnsComp ternaryColumnsId a = a := by
  decide +kernel +revert

private theorem ternary_comp_id_right (a : TernaryColumns) :
    ternaryColumnsComp a ternaryColumnsId = a := by
  decide +kernel +revert

private theorem ternary_comp_assoc (a b c : TernaryColumns) :
    ternaryColumnsComp (ternaryColumnsComp a b) c =
      ternaryColumnsComp a (ternaryColumnsComp b c) := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp [ternaryColumnsComp, ternaryColumnsApply, smul_eq_mul] <;> ring

private theorem ternary_comp_intertwines {a b a' b' s : TernaryColumns}
    (ha : ternaryColumnsComp a s = ternaryColumnsComp s a')
    (hb : ternaryColumnsComp b s = ternaryColumnsComp s b') :
    ternaryColumnsComp (ternaryColumnsComp a b) s =
      ternaryColumnsComp s (ternaryColumnsComp a' b') := by
  rw [ternary_comp_assoc, hb, ← ternary_comp_assoc, ha, ternary_comp_assoc]

private theorem ternary_pow_intertwines {a b s : TernaryColumns}
    (h : ternaryColumnsComp a s = ternaryColumnsComp s b) (n : ℕ) :
    ternaryColumnsComp (ternaryColumnsPow a n) s =
      ternaryColumnsComp s (ternaryColumnsPow b n) := by
  induction n with
  | zero => rw [ternaryColumnsPow, ternaryColumnsPow, ternary_comp_id_left, ternary_comp_id_right]
  | succ n ih => exact ternary_comp_intertwines ih h

private def orderEightGenOrder (i : Fin 5) (j : Fin 3) : ℕ :=
  ![![8, 1, 1], ![4, 2, 1], ![2, 2, 2], ![4, 2, 1], ![4, 4, 1]] i j

private theorem orderEight_gen_order_pow_code : ∀ (i : Fin 5) (j : Fin 3),
    (show Fin 8 from orderEightGen i j ^ orderEightGenOrder i j) = 0 := by
  decide +kernel

private theorem orderEight_gen_order_pow (i : Fin 5) (j : Fin 3) :
    orderEightGen i j ^ orderEightGenOrder i j = (1 : OrderEightParent i) :=
  orderEight_gen_order_pow_code i j

private theorem orderEight_action_pow {i : Fin 5} {t : Fin 3 → TernaryColumns}
    (h : TernaryEightValid i t) (x : OrderEightParent i) (n : ℕ) :
    orderEightActionMatrix i t (x ^ n) = ternaryColumnsPow (orderEightActionMatrix i t x) n := by
  induction n with
  | zero =>
      rw [pow_zero, ternaryColumnsPow]
      exact h.1
  | succ n ih =>
      rw [pow_succ, ternaryColumnsPow]
      exact (h.2 (show Fin 8 from x ^ n) (show Fin 8 from x)).trans
        (congrArg (fun a => ternaryColumnsComp a (orderEightActionMatrix i t x)) ih)

private theorem orderEight_generator_roots {i : Fin 5} {t : Fin 3 → TernaryColumns}
    (h : TernaryEightValid i t)
    (hGen : ∀ j, orderEightActionMatrix i t (orderEightGen i j) = t j) (j : Fin 3) :
    ternaryColumnsPow (t j) (orderEightGenOrder i j) = ternaryColumnsId := by
  rw [← hGen j, ← orderEight_action_pow h, orderEight_gen_order_pow]
  exact h.1

private theorem orderEight_action_tuple (t : Fin 3 → TernaryColumns) : t = ![t 0, t 1, t 2] := by
  funext j
  fin_cases j <;> rfl

private theorem ternary_root_one {a : TernaryColumns} (h : ternaryColumnsPow a 1 = ternaryColumnsId) :
    a = ternaryColumnsId := by
  simpa only [ternaryColumnsPow, ternary_comp_id_left] using h

private theorem ternaryEight_commuting_generators {i : Fin 5} {t : Fin 3 → TernaryColumns}
    (h : TernaryEightValid i t)
    (hGen : ∀ j, orderEightActionMatrix i t (orderEightGen i j) = t j)
    (j k : Fin 3)
    (hjk : parentMul i (show Fin 8 from orderEightGen i j) (show Fin 8 from orderEightGen i k) =
      parentMul i (show Fin 8 from orderEightGen i k) (show Fin 8 from orderEightGen i j)) :
    ternaryColumnsComp (t j) (t k) = ternaryColumnsComp (t k) (t j) := by
  have hEq := (h.2 (show Fin 8 from orderEightGen i j) (show Fin 8 from orderEightGen i k)).symm.trans
    ((congrArg (fun x : Fin 8 => orderEightActionMatrix i t x) hjk).trans
      (h.2 (show Fin 8 from orderEightGen i k) (show Fin 8 from orderEightGen i j)))
  simpa only [hGen j, hGen k] using hEq

private theorem ternaryEight_inverting_generators {i : Fin 5} {t : Fin 3 → TernaryColumns}
    (h : TernaryEightValid i t)
    (hGen : ∀ j, orderEightActionMatrix i t (orderEightGen i j) = t j)
    (he : parentMul i (show Fin 8 from orderEightGen i 1) (show Fin 8 from orderEightGen i 0) =
      parentMul i (show Fin 8 from orderEightGen i 0 ^ 3) (show Fin 8 from orderEightGen i 1)) :
    ternaryColumnsComp (t 1) (t 0) = ternaryColumnsComp (ternaryColumnsPow (t 0) 3) (t 1) := by
  have hLeft := h.2 (show Fin 8 from orderEightGen i 1) (show Fin 8 from orderEightGen i 0)
  have hRight := h.2 (show Fin 8 from orderEightGen i 0 ^ 3) (show Fin 8 from orderEightGen i 1)
  have hEq := hLeft.symm.trans ((congrArg (fun x : Fin 8 => orderEightActionMatrix i t x) he).trans hRight)
  have hPow := orderEight_action_pow h (orderEightGen i 0) 3
  have hStep := congrArg (fun a => ternaryColumnsComp a
    (orderEightActionMatrix i t (orderEightGen i 1))) hPow
  simpa only [hGen 0, hGen 1] using hEq.trans hStep

private theorem ternaryEight_equal_squares {i : Fin 5} {t : Fin 3 → TernaryColumns}
    (h : TernaryEightValid i t)
    (hGen : ∀ j, orderEightActionMatrix i t (orderEightGen i j) = t j)
    (he : orderEightGen i 1 ^ 2 = orderEightGen i 0 ^ 2) :
    ternaryColumnsPow (t 1) 2 = ternaryColumnsPow (t 0) 2 := by
  have hLeft := orderEight_action_pow h (orderEightGen i 1) 2
  have hRight := orderEight_action_pow h (orderEightGen i 0) 2
  have hEq := hLeft.symm.trans ((congrArg (orderEightActionMatrix i t) he).trans hRight)
  simpa only [hGen 0, hGen 1] using hEq

attribute [local irreducible] ternaryEightWitness ternaryEightCodes TernaryEightValid

private theorem ternaryEight_search (i : Fin 5) (t : Fin 3 → TernaryColumns)
    (h : TernaryEightValid i t)
    (hGen : ∀ j, orderEightActionMatrix i t (orderEightGen i j) = t j)
    (hRoot : ∀ j, ternaryColumnsPow (t j) (orderEightGenOrder i j) = ternaryColumnsId) :
    TernaryEightMatch i t := by
  fin_cases i
  · change TernaryEightMatch 0 t
    change ∀ j, ternaryColumnsPow (t j) (orderEightGenOrder 0 j) = _ at hRoot
    obtain ⟨a, ha⟩ := ternaryRootColumns_complete 2 (t 0) (hRoot 0)
    have hb := ternary_root_one (hRoot 1)
    have hc := ternary_root_one (hRoot 2)
    have ht : t = ![ternaryRootColumns 2 a, ternaryColumnsId, ternaryColumnsId] := by
      calc
        t = ![t 0, t 1, t 2] := orderEight_action_tuple t
        _ = _ := by rw [← ha, hb, hc]
    rw [ht]
    exact ternaryEightMatch_of_witness (ternaryEight_search_cyclic a)
  · change TernaryEightMatch 1 t
    change TernaryEightValid 1 t at h
    change ∀ j, orderEightActionMatrix 1 t (orderEightGen 1 j) = t j at hGen
    change ∀ j, ternaryColumnsPow (t j) (orderEightGenOrder 1 j) = _ at hRoot
    obtain ⟨a, ha⟩ := ternaryRootColumns_complete 1 (t 0) (hRoot 0)
    obtain ⟨b, hb⟩ := ternaryRootColumns_complete 0 (t 1) (hRoot 1)
    have hc := ternary_root_one (hRoot 2)
    have ht : t = ![ternaryRootColumns 1 a, ternaryRootColumns 0 b, ternaryColumnsId] := by
      calc
        t = ![t 0, t 1, t 2] := orderEight_action_tuple t
        _ = _ := by rw [ha, hb, ← hc]
    have h01 := ternaryEight_commuting_generators h hGen 0 1 (by decide +kernel)
    rw [ht]
    exact ternaryEightMatch_of_witness (ternaryEight_search_product a b (by rw [ha, hb]; exact h01))
  · change TernaryEightMatch 2 t
    change TernaryEightValid 2 t at h
    change ∀ j, orderEightActionMatrix 2 t (orderEightGen 2 j) = t j at hGen
    change ∀ j, ternaryColumnsPow (t j) (orderEightGenOrder 2 j) = _ at hRoot
    obtain ⟨a, ha⟩ := ternaryRootColumns_complete 0 (t 0) (hRoot 0)
    obtain ⟨b, hb⟩ := ternaryRootColumns_complete 0 (t 1) (hRoot 1)
    obtain ⟨c, hc⟩ := ternaryRootColumns_complete 0 (t 2) (hRoot 2)
    have ht : t = ![ternaryRootColumns 0 a, ternaryRootColumns 0 b, ternaryRootColumns 0 c] := by
      calc
        t = ![t 0, t 1, t 2] := orderEight_action_tuple t
        _ = _ := by rw [ha, hb, hc]
    have h01 := ternaryEight_commuting_generators h hGen 0 1 (by decide +kernel)
    have h02 := ternaryEight_commuting_generators h hGen 0 2 (by decide +kernel)
    have h12 := ternaryEight_commuting_generators h hGen 1 2 (by decide +kernel)
    rw [ht]
    exact ternaryEightMatch_of_witness (ternaryEight_search_elementary a b c
      (by rw [ha, hb]; exact h01) (by rw [ha, hc]; exact h02) (by rw [hb, hc]; exact h12))
  · change TernaryEightMatch 3 t
    change TernaryEightValid 3 t at h
    change ∀ j, orderEightActionMatrix 3 t (orderEightGen 3 j) = t j at hGen
    change ∀ j, ternaryColumnsPow (t j) (orderEightGenOrder 3 j) = _ at hRoot
    obtain ⟨a, ha⟩ := ternaryRootColumns_complete 1 (t 0) (hRoot 0)
    obtain ⟨b, hb⟩ := ternaryRootColumns_complete 0 (t 1) (hRoot 1)
    have hc := ternary_root_one (hRoot 2)
    have ht : t = ![ternaryRootColumns 1 a, ternaryRootColumns 0 b, ternaryColumnsId] := by
      calc
        t = ![t 0, t 1, t 2] := orderEight_action_tuple t
        _ = _ := by rw [ha, hb, ← hc]
    have h10 := ternaryEight_inverting_generators h hGen (by decide +kernel)
    rw [ht]
    exact ternaryEightMatch_of_witness (ternaryEight_search_dihedral a b (by rw [ha, hb]; exact h10))
  · change TernaryEightMatch 4 t
    change TernaryEightValid 4 t at h
    change ∀ j, orderEightActionMatrix 4 t (orderEightGen 4 j) = t j at hGen
    change ∀ j, ternaryColumnsPow (t j) (orderEightGenOrder 4 j) = _ at hRoot
    obtain ⟨a, ha⟩ := ternaryRootColumns_complete 1 (t 0) (hRoot 0)
    obtain ⟨b, hb⟩ := ternaryRootColumns_complete 1 (t 1) (hRoot 1)
    have hc := ternary_root_one (hRoot 2)
    have ht : t = ![ternaryRootColumns 1 a, ternaryRootColumns 1 b, ternaryColumnsId] := by
      calc
        t = ![t 0, t 1, t 2] := orderEight_action_tuple t
        _ = _ := by rw [ha, hb, ← hc]
    have h10 := ternaryEight_inverting_generators h hGen (by decide +kernel)
    have hSq := ternaryEight_equal_squares h hGen (by rfl)
    rw [ht]
    exact ternaryEightMatch_of_witness (ternaryEight_search_quaternion a b
      (by rw [ha, hb]; exact h10) (by rw [ha, hb]; exact hSq))

/-- Every valid action has a chart representative intertwined by an invertible matrix. -/
theorem ternaryEightCoverage (i : Fin 5) (t : Fin 3 → TernaryColumns)
    (h : TernaryEightValid i t)
    (hGen : ∀ j, orderEightActionMatrix i t (orderEightGen i j) = t j) :
    ∃ r : Fin 76, (ternaryEightRepresentative r).1 = i ∧
      ∃ s : TernaryColumns, (∀ x : TernaryPlane, ternaryColumnsApply s x = 0 → x = 0) ∧
        ∀ x : Fin 8, ternaryColumnsComp (orderEightActionMatrix i t x) s =
          ternaryColumnsComp s (orderEightActionMatrix i (ternaryEightRepresentative r).2 x) := by
  obtain ⟨r, hr, s, hs, hRel⟩ := ternaryEight_search i t h hGen (orderEight_generator_roots h hGen)
  refine ⟨r, hr, s, conjugator_trivial_kernel s hs, ?_⟩
  intro x
  exact ternary_comp_intertwines (ternary_pow_intertwines (hRel 2) _)
    (ternary_comp_intertwines (ternary_pow_intertwines (hRel 1) _)
      (ternary_pow_intertwines (hRel 0) _))

/-- info: 'Erdos1160.ternaryEightCoverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ternaryEightCoverage

end Erdos1160
