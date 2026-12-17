module

public import Erdos1160.FifteenOrdinaryChiefBounds9

/-! # Chief-factor bounds for the remaining exponent-fifteen solvable subtotal -/

@[expose] public section

open Finset

namespace Erdos1160.FiniteRange

open SeedThirteen

theorem ordinaryChiefBound17920 : ChiefCostBound 17920 582874962213555474874810834616268631683599780 :=
  chiefCostBound_edges [(2, 1410957673951162526198827763222436), (4, 851237834954680902902948), (8, 65367355130286884), (16, 304402797156), (32, 45738244), (64, 96628), (128, 1748), (256, 84), (512, 12), (5, 38867459076745525165513929222759043574791), (7, 28053692106132940794245456922837023727621)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound8960, SeedThirteen.chiefBound4480, SeedThirteen.chiefBound2240, SeedThirteen.chiefBound1120, SeedThirteen.chiefBound560, SeedThirteen.chiefBound280, SeedThirteen.chiefBound140, SeedThirteen.chiefBound70, SeedThirteen.chiefBound35, ordinaryChiefBound3584, ordinaryChiefBound2560, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound17952 : ChiefCostBound 17952 1611923653055404 :=
  chiefCostBound_edges [(2, 102295066540), (4, 55957836), (8, 458660), (16, 5460), (32, 364), (3, 4827267171636), (11, 138245099148), (17, 92702172804)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 3, 11, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8976, SeedFourteen.chiefBound4488, SeedThirteen.chiefBound2244, SeedThirteen.chiefBound1122, SeedThirteen.chiefBound561, ordinaryChiefBound5984, SeedThirteen.chiefBound1632, SeedThirteen.chiefBound1056, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound18000 : ChiefCostBound 18000 5490805744295329865 :=
  chiefCostBound_edges [(2, 1495350033715585), (4, 3594210759259), (8, 21520436523), (16, 402177173), (3, 3701183400023482), (9, 6011578314464), (5, 9266378411390), (25, 1809848465), (125, 6501956)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 3, 5, 5, 5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound9000, SeedThirteen.chiefBound4500, SeedThirteen.chiefBound2250, SeedThirteen.chiefBound1125, SeedThirteen.chiefBound6000, SeedThirteen.chiefBound2000, SeedThirteen.chiefBound3600, SeedThirteen.chiefBound720, SeedThirteen.chiefBound144, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound18032 : ChiefCostBound 18032 36738473409277 :=
  chiefCostBound_edges [(2, 11261644501), (4, 87387411), (8, 543669), (16, 36283), (7, 588501406), (49, 363575), (23, 234153010)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 7, 7, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound9016, SeedFourteen.chiefBound4508, SeedFourteen.chiefBound2254, SeedFourteen.chiefBound1127, SeedThirteen.chiefBound2576, SeedThirteen.chiefBound368, SeedThirteen.chiefBound784, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound18048 : ChiefCostBound 18048 4294046319350563738407988 :=
  chiefCostBound_edges [(2, 234689059926551348), (4, 544924128948), (8, 65204596), (16, 69044), (32, 1132), (64, 28), (128, 4), (3, 8630099040653121849135), (47, 148569113751820584195)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 3, 47] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound9024, SeedThirteen.chiefBound4512, SeedThirteen.chiefBound2256, SeedThirteen.chiefBound1128, SeedThirteen.chiefBound564, SeedThirteen.chiefBound282, SeedThirteen.chiefBound141, ordinaryChiefBound6016, SeedThirteen.chiefBound384, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound18144 : ChiefCostBound 18144 5304539540343306007886 :=
  chiefCostBound_edges [(2, 112310366601025294), (4, 35221171258686), (8, 95154519138), (16, 734109934), (32, 17007010), (3, 71623036907233952), (9, 24860767795337), (27, 68968532948), (81, 412228295), (7, 1090923064477116222)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 3, 3, 3, 3, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound9072, SeedThirteen.chiefBound4536, SeedThirteen.chiefBound2268, SeedThirteen.chiefBound1134, SeedThirteen.chiefBound567, SeedThirteen.chiefBound6048, SeedThirteen.chiefBound2016, SeedThirteen.chiefBound672, SeedThirteen.chiefBound224, SeedThirteen.chiefBound2592, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound18216 : ChiefCostBound 18216 26326595034 :=
  chiefCostBound_edges [(2, 138658958), (4, 669150), (8, 30466), (3, 85019430), (9, 885898), (11, 4161697), (23, 2819977)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 11, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound9108, ordinaryChiefBound4554, SeedFourteen.chiefBound2277, SeedThirteen.chiefBound6072, SeedThirteen.chiefBound2024, SeedThirteen.chiefBound1656, SeedThirteen.chiefBound792, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound18240 : ChiefCostBound 18240 468545118687357808984 :=
  chiefCostBound_edges [(2, 774913022338648), (4, 51044167384), (8, 36668760), (16, 305384), (32, 4680), (64, 312), (3, 671433973641895784), (5, 39808353741575908), (19, 11323105101106364)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 3, 5, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound9120, SeedThirteen.chiefBound4560, SeedThirteen.chiefBound2280, SeedThirteen.chiefBound1140, SeedThirteen.chiefBound570, SeedThirteen.chiefBound285, SeedThirteen.chiefBound6080, SeedThirteen.chiefBound3648, SeedThirteen.chiefBound960, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound18252 : ChiefCostBound 18252 516120308395 :=
  chiefCostBound_edges [(2, 1898695297), (4, 44271983), (3, 448443322), (9, 2582869), (27, 52070), (13, 11762832), (169, 46728)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 3, 13, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound9126, SeedThirteen.chiefBound4563, SeedThirteen.chiefBound6084, SeedThirteen.chiefBound2028, SeedThirteen.chiefBound676, SeedThirteen.chiefBound1404, SeedThirteen.chiefBound108, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound18360 : ChiefCostBound 18360 18251332879386 :=
  chiefCostBound_edges [(2, 48962313686), (4, 228809850), (8, 5168806), (3, 8565901434), (9, 31195506), (27, 301438), (5, 2556449872), (17, 1700324080)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 3, 5, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound9180, SeedThirteen.chiefBound4590, SeedThirteen.chiefBound2295, SeedThirteen.chiefBound6120, SeedThirteen.chiefBound2040, SeedThirteen.chiefBound680, SeedThirteen.chiefBound3672, SeedThirteen.chiefBound1080, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound18468 : ChiefCostBound 18468 121669594555423014 :=
  chiefCostBound_edges [(2, 388432053918718), (4, 5752612647730), (3, 151816358430), (9, 14605920), (27, 36567), (81, 684), (243, 37), (19, 43771610976750)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 3, 3, 3, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound9234, ordinaryChiefBound4617, SeedThirteen.chiefBound6156, SeedThirteen.chiefBound2052, SeedThirteen.chiefBound684, SeedThirteen.chiefBound228, SeedThirteen.chiefBound76, SeedThirteen.chiefBound972, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound18480 : ChiefCostBound 18480 315084451926352 :=
  chiefCostBound_edges [(2, 110709163568), (4, 460588288), (8, 3330640), (16, 107440), (3, 596870793470), (5, 25897585510), (7, 18789161104), (11, 10047531004)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 5, 7, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound9240, SeedThirteen.chiefBound4620, SeedThirteen.chiefBound2310, SeedThirteen.chiefBound1155, SeedThirteen.chiefBound6160, SeedThirteen.chiefBound3696, SeedThirteen.chiefBound2640, SeedThirteen.chiefBound1680, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound18560 : ChiefCostBound 18560 44711624553854515613477698 :=
  chiefCostBound_edges [(2, 2483521210893573954), (4, 5939904328002), (8, 699816130), (16, 711154), (32, 11318), (64, 238), (128, 34), (5, 2636011652994933615645), (29, 192372668722667997189)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 5, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound9280, SeedFourteen.chiefBound4640, SeedThirteen.chiefBound2320, SeedThirteen.chiefBound1160, SeedThirteen.chiefBound580, SeedThirteen.chiefBound290, SeedThirteen.chiefBound145, ordinaryChiefBound3712, SeedThirteen.chiefBound640, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound18564 : ChiefCostBound 18564 4393299120 :=
  chiefCostBound_edges [(2, 14019440), (4, 452240), (3, 32182130), (7, 539174), (13, 320168), (17, 229484)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 7, 13, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound9282, SeedFourteen.chiefBound4641, SeedThirteen.chiefBound6188, SeedThirteen.chiefBound2652, SeedThirteen.chiefBound1428, SeedThirteen.chiefBound1092, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound18576 : ChiefCostBound 18576 17246481598528 :=
  chiefCostBound_edges [(2, 5320372800), (4, 30880032), (8, 213520), (16, 10816), (3, 11947310929), (9, 57424900), (27, 836875), (43, 3461620856)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 3, 3, 43] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound9288, SeedFourteen.chiefBound4644, SeedFourteen.chiefBound2322, SeedFourteen.chiefBound1161, ordinaryChiefBound6192, chiefBound2064, SeedFourteen.chiefBound688, SeedThirteen.chiefBound432, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound18720 : ChiefCostBound 18720 327077692519592594 :=
  chiefCostBound_edges [(2, 12527431117394), (4, 5824721058), (8, 28330006), (16, 283230), (32, 11394), (3, 354059004385726), (9, 905674224786), (5, 36078450960353), (13, 21950527809873)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 3, 3, 5, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound9360, SeedThirteen.chiefBound4680, SeedThirteen.chiefBound2340, SeedThirteen.chiefBound1170, SeedThirteen.chiefBound585, SeedThirteen.chiefBound6240, SeedThirteen.chiefBound2080, SeedThirteen.chiefBound3744, SeedThirteen.chiefBound1440, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound18816 : ChiefCostBound 18816 7769781667802305590927866387 :=
  chiefCostBound_edges [(2, 295130142947889976595), (4, 662940773996179), (8, 49162977043), (16, 49064091), (32, 435157), (64, 9583), (128, 641), (3, 5075970430004322927088274), (7, 167544013391247811423828), (49, 148569113751820584195)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 3, 7, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound9408, SeedThirteen.chiefBound4704, SeedThirteen.chiefBound2352, SeedThirteen.chiefBound1176, SeedThirteen.chiefBound588, SeedThirteen.chiefBound294, SeedThirteen.chiefBound147, ordinaryChiefBound6272, SeedFourteen.chiefBound2688, SeedThirteen.chiefBound384, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound18876 : ChiefCostBound 18876 19163527374 :=
  chiefCostBound_edges [(2, 64993450), (4, 2097462), (3, 140846641), (11, 334952), (121, 588), (13, 1549301)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 11, 11, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound9438, SeedFourteen.chiefBound4719, chiefBound6292, SeedThirteen.chiefBound1716, SeedThirteen.chiefBound156, SeedThirteen.chiefBound1452, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound18900 : ChiefCostBound 18900 476430451247346 :=
  chiefCostBound_edges [(2, 1379087475010), (4, 14331298206), (3, 141364665432), (9, 332197800), (27, 2120773), (5, 16003902466), (25, 9409920), (7, 30343931459)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 3, 5, 5, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound9450, SeedThirteen.chiefBound4725, SeedThirteen.chiefBound6300, SeedThirteen.chiefBound2100, SeedThirteen.chiefBound700, SeedThirteen.chiefBound3780, SeedThirteen.chiefBound756, SeedThirteen.chiefBound2700, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound18960 : ChiefCostBound 18960 1702336128964 :=
  chiefCostBound_edges [(2, 415774500), (4, 3174764), (8, 16380), (16, 1092), (3, 9697875580), (5, 146316532), (79, 9666652)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 5, 79] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound9480, ordinaryChiefBound4740, ordinaryChiefBound2370, ordinaryChiefBound1185, SeedThirteen.chiefBound6320, ordinaryChiefBound3792, SeedThirteen.chiefBound240, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound19008 : ChiefCostBound 19008 70556796438373921352512 :=
  chiefCostBound_edges [(2, 87930953146911552), (4, 3619714217792), (8, 2095266112), (16, 10924064), (32, 148496), (64, 6464), (3, 13207265775138652369), (9, 19802036778429572), (27, 63814085466251), (11, 15300428566259006168)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 3, 3, 3, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound9504, SeedThirteen.chiefBound4752, SeedThirteen.chiefBound2376, SeedThirteen.chiefBound1188, SeedThirteen.chiefBound594, SeedThirteen.chiefBound297, SeedThirteen.chiefBound6336, SeedThirteen.chiefBound2112, SeedThirteen.chiefBound704, SeedThirteen.chiefBound1728, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound19040 : ChiefCostBound 19040 36210938835844078 :=
  chiefCostBound_edges [(2, 2192553523118), (4, 1030010718), (8, 8152562), (16, 77190), (32, 5146), (5, 2397239922792), (7, 1619165309646), (17, 304402797156)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 5, 7, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound9520, SeedThirteen.chiefBound4760, SeedThirteen.chiefBound2380, SeedThirteen.chiefBound1190, SeedThirteen.chiefBound595, chiefBound3808, SeedThirteen.chiefBound2720, SeedThirteen.chiefBound1120, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound19136 : ChiefCostBound 19136 8407910199192882572 :=
  chiefCostBound_edges [(2, 13146638476236), (4, 1519103980), (8, 1048540), (16, 16652), (32, 252), (64, 36), (13, 197302371705239), (23, 78870369491469)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 13, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound9568, SeedThirteen.chiefBound4784, SeedThirteen.chiefBound2392, SeedThirteen.chiefBound1196, SeedThirteen.chiefBound598, SeedThirteen.chiefBound299, SeedThirteen.chiefBound1472, SeedThirteen.chiefBound832, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound19140 : ChiefCostBound 19140 8625470640 :=
  chiefCostBound_edges [(2, 23026800), (4, 742800), (3, 62946738), (5, 960536), (11, 572114), (29, 152912)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 5, 11, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound9570, SeedFourteen.chiefBound4785, SeedFourteen.chiefBound6380, SeedThirteen.chiefBound3828, SeedThirteen.chiefBound1740, SeedThirteen.chiefBound660, trivial⟩ (by decide +kernel)

end Erdos1160.FiniteRange
