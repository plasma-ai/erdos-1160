module

public import Erdos1160.FiniteRangeTransferSieve
public import Erdos1160.FifteenChiefBounds9
import all Erdos1160.SolvableChiefCostCertificate
import all Erdos1160.FiniteRangeTransferSieve

@[expose] public section

namespace Erdos1160.FiniteRange

open SeedThirteen

def chiefSlice0 : List (ℕ × ℕ) := [(8281, 559826780), (8325, 378214848), (8405, 3214077), (8427, 36521), (8505, 13244308498898214), (8575, 10558050528367), (8649, 1645280), (8721, 12238470), (8775, 40067594574), (8855, 50163168), (8883, 23503446), (8925, 2424149840), (9025, 1679467232), (9045, 37387206), (9075, 10761584188), (9135, 112956988)]

private theorem chiefSlice0_sound : ∀ x ∈ chiefSlice0, ChiefCostBound x.1 x.2 := by
  intro x hx
  simp only [chiefSlice0, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact SeedFourteen.chiefBound8281
  · exact SeedFourteen.chiefBound8325
  · exact SeedFourteen.chiefBound8405
  · exact SeedFourteen.chiefBound8427
  · exact SeedFourteen.chiefBound8505
  · exact SeedFourteen.chiefBound8575
  · exact SeedFourteen.chiefBound8649
  · exact SeedFourteen.chiefBound8721
  · exact SeedFourteen.chiefBound8775
  · exact chiefBound8855
  · exact SeedFourteen.chiefBound8883
  · exact SeedFourteen.chiefBound8925
  · exact SeedFourteen.chiefBound9025
  · exact SeedFourteen.chiefBound9045
  · exact SeedFourteen.chiefBound9075
  · exact chiefBound9135

def chiefSlice1 : List (ℕ × ℕ) := [(9261, 4727983243324), (9317, 59991344442), (9375, 343697399445105615275004), (9405, 76919068), (9409, 9410), (9477, 266072245493083734658), (9555, 2641675412), (9633, 5254964), (9747, 129312641), (9765, 131917852), (9801, 274911894668), (10125, 10208988429806117), (10179, 16123062), (10201, 10202), (10241, 145215026), (10395, 16449165136)]

private theorem chiefSlice1_sound : ∀ x ∈ chiefSlice1, ChiefCostBound x.1 x.2 := by
  intro x hx
  simp only [chiefSlice1, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact SeedFourteen.chiefBound9261
  · exact SeedFourteen.chiefBound9317
  · exact SeedFourteen.chiefBound9375
  · exact SeedFourteen.chiefBound9405
  · exact SeedFourteen.chiefBound9409
  · exact SeedFourteen.chiefBound9477
  · exact SeedFourteen.chiefBound9555
  · exact SeedFourteen.chiefBound9633
  · exact SeedFourteen.chiefBound9747
  · exact SeedFourteen.chiefBound9765
  · exact SeedFourteen.chiefBound9801
  · exact SeedFourteen.chiefBound10125
  · exact SeedFourteen.chiefBound10179
  · exact SeedFourteen.chiefBound10201
  · exact SeedFourteen.chiefBound10241
  · exact SeedFourteen.chiefBound10395

def chiefSlice2 : List (ℕ × ℕ) := [(10443, 45257), (10609, 10610), (10647, 403740344), (10731, 11544026), (10935, 7890292332908243816499691964546), (10989, 20286438), (11025, 500416402130), (11109, 15644208), (11163, 48377), (11449, 11450), (11625, 335786957028), (11661, 6742216), (11767, 3392265), (11881, 11882), (11907, 57715721907219884), (11979, 149934731621)]

private theorem chiefSlice2_sound : ∀ x ∈ chiefSlice2, ChiefCostBound x.1 x.2 := by
  intro x hx
  simp only [chiefSlice2, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact SeedFourteen.chiefBound10443
  · exact SeedFourteen.chiefBound10609
  · exact SeedFourteen.chiefBound10647
  · exact SeedFourteen.chiefBound10731
  · exact SeedFourteen.chiefBound10935
  · exact SeedFourteen.chiefBound10989
  · exact SeedFourteen.chiefBound11025
  · exact chiefBound11109
  · exact SeedFourteen.chiefBound11163
  · exact SeedFourteen.chiefBound11449
  · exact SeedFourteen.chiefBound11625
  · exact SeedFourteen.chiefBound11661
  · exact SeedFourteen.chiefBound11767
  · exact SeedFourteen.chiefBound11881
  · exact SeedFourteen.chiefBound11907
  · exact SeedFourteen.chiefBound11979

def chiefSlice3 : List (ℕ × ℕ) := [(12005, 231115783147177570), (12167, 3411273958), (12285, 22107258256), (12321, 2976254), (12375, 9788459847770), (12495, 5011598604), (12615, 34021038), (12675, 25724009312), (12705, 6227250824), (12769, 12770), (12915, 258758332), (12943, 4067807), (13005, 1063898280), (13125, 382292020509920716), (13167, 95236300), (13225, 4909506820)]

private theorem chiefSlice3_sound : ∀ x ∈ chiefSlice3, ChiefCostBound x.1 x.2 := by
  intro x hx
  simp only [chiefSlice3, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact SeedFourteen.chiefBound12005
  · exact SeedFourteen.chiefBound12167
  · exact SeedFourteen.chiefBound12285
  · exact SeedFourteen.chiefBound12321
  · exact SeedFourteen.chiefBound12375
  · exact SeedFourteen.chiefBound12495
  · exact SeedFourteen.chiefBound12615
  · exact SeedFourteen.chiefBound12675
  · exact SeedFourteen.chiefBound12705
  · exact SeedFourteen.chiefBound12769
  · exact chiefBound12915
  · exact SeedFourteen.chiefBound12943
  · exact SeedFourteen.chiefBound13005
  · exact SeedFourteen.chiefBound13125
  · exact SeedFourteen.chiefBound13167
  · exact SeedFourteen.chiefBound13225

def chiefSlice4 : List (ℕ × ℕ) := [(13365, 20540158284064786), (13377, 435249072588), (13467, 58361), (13485, 2578000), (13671, 593013116), (13689, 452031136814), (13875, 553772334606), (13923, 97573180), (14157, 425728236), (14161, 2192605568), (14175, 377279163983019), (14259, 19870418), (14283, 231455693), (14415, 43872598), (14535, 153578428), (14553, 77430320510)]

private theorem chiefSlice4_sound : ∀ x ∈ chiefSlice4, ChiefCostBound x.1 x.2 := by
  intro x hx
  simp only [chiefSlice4, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact SeedFourteen.chiefBound13365
  · exact chiefBound13377
  · exact SeedFourteen.chiefBound13467
  · exact SeedFourteen.chiefBound13485
  · exact SeedFourteen.chiefBound13671
  · exact SeedFourteen.chiefBound13689
  · exact SeedFourteen.chiefBound13875
  · exact chiefBound13923
  · exact chiefBound14157
  · exact SeedFourteen.chiefBound14161
  · exact SeedFourteen.chiefBound14175
  · exact chiefBound14259
  · exact SeedFourteen.chiefBound14283
  · exact SeedFourteen.chiefBound14415
  · exact SeedFourteen.chiefBound14535
  · exact SeedFourteen.chiefBound14553

def chiefSlice5 : List (ℕ × ℕ) := [(14641, 46332646635277938), (14739, 16432068934), (14875, 8671099760606), (14945, 1357430282), (15015, 1591141288), (15123, 65537), (15125, 36543796948387), (15129, 4239530), (15225, 10049994920), (15309, 8492090307728198513387594592526), (15379, 274861834410), (15435, 38406412605838), (15561, 120079932), (15625, 92519959453754203439331213378921876), (15795, 25028512798286952), (15895, 843423682)]

private theorem chiefSlice5_sound : ∀ x ∈ chiefSlice5, ChiefCostBound x.1 x.2 := by
  intro x hx
  simp only [chiefSlice5, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact SeedFourteen.chiefBound14641
  · exact SeedFourteen.chiefBound14739
  · exact SeedFourteen.chiefBound14875
  · exact SeedFourteen.chiefBound14945
  · exact SeedFourteen.chiefBound15015
  · exact SeedFourteen.chiefBound15123
  · exact SeedFourteen.chiefBound15125
  · exact SeedFourteen.chiefBound15129
  · exact SeedFourteen.chiefBound15225
  · exact SeedFourteen.chiefBound15309
  · exact SeedFourteen.chiefBound15379
  · exact SeedFourteen.chiefBound15435
  · exact SeedFourteen.chiefBound15561
  · exact chiefBound15625
  · exact SeedFourteen.chiefBound15795
  · exact chiefBound15895

def chiefSlice6 : List (ℕ × ℕ) := [(15903, 23679830), (15939, 140298700), (15987, 69281), (16065, 37280532112), (16129, 16130), (16245, 1789779932), (16335, 166746591870), (16428, 98394517), (16641, 5007140), (16660, 455252012486), (16720, 9030635318414), (16807, 23008941160250081760822190), (16820, 6748417487), (16875, 21253035730903716843), (16900, 2479768685866), (16928, 494797642567538)]

private theorem chiefSlice6_sound : ∀ x ∈ chiefSlice6, ChiefCostBound x.1 x.2 := by
  intro x hx
  simp only [chiefSlice6, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chiefBound15903
  · exact SeedFourteen.chiefBound15939
  · exact SeedFourteen.chiefBound15987
  · exact SeedFourteen.chiefBound16065
  · exact SeedFourteen.chiefBound16129
  · exact SeedFourteen.chiefBound16245
  · exact SeedFourteen.chiefBound16335
  · exact chiefBound16428
  · exact chiefBound16641
  · exact chiefBound16660
  · exact chiefBound16720
  · exact chiefBound16807
  · exact chiefBound16820
  · exact chiefBound16875
  · exact chiefBound16900
  · exact chiefBound16928

def chiefSlice7 : List (ℕ × ℕ) := [(16940, 544763564210), (17161, 17162), (17325, 391584905812), (17328, 3249951903235), (17496, 179256084805120242741441613860609750), (17500, 21348585334949047048), (17576, 27918488018296), (17664, 1815248537272865583904739193236756), (17672, 356714146), (17689, 3945947606), (17836, 37561210634068), (17956, 21744734), (18200, 19055123139798), (18225, 4254559617509726715399998), (18496, 59764599895573769826), (18768, 410967699496)]

private theorem chiefSlice7_sound : ∀ x ∈ chiefSlice7, ChiefCostBound x.1 x.2 := by
  intro x hx
  simp only [chiefSlice7, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chiefBound16940
  · exact chiefBound17161
  · exact chiefBound17325
  · exact chiefBound17328
  · exact chiefBound17496
  · exact chiefBound17500
  · exact chiefBound17576
  · exact chiefBound17664
  · exact chiefBound17672
  · exact chiefBound17689
  · exact chiefBound17836
  · exact chiefBound17956
  · exact chiefBound18200
  · exact chiefBound18225
  · exact chiefBound18496
  · exact chiefBound18768

def chiefSlice8 : List (ℕ × ℕ) := [(18769, 18770), (18920, 23752912638), (18928, 48709212784371), (19000, 1540516384731194), (19012, 4609954169), (19044, 4861524152), (19208, 54866687263050703630), (19220, 9878329989), (19321, 19322), (19360, 157129124294091555), (19375, 168365260817885656), (19652, 2764188308132), (19773, 574455427477), (19872, 164232292229531424), (19881, 6856784), (20000, 7864525521658723321140204)]

private theorem chiefSlice8_sound : ∀ x ∈ chiefSlice8, ChiefCostBound x.1 x.2 := by
  intro x hx
  simp only [chiefSlice8, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chiefBound18769
  · exact chiefBound18920
  · exact chiefBound18928
  · exact chiefBound19000
  · exact chiefBound19012
  · exact chiefBound19044
  · exact chiefBound19208
  · exact chiefBound19220
  · exact chiefBound19321
  · exact chiefBound19360
  · exact chiefBound19375
  · exact chiefBound19652
  · exact chiefBound19773
  · exact chiefBound19872
  · exact chiefBound19881
  · exact chiefBound20000

def chiefSlice9 : List (ℕ × ℕ) := [(20007, 110427656366), (20020, 159920268696), (20164, 27281910), (20172, 144769781), (20184, 5112877131), (20216, 110343897457), (20300, 1216882370258), (20384, 95836813323448151), (20449, 2574245408), (20475, 606533868688), (20736, 230734244991848255712480616928784000782718), (20976, 511380708190), (21025, 18427565422), (21125, 118409788016605), (21160, 239317070503), (21280, 52690316358219358)]

private theorem chiefSlice9_sound : ∀ x ∈ chiefSlice9, ChiefCostBound x.1 x.2 := by
  intro x hx
  simp only [chiefSlice9, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chiefBound20007
  · exact chiefBound20020
  · exact chiefBound20164
  · exact chiefBound20172
  · exact chiefBound20184
  · exact chiefBound20216
  · exact chiefBound20300
  · exact chiefBound20384
  · exact chiefBound20449
  · exact chiefBound20475
  · exact chiefBound20736
  · exact chiefBound20976
  · exact chiefBound21025
  · exact chiefBound21125
  · exact chiefBound21160
  · exact chiefBound21280

def chiefSlice10 : List (ℕ × ℕ) := [(21296, 19819653431679350), (21316, 30417950), (21609, 1809213049046278994), (21632, 175257812502878243823711290), (21824, 14750772042594594290), (21904, 793648681930), (21952, 1304698825752782381485850), (22113, 29867037596492798), (22188, 173364469), (22201, 22202), (22275, 806218597583907), (22472, 568143130), (22540, 1298416409282), (22704, 878567226346), (22707, 487165151), (22743, 2138634884)]

private theorem chiefSlice10_sound : ∀ x ∈ chiefSlice10, ChiefCostBound x.1 x.2 := by
  intro x hx
  simp only [chiefSlice10, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chiefBound21296
  · exact chiefBound21316
  · exact chiefBound21609
  · exact chiefBound21632
  · exact chiefBound21824
  · exact chiefBound21904
  · exact chiefBound21952
  · exact chiefBound22113
  · exact chiefBound22188
  · exact chiefBound22201
  · exact chiefBound22275
  · exact chiefBound22472
  · exact chiefBound22540
  · exact chiefBound22704
  · exact chiefBound22707
  · exact chiefBound22743

def chiefSlice11 : List (ℕ × ℕ) := [(22801, 22802), (22869, 213954575598), (22984, 63933941257), (23064, 6543631803), (23104, 129839151067888995834), (23120, 188352049687753), (23188, 371239850), (23232, 2409300218774353977123), (23276, 3918486935), (23296, 13812772295616360396039379421013276), (23328, 1105598299998370596301530117867270), (23409, 1101097617482), (23548, 8726478349), (23625, 10082963697099306), (23660, 1672345048034), (23716, 3149482887850)]

private theorem chiefSlice11_sound : ∀ x ∈ chiefSlice11, ChiefCostBound x.1 x.2 := by
  intro x hx
  simp only [chiefSlice11, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chiefBound22801
  · exact chiefBound22869
  · exact chiefBound22984
  · exact chiefBound23064
  · exact chiefBound23104
  · exact chiefBound23120
  · exact chiefBound23188
  · exact chiefBound23232
  · exact chiefBound23276
  · exact chiefBound23296
  · exact chiefBound23328
  · exact chiefBound23409
  · exact chiefBound23548
  · exact chiefBound23625
  · exact chiefBound23660
  · exact chiefBound23716

def chiefSlice12 : List (ℕ × ℕ) := [(23980, 2477563058), (24025, 27054228332), (24276, 63391142400), (24320, 26361076993456016427473234286207720), (24336, 282759339920086), (24389, 17270411848), (24500, 47654432359978425), (24649, 24650), (24752, 16614321186318), (24964, 41465222), (24975, 416577924846), (25000, 7657503630694798159929187908), (25281, 10556270), (25392, 8757598157267), (25432, 106122523987), (25792, 22627477907421411012)]

private theorem chiefSlice12_sound : ∀ x ∈ chiefSlice12, ChiefCostBound x.1 x.2 := by
  intro x hx
  simp only [chiefSlice12, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chiefBound23980
  · exact chiefBound24025
  · exact chiefBound24276
  · exact chiefBound24320
  · exact chiefBound24336
  · exact chiefBound24389
  · exact chiefBound24500
  · exact chiefBound24649
  · exact chiefBound24752
  · exact chiefBound24964
  · exact chiefBound24975
  · exact chiefBound25000
  · exact chiefBound25281
  · exact chiefBound25392
  · exact chiefBound25432
  · exact chiefBound25792

def chiefSlice13 : List (ℕ × ℕ) := [(25921, 11087990570), (25947, 607907621), (25992, 374537058876), (26068, 128760415334290), (26136, 105822542953539), (26180, 370323684552), (26325, 1124509361653707), (26364, 29110412090646), (26508, 243151637), (26569, 26570), (26600, 69128609942322), (26620, 674603086352340), (26656, 225211044242233211), (26896, 1432403252594), (26912, 1815594575357210), (27225, 5504482165234)]

private theorem chiefSlice13_sound : ∀ x ∈ chiefSlice13, ChiefCostBound x.1 x.2 := by
  intro x hx
  simp only [chiefSlice13, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chiefBound25921
  · exact chiefBound25947
  · exact chiefBound25992
  · exact chiefBound26068
  · exact chiefBound26136
  · exact chiefBound26180
  · exact chiefBound26325
  · exact chiefBound26364
  · exact chiefBound26508
  · exact chiefBound26569
  · exact chiefBound26600
  · exact chiefBound26620
  · exact chiefBound26656
  · exact chiefBound26896
  · exact chiefBound26912
  · exact chiefBound27225

def chiefSlice14 : List (ℕ × ℕ) := [(27436, 8048682246386), (27440, 3596572408766770292), (27500, 113867529759829577680), (27556, 50344830), (27744, 30511812170943219), (27776, 101793309831355502683346486), (27783, 127923308778025795), (27848, 862292842), (27889, 27890), (28120, 44078965182), (28125, 400947465907318752257475048), (28196, 1124934122), (28431, 10766770611314974681145263512178), (28561, 669377432932752116), (28812, 92232213888770662898), (28880, 421698086481163)]

private theorem chiefSlice14_sound : ∀ x ∈ chiefSlice14, ChiefCostBound x.1 x.2 := by
  intro x hx
  simp only [chiefSlice14, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chiefBound27436
  · exact chiefBound27440
  · exact chiefBound27500
  · exact chiefBound27556
  · exact chiefBound27744
  · exact chiefBound27776
  · exact chiefBound27783
  · exact chiefBound27848
  · exact chiefBound27889
  · exact chiefBound28120
  · exact chiefBound28125
  · exact chiefBound28196
  · exact chiefBound28431
  · exact chiefBound28561
  · exact chiefBound28812
  · exact chiefBound28880

def chiefSlice15 : List (ℕ × ℕ) := [(28899, 1434773864), (28900, 17055874153830), (29241, 1655554302596), (29260, 534797427744), (29403, 195919283684276552), (29584, 1886302201546), (29624, 313481961877), (29768, 981994634), (29791, 27541273054), (29929, 29930), (30272, 46325999533370714822), (30276, 15013989386), (30324, 113393176040), (30375, 20937119739221208258110), (30492, 3837830208804), (30625, 220271702298794736200)]

private theorem chiefSlice15_sound : ∀ x ∈ chiefSlice15, ChiefCostBound x.1 x.2 := by
  intro x hx
  simp only [chiefSlice15, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chiefBound28899
  · exact chiefBound28900
  · exact chiefBound29241
  · exact chiefBound29260
  · exact chiefBound29403
  · exact chiefBound29584
  · exact chiefBound29624
  · exact chiefBound29768
  · exact chiefBound29791
  · exact chiefBound29929
  · exact chiefBound30272
  · exact chiefBound30276
  · exact chiefBound30324
  · exact chiefBound30375
  · exact chiefBound30492
  · exact chiefBound30625

def chiefSlice16 : List (ℕ × ℕ) := [(30752, 2653171604280450), (30940, 585446786064), (30976, 153737848653567276723038228442656682), (31104, 317443064075328062893067510807708533554), (31329, 15608852), (31460, 2386628515550), (31684, 66251262), (31941, 422875453406), (31944, 1585896951943538), (32000, 3072188016867529934796602553439359053408), (32041, 32042), (32193, 5167259156), (32368, 309493447132247), (32448, 6217475398992824256515), (32500, 228150850554966150544), (32512, 449926110083000757893033559752319)]

private theorem chiefSlice16_sound : ∀ x ∈ chiefSlice16, ChiefCostBound x.1 x.2 := by
  intro x hx
  simp only [chiefSlice16, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chiefBound30752
  · exact chiefBound30940
  · exact chiefBound30976
  · exact chiefBound31104
  · exact chiefBound31329
  · exact chiefBound31460
  · exact chiefBound31684
  · exact chiefBound31941
  · exact chiefBound31944
  · exact chiefBound32000
  · exact chiefBound32041
  · exact chiefBound32193
  · exact chiefBound32368
  · exact chiefBound32448
  · exact chiefBound32500
  · exact chiefBound32512

def chiefSlice17 : List (ℕ × ℕ) := [(32761, 32762)]

private theorem chiefSlice17_sound : ∀ x ∈ chiefSlice17, ChiefCostBound x.1 x.2 := by
  intro x hx
  simp only [chiefSlice17, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · exact chiefBound32761

def certifiedChiefCaps : List (ℕ × ℕ) := chiefSlice0 ++ chiefSlice1 ++ chiefSlice2 ++ chiefSlice3 ++ chiefSlice4 ++ chiefSlice5 ++ chiefSlice6 ++ chiefSlice7 ++ chiefSlice8 ++ chiefSlice9 ++ chiefSlice10 ++ chiefSlice11 ++ chiefSlice12 ++ chiefSlice13 ++ chiefSlice14 ++ chiefSlice15 ++ chiefSlice16 ++ chiefSlice17

theorem solvableCost_le_of_lookup {n z : ℕ} (he : certifiedChiefCaps.lookup n = some z) :
    solvableCost 15 n ≤ z := by
  obtain ⟨l, r, h, _⟩ := List.lookup_eq_some_iff.mp he
  have hm : (n, z) ∈ certifiedChiefCaps := by simp [h]
  simp only [certifiedChiefCaps, List.mem_append, or_assoc] at hm
  rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact chiefSlice0_sound _ h 15
  · exact chiefSlice1_sound _ h 15
  · exact chiefSlice2_sound _ h 15
  · exact chiefSlice3_sound _ h 15
  · exact chiefSlice4_sound _ h 15
  · exact chiefSlice5_sound _ h 15
  · exact chiefSlice6_sound _ h 15
  · exact chiefSlice7_sound _ h 15
  · exact chiefSlice8_sound _ h 15
  · exact chiefSlice9_sound _ h 15
  · exact chiefSlice10_sound _ h 15
  · exact chiefSlice11_sound _ h 15
  · exact chiefSlice12_sound _ h 15
  · exact chiefSlice13_sound _ h 15
  · exact chiefSlice14_sound _ h 15
  · exact chiefSlice15_sound _ h 15
  · exact chiefSlice16_sound _ h 15
  · exact chiefSlice17_sound _ h 15

end Erdos1160.FiniteRange
