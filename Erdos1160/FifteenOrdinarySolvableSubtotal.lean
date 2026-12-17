module

public import Erdos1160.FifteenOrdinaryChiefBounds20
public import Erdos1160.FiniteRangeSupportedRows
public import Erdos1160.FifteenCandidateOrders
import all Erdos1160.FiniteRangeTransferSieve
import all Erdos1160.SolvableChiefCostCertificate

/-! # The ordinary solvable subtotal for exponent fifteen -/

@[expose] public section

open Finset

namespace Erdos1160.FiniteRange

open SeedThirteen

private def SolvableRowBound (p : ℕ × ℕ) : Prop :=
  0 < p.1 ∧ p.1 ≤ 2 ^ 15 ∧ ChiefCostBound p.1 p.2 ∧ dyadicRowWeight 13 p.1 = 2

private theorem sum_solvable_rows_le (rows : List (ℕ × ℕ)) (hrows : ∀ p ∈ rows, SolvableRowBound p) :
    (∑ n ∈ (rows.map Prod.fst).toFinset,
      dyadicRowWeight 13 n * gWith (fun G => Group.IsSolvable G) n) ≤
      (rows.map (fun p => 2 * p.2)).sum := by
  induction rows with
  | nil => simp
  | cons p rows ih =>
    have hs := hrows p (by simp)
    have ht : ∀ q ∈ rows, SolvableRowBound q := fun q hq => hrows q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.toFinset_cons, List.sum_cons]
    by_cases hm : p.1 ∈ (rows.map Prod.fst).toFinset
    · rw [insert_eq_of_mem hm]
      exact (ih ht).trans (Nat.le_add_left _ _)
    · rw [sum_insert hm, hs.2.2.2]
      have hp := (solvable_le hs.1 hs.2.1).trans (hs.2.2.1 15)
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hp) (ih ht)

def ordinarySolvableRows0 : List (ℕ × ℕ) := [
    (16416, 133728668729499008),
    (16464, 77468980900992714),
    (16500, 424091487214152),
    (16524, 111952363550878358),
    (16560, 41109902888614),
    (16576, 9980972870383506948),
    (16632, 12569445007770),
    (16640, 7129646900580878391634015223858322),
    (16800, 4351688892353959624),
    (16848, 145625232341316328),
    (16896, 179445675451335355955796425326011905393254532),
    (16960, 19597556904116589066),
    (17100, 1312159852776),
    (17136, 29150753312078),
    (17160, 332377074704),
    (17172, 533179349504)]

private theorem ordinarySolvableRows0_sound : ∀ p ∈ ordinarySolvableRows0, SolvableRowBound p := by
  intro p hp
  simp only [ordinarySolvableRows0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, ordinaryChiefBound16416, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound16464, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound16500, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound16524, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound16560, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound16576, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound16632, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound16640, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound16800, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound16848, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound16896, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound16960, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound17100, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound17136, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound17160, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound17172, by decide +kernel⟩

def ordinarySolvableRows1 : List (ℕ × ℕ) := [
    (17220, 11111495728),
    (17248, 58566005084732369),
    (17280, 2346867367950893075873124282992),
    (17340, 47557693646),
    (17360, 16971541664910),
    (17400, 1909138891530),
    (17424, 132096649924484),
    (17472, 275970256553459926340),
    (17556, 4196048016),
    (17600, 7183610218644771408287),
    (17640, 131546008358052),
    (17680, 9980026709798),
    (17784, 23276089566),
    (17820, 783036079779038),
    (17856, 59501100841964411929),
    (17920, 582874962213555474874810834616268631683599780)]

private theorem ordinarySolvableRows1_sound : ∀ p ∈ ordinarySolvableRows1, SolvableRowBound p := by
  intro p hp
  simp only [ordinarySolvableRows1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, ordinaryChiefBound17220, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound17248, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound17280, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound17340, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound17360, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound17400, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound17424, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound17472, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound17556, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound17600, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound17640, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound17680, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound17784, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound17820, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound17856, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound17920, by decide +kernel⟩

def ordinarySolvableRows2 : List (ℕ × ℕ) := [
    (17952, 1611923653055404),
    (18000, 5490805744295329865),
    (18032, 36738473409277),
    (18048, 4294046319350563738407988),
    (18144, 5304539540343306007886),
    (18216, 26326595034),
    (18240, 468545118687357808984),
    (18252, 516120308395),
    (18360, 18251332879386),
    (18468, 121669594555423014),
    (18480, 315084451926352),
    (18560, 44711624553854515613477698),
    (18564, 4393299120),
    (18576, 17246481598528),
    (18720, 327077692519592594),
    (18816, 7769781667802305590927866387)]

private theorem ordinarySolvableRows2_sound : ∀ p ∈ ordinarySolvableRows2, SolvableRowBound p := by
  intro p hp
  simp only [ordinarySolvableRows2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, ordinaryChiefBound17952, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound18000, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound18032, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound18048, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound18144, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound18216, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound18240, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound18252, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound18360, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound18468, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound18480, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound18560, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound18564, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound18576, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound18720, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound18816, by decide +kernel⟩

def ordinarySolvableRows3 : List (ℕ × ℕ) := [
    (18876, 19163527374),
    (18900, 476430451247346),
    (18960, 1702336128964),
    (19008, 70556796438373921352512),
    (19040, 36210938835844078),
    (19136, 8407910199192882572),
    (19140, 8625470640),
    (19200, 6976132270817411135185278912394753123),
    (19320, 616105855856),
    (19344, 505781926236),
    (19404, 1111716466060),
    (19440, 314454234467004107080442),
    (19584, 568257352753282685800660697),
    (19600, 34349179597746548),
    (19656, 15459363341046),
    (19712, 8150655169799405602505255695062378)]

private theorem ordinarySolvableRows3_sound : ∀ p ∈ ordinarySolvableRows3, SolvableRowBound p := by
  intro p hp
  simp only [ordinarySolvableRows3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, ordinaryChiefBound18876, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound18900, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound18960, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound19008, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound19040, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound19136, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound19140, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound19200, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound19320, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound19344, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound19404, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound19440, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound19584, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound19600, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound19656, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound19712, by decide +kernel⟩

def ordinarySolvableRows4 : List (ℕ × ℕ) := [
    (19760, 14226362433390),
    (19800, 140595704772840),
    (19840, 56421377249151651919613132),
    (19968, 239978631361828726442948969202728267447055516),
    (20160, 105569266666588261389926),
    (20196, 95683135490),
    (20280, 2995775522082),
    (20328, 1855332781976),
    (20400, 1580192862797374),
    (20412, 14553496123433668734012654),
    (20416, 11764864621107166296),
    (20448, 419643456893961),
    (20520, 21747954648270),
    (20580, 1746279977941452),
    (20592, 32209439504750),
    (20664, 52932739614)]

private theorem ordinarySolvableRows4_sound : ∀ p ∈ ordinarySolvableRows4, SolvableRowBound p := by
  intro p hp
  simp only [ordinarySolvableRows4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, ordinaryChiefBound19760, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound19800, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound19840, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound19968, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound20160, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound20196, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound20280, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound20328, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound20400, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound20412, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound20416, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound20448, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound20520, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound20580, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound20592, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound20664, by decide +kernel⟩

def ordinarySolvableRows5 : List (ℕ × ℕ) := [
    (20748, 5612918784),
    (20800, 13037536765563213817461),
    (20808, 239699657394),
    (20832, 3509429000209594),
    (20880, 73696244866738),
    (20944, 10634514364334),
    (21000, 58479764990759516),
    (21060, 983646594821140),
    (21120, 3383063815259649559654693392),
    (21168, 101024813675170015),
    (21240, 92305422558),
    (21252, 6575367280),
    (21384, 60188958497841114706),
    (21420, 601834326844),
    (21560, 29004377646414),
    (21600, 1907943911648819181189)]

private theorem ordinarySolvableRows5_sound : ∀ p ∈ ordinarySolvableRows5, SolvableRowBound p := by
  intro p hp
  simp only [ordinarySolvableRows5, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, ordinaryChiefBound20748, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound20800, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound20808, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound20832, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound20880, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound20944, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound21000, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound21060, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound21120, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound21168, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound21240, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound21252, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound21384, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound21420, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound21560, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound21600, by decide +kernel⟩

def ordinarySolvableRows6 : List (ℕ × ℕ) := [
    (21660, 85983491078),
    (21780, 2634500594356),
    (21840, 495752481628560),
    (21888, 676855866627641718590386369),
    (21924, 165364594642),
    (22000, 824446031575379906),
    (22032, 176249240777234804),
    (22080, 810428682860905305740),
    (22176, 336977970307559018),
    (22200, 3693759503666),
    (22264, 62148218233),
    (22308, 30122217860),
    (22356, 144078244420175414),
    (22360, 31689555966),
    (22400, 49659788801106171654213550763),
    (22464, 80496719434813624777648)]

private theorem ordinarySolvableRows6_sound : ∀ p ∈ ordinarySolvableRows6, SolvableRowBound p := by
  intro p hp
  simp only [ordinarySolvableRows6, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, ordinaryChiefBound21660, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound21780, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound21840, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound21888, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound21924, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound22000, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound22032, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound22080, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound22176, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound22200, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound22264, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound22308, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound22356, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound22360, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound22400, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound22464, by decide +kernel⟩

def ordinarySolvableRows7 : List (ℕ × ℕ) := [
    (22500, 299127562832548300884),
    (22560, 7351975114999204),
    (22680, 350146694873556678),
    (22800, 2237946284796004),
    (22896, 25922064635888),
    (22932, 1613058131276),
    (23100, 19045000275348),
    (23112, 17423213632),
    (23184, 58617038112050),
    (23256, 33340230006),
    (23400, 204757452535328),
    (23408, 15176605376646),
    (23436, 190206644270),
    (23520, 11054094030926130362),
    (23616, 111960125373920449609),
    (23712, 2717656645639456)]

private theorem ordinarySolvableRows7_sound : ∀ p ∈ ordinarySolvableRows7, SolvableRowBound p := by
  intro p hp
  simp only [ordinarySolvableRows7, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, ordinaryChiefBound22500, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound22560, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound22680, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound22800, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound22896, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound22932, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound23100, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound23112, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound23184, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound23256, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound23400, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound23408, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound23436, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound23520, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound23616, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound23712, by decide +kernel⟩

def ordinarySolvableRows8 : List (ℕ × ℕ) := [
    (23760, 38198811333680494),
    (23800, 46878944755038),
    (23808, 4024178090295060001818167977858420),
    (23868, 118065322438),
    (23940, 812677178292),
    (24000, 83036724145455512871346234),
    (24024, 465012703920),
    (24108, 55028302682),
    (24192, 2645590784127200030556168196768),
    (24200, 200321719738024),
    (24288, 3155426214056950),
    (24300, 2146823970863208974558),
    (24360, 1126896928976),
    (24480, 554840757027215242),
    (24624, 194631822365409250),
    (24640, 6172793794943933888382)]

private theorem ordinarySolvableRows8_sound : ∀ p ∈ ordinarySolvableRows8, SolvableRowBound p := by
  intro p hp
  simp only [ordinarySolvableRows8, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, ordinaryChiefBound23760, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound23800, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound23808, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound23868, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound23940, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound24000, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound24024, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound24108, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound24192, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound24200, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound24288, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound24300, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound24360, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound24480, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound24624, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound24640, by decide +kernel⟩

def ordinarySolvableRows9 : List (ℕ × ℕ) := [
    (24696, 23217558123973523),
    (24800, 406338533562144771),
    (24864, 5530560872876572),
    (24948, 990772753804444),
    (24960, 5055023142217871078938538046),
    (25080, 774023490416),
    (25088, 3885675678999396605979975564566658944331885970),
    (25200, 232547106416261944),
    (25272, 63820280352116582826),
    (25280, 83826509225937899804),
    (25308, 797702522),
    (25344, 1077364555074190686271580824517459665),
    (25480, 48492541901562),
    (25500, 1717216814156610),
    (25520, 38025296711694),
    (25536, 744780676967033118158)]

private theorem ordinarySolvableRows9_sound : ∀ p ∈ ordinarySolvableRows9, SolvableRowBound p := by
  intro p hp
  simp only [ordinarySolvableRows9, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, ordinaryChiefBound24696, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound24800, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound24864, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound24948, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound24960, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound25080, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound25088, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound25200, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound25272, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound25280, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound25308, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound25344, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound25480, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound25500, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound25520, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound25536, by decide +kernel⟩

def ordinarySolvableRows10 : List (ℕ × ℕ) := [
    (25560, 141230727270),
    (25704, 22600798258926),
    (25740, 692958307228),
    (25760, 102279192631163182),
    (25872, 1861178327402596),
    (25920, 7412179982184637641266720848),
    (26000, 1589628182580088400),
    (26040, 1345969609968),
    (26100, 4495145366416),
    (26112, 423873511018495761175584880379968718694997196),
    (26208, 450835827509030614),
    (26244, 13558765257965913704582224330691815114499226894),
    (26400, 13172876308439410972),
    (26460, 1059556577440822),
    (26496, 948813251875059951716832617),
    (26520, 817791460976)]

private theorem ordinarySolvableRows10_sound : ∀ p ∈ ordinarySolvableRows10, SolvableRowBound p := by
  intro p hp
  simp only [ordinarySolvableRows10, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, ordinaryChiefBound25560, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound25704, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound25740, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound25760, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound25872, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound25920, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound26000, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound26040, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound26100, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound26112, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound26208, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound26244, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound26400, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound26460, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound26496, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound26520, by decide +kernel⟩

def ordinarySolvableRows11 : List (ℕ × ℕ) := [
    (26676, 142154101850),
    (26784, 242983631039880032),
    (26880, 4569809879097504159794977638156341244),
    (26928, 55904967370150),
    (27000, 9521485739677542790),
    (27040, 487143664994036693),
    (27060, 21397053072),
    (27072, 157402001825214501625),
    (27104, 271709217579225969),
    (27144, 48609655026),
    (27200, 36589957537747725433289),
    (27216, 335282339874867130821058),
    (27300, 31616407469400),
    (27360, 706290485276716622),
    (27456, 645280692394553786584),
    (27540, 1503470707966280)]

private theorem ordinarySolvableRows11_sound : ∀ p ∈ ordinarySolvableRows11, SolvableRowBound p := by
  intro p hp
  simp only [ordinarySolvableRows11, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, ordinaryChiefBound26676, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound26784, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound26880, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound26928, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound27000, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound27040, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound27060, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound27072, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound27104, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound27144, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound27200, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound27216, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound27300, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound27360, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound27456, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound27540, by decide +kernel⟩

def ordinarySolvableRows12 : List (ℕ × ℕ) := [
    (27552, 7244722459090864),
    (27600, 4161796282357528),
    (27720, 86831947902716),
    (27840, 1649746211013991687694),
    (27864, 106831212472794),
    (27888, 2797767424846),
    (28000, 5061970261584797287886),
    (28080, 49946797399260626),
    (28160, 1959472690499621491197934163092012968494843760),
    (28224, 535838268920065623757880),
    (28320, 13648977146744128),
    (28380, 24326068000),
    (28392, 4136109019512),
    (28500, 2513202977881424),
    (28512, 6255689527427162259498),
    (28560, 1097264886670480)]

private theorem ordinarySolvableRows12_sound : ∀ p ∈ ordinarySolvableRows12, SolvableRowBound p := by
  intro p hp
  simp only [ordinarySolvableRows12, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, ordinaryChiefBound27552, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound27600, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound27720, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound27840, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound27864, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound27888, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound28000, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound28080, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound28160, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound28224, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound28320, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound28380, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound28392, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound28500, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound28512, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound28560, by decide +kernel⟩

def ordinarySolvableRows13 : List (ℕ × ℕ) := [
    (28620, 505100071694),
    (28704, 4172806462589908),
    (28800, 8793190449599861617440946234462),
    (28860, 21610931040),
    (28980, 1398483062980),
    (29016, 55290772134),
    (29040, 4775630153324194),
    (29120, 11293575062606299795902),
    (29160, 18778944937477163484733469962),
    (29184, 556098818015371103590512668058477693837816036),
    (29376, 105968653081972718773456),
    (29400, 9730459342276940),
    (29484, 1242620288546450),
    (29568, 5372884602373211537253734694),
    (29580, 19228821120),
    (29640, 1054274301072)]

private theorem ordinarySolvableRows13_sound : ∀ p ∈ ordinarySolvableRows13, SolvableRowBound p := by
  intro p hp
  simp only [ordinarySolvableRows13, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, ordinaryChiefBound28620, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound28704, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound28800, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound28860, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound28980, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound29016, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound29040, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound29120, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound29160, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound29184, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound29376, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound29400, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound29484, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound29568, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound29580, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound29640, by decide +kernel⟩

def ordinarySolvableRows14 : List (ℕ × ℕ) := [
    (29700, 1143116829257434),
    (29760, 2040757534890665589268),
    (29808, 238531928169253118),
    (29952, 1332819106245636056791997819109874657),
    (29988, 3150353048764),
    (30000, 474062062358394781215232),
    (30192, 1253800529986),
    (30240, 1044484499899145666774),
    (30360, 1229715169584),
    (30400, 57401016277077089270439),
    (30420, 6517178513056),
    (30576, 2920893368882946),
    (30600, 395475302239104),
    (30624, 5513871394303720),
    (30672, 48920727888032),
    (30780, 1833174161556070)]

private theorem ordinarySolvableRows14_sound : ∀ p ∈ ordinarySolvableRows14, SolvableRowBound p := by
  intro p hp
  simp only [ordinarySolvableRows14, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, ordinaryChiefBound29700, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound29760, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound29808, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound29952, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound29988, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound30000, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound30192, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound30240, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound30360, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound30400, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound30420, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound30576, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound30600, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound30624, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound30672, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound30780, by decide +kernel⟩

def ordinarySolvableRows15 : List (ℕ × ℕ) := [
    (30800, 45578096247832530),
    (30888, 23486892411918),
    (30912, 1307570198850790128850),
    (30996, 354056497210),
    (31000, 9284869230577718),
    (31020, 30968559168),
    (31200, 21271453396052904826),
    (31212, 1490727042479),
    (31248, 129097913341410),
    (31320, 46034816919330),
    (31360, 155452415356015160457218151215),
    (31416, 823030283504),
    (31500, 157394886877184482),
    (31584, 10438113870895882),
    (31680, 218846420290435387732574),
    (31740, 243598323326)]

private theorem ordinarySolvableRows15_sound : ∀ p ∈ ordinarySolvableRows15, SolvableRowBound p := by
  intro p hp
  simp only [ordinarySolvableRows15, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, ordinaryChiefBound30800, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound30888, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound30912, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound30996, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound31000, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound31020, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound31200, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound31212, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound31248, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound31320, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound31360, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound31416, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound31500, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound31584, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound31680, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound31740, by decide +kernel⟩

def ordinarySolvableRows16 : List (ℕ × ℕ) := [
    (31752, 1555853582131590336),
    (31824, 76173161134970),
    (31920, 1557014313856848),
    (32016, 1275627231460),
    (32032, 79295943705727390),
    (32040, 242245137258),
    (32076, 16766972815349486645610902),
    (32120, 104969744238),
    (32136, 1248968196),
    (32200, 136891518063018),
    (32340, 47794217388448),
    (32400, 4363960431875460175046),
    (32604, 9816118560),
    (32640, 10444942447832294789748127458),
    (32736, 6511732448928094),
    (32760, 125583917121348)]

private theorem ordinarySolvableRows16_sound : ∀ p ∈ ordinarySolvableRows16, SolvableRowBound p := by
  intro p hp
  simp only [ordinarySolvableRows16, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, ordinaryChiefBound31752, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound31824, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound31920, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound32016, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound32032, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound32040, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound32076, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound32120, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound32136, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound32200, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound32340, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound32400, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound32604, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound32640, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound32736, by decide +kernel⟩
  · exact ⟨by decide, by decide, ordinaryChiefBound32760, by decide +kernel⟩

def ordinarySolvableRows : List (ℕ × ℕ) :=
  ordinarySolvableRows0 ++
  ordinarySolvableRows1 ++
  ordinarySolvableRows2 ++
  ordinarySolvableRows3 ++
  ordinarySolvableRows4 ++
  ordinarySolvableRows5 ++
  ordinarySolvableRows6 ++
  ordinarySolvableRows7 ++
  ordinarySolvableRows8 ++
  ordinarySolvableRows9 ++
  ordinarySolvableRows10 ++
  ordinarySolvableRows11 ++
  ordinarySolvableRows12 ++
  ordinarySolvableRows13 ++
  ordinarySolvableRows14 ++
  ordinarySolvableRows15 ++
  ordinarySolvableRows16

/-- The orders paid directly by the chief-factor recurrence after removing the exceptional solvable orders. -/
noncomputable def fifteenOrdinarySolvableOrders : Finset ℕ := (ordinarySolvableRows.map Prod.fst).toFinset

set_option maxRecDepth 8192 in
/-- The entire ordinary solvable subtotal consumes one explicit portion of the exponent-fifteen budget. -/
theorem sum_fifteenOrdinarySolvableOrders_le {s : Finset ℕ} (hs : s ⊆ fifteenOrdinarySolvableOrders) :
    (∑ n ∈ s, dyadicRowWeight 13 n * gWith (fun G => Group.IsSolvable G) n) ≤
      42772370479001925133177900206877701179982160306 := by
  refine (sum_le_sum_of_subset hs).trans ((sum_solvable_rows_le ordinarySolvableRows ?_).trans_eq ?_)
  · intro p hp
    simp only [ordinarySolvableRows, List.mem_append, or_assoc] at hp
    rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact ordinarySolvableRows0_sound _ h
    · exact ordinarySolvableRows1_sound _ h
    · exact ordinarySolvableRows2_sound _ h
    · exact ordinarySolvableRows3_sound _ h
    · exact ordinarySolvableRows4_sound _ h
    · exact ordinarySolvableRows5_sound _ h
    · exact ordinarySolvableRows6_sound _ h
    · exact ordinarySolvableRows7_sound _ h
    · exact ordinarySolvableRows8_sound _ h
    · exact ordinarySolvableRows9_sound _ h
    · exact ordinarySolvableRows10_sound _ h
    · exact ordinarySolvableRows11_sound _ h
    · exact ordinarySolvableRows12_sound _ h
    · exact ordinarySolvableRows13_sound _ h
    · exact ordinarySolvableRows14_sound _ h
    · exact ordinarySolvableRows15_sound _ h
    · exact ordinarySolvableRows16_sound _ h
  · decide +kernel

def fifteenExceptionalSolvableOrderList : List ℕ :=
  [17408, 18432, 20480, 21504, 22528, 23040, 24576, 25600, 27648, 28672, 30720, 31744, 32256]

/-- The solvable counts set aside for separate bounds. -/
noncomputable def fifteenExceptionalSolvableOrders : Finset ℕ := fifteenExceptionalSolvableOrderList.toFinset

set_option maxRecDepth 8192 in
private theorem ordinarySolvableRows_orders :
    ordinarySolvableRows.map Prod.fst = fifteenCandidateList.filter (fun n => decide (n ∉ fifteenExceptionalSolvableOrderList)) := by
  decide +kernel

theorem fifteenCandidates_sdiff_exceptionalSolvableOrders :
    fifteenCandidates \ fifteenExceptionalSolvableOrders = fifteenOrdinarySolvableOrders := by
  rw [fifteenOrdinarySolvableOrders, ordinarySolvableRows_orders]
  ext n
  simp only [fifteenCandidates, fifteenExceptionalSolvableOrders, mem_sdiff, List.mem_toFinset,
    List.mem_filter, decide_eq_true_eq]

/-- A supported solvable subtotal beyond the direct chief-factor bound is charged only on the exceptional orders. -/
theorem sum_fifteenCandidateSolvable_le_of_exceptional {s : Finset ℕ} {B : ℕ}
    (hs : s ⊆ fifteenCandidates)
    (hB : (∑ n ∈ s.filter (fun n => n ∈ fifteenExceptionalSolvableOrders),
        dyadicRowWeight 13 n * gWith (fun G => Group.IsSolvable G) n) ≤ B) :
    (∑ n ∈ s, dyadicRowWeight 13 n * gWith (fun G => Group.IsSolvable G) n) ≤
      42772370479001925133177900206877701179982160306 + B := by
  let f (n : ℕ) := dyadicRowWeight 13 n * gWith (fun G => Group.IsSolvable G) n
  let p (n : ℕ) := n ∈ fifteenExceptionalSolvableOrders
  have hsub : s.filter (fun n => ¬ p n) ⊆ fifteenOrdinarySolvableOrders := by
    rw [← fifteenCandidates_sdiff_exceptionalSolvableOrders]
    intro n hn
    obtain ⟨hn, he⟩ := mem_filter.mp hn
    exact mem_sdiff.mpr ⟨hs hn, he⟩
  change ∑ n ∈ s, f n ≤ _
  rw [← sum_filter_add_sum_filter_not s p f, add_comm (∑ n ∈ s.filter p, f n)]
  exact Nat.add_le_add (sum_fifteenOrdinarySolvableOrders_le hsub) hB

end Erdos1160.FiniteRange

/-- info: 'Erdos1160.FiniteRange.sum_fifteenOrdinarySolvableOrders_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.FiniteRange.sum_fifteenOrdinarySolvableOrders_le
