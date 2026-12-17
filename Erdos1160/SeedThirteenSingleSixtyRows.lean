module

public import Erdos1160.SeedThirteenTransferRows
public import Erdos1160.SingleSimpleSixtyRadicalFree
public import Erdos1160.SolvableRadicalChiefFactorFiniteCount
import Erdos1160.Order2400SimpleDivisors
import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.CumulativeTwelveExpandedPrime

public section

open Finset

namespace Erdos1160.SeedThirteen

private abbrev singleSixtyCertificate (n : ℕ) :=
  ∀ m ∈ n.divisors, ¬ sylowNecessary m ∨ m ∣ 2400

private def sixtyTerminals (n : ℕ) : Finset ℕ :=
  (n.gcd 720).divisors.filter fun d => 60 ∣ d

private theorem terminal_mem {n : ℕ} (hn : 0 < n) (hsq : ¬ 60 ^ 2 ∣ n)
    (hc : singleSixtyCertificate n) (G : FiniteGrp.{0}) (hG : Nat.card G = n)
    (hns : ¬ Group.IsSolvable G) :
    Nat.card (G ⧸ solvableRadical G) ∈ sixtyTerminals n := by
  let R := solvableRadical G
  let Q := FiniteGrp.of (G ⧸ R)
  have hd : Nat.card Q ∣ n := hG ▸ R.card_quotient_dvd_card
  have hpos : 1 < Nat.card Q := by
    by_contra! hh
    let : Subsingleton (G ⧸ R) := Finite.card_le_one_iff_subsingleton.mp hh
    exact hns (Group.isSolvable_of_subgroup_quotient R)
  have hbot : solvableRadical Q = ⊥ :=
    quotient_solvableRadical_no_solvable_normal_subgroup G _
      (solvableRadical_normal (G ⧸ solvableRadical G))
      (solvableRadical_isSolvable (G ⧸ solvableRadical G))
  have hs (H : FiniteGrp.{0}) (hi : IsSimpleGroup H) (h : ¬ Group.IsSolvable H)
      (hd : Nat.card H ∣ n) : Nat.card H = 60 := by
    let : IsSimpleGroup H := hi
    exact card_eq_sixty_of_simple_dvd_2400 H h
      ((hc _ (Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩)).resolve_left
        (fun hh => hh (sylowNecessary_of_simple H h)))
  obtain ⟨h60, h720⟩ := sixty_dvd_and_card_dvd_720_of_sq_not_dvd Q hd hsq hs hbot hpos
  have hgcd : n.gcd 720 ≠ 0 := (Nat.gcd_pos_of_pos_right n (by decide : 0 < 720)).ne'
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hd h720, hgcd⟩, h60⟩

def singleSixtyCost (n : ℕ) : ℕ :=
  ∑ d ∈ sixtyTerminals n, 47595033716 * refinedRadicalChiefLiftMultiplier d 8 n

private theorem nonsolvable_le_singleSixtyCost {n : ℕ} (hn : 0 < n) (hu : n ≤ 8192)
    (hsq : ¬ 60 ^ 2 ∣ n) (hc : singleSixtyCertificate n) :
    gWith (fun G => ¬ Group.IsSolvable G) n ≤ singleSixtyCost n := by
  let D := sixtyTerminals n
  have h := Higman.gWith_le_sum_of_order_cover (n := n) (P := fun G => ¬ Group.IsSolvable G)
    (fun i : D => HasSolvableRadicalQuotientOrder i.val)
    (fun G hG hns => ⟨⟨_, terminal_mem hn hsq hc G hG hns⟩, rfl⟩)
  have heq : (∑ i : D, gWith (HasSolvableRadicalQuotientOrder i.val) n) =
      ∑ d ∈ D, gWith (HasSolvableRadicalQuotientOrder d) n :=
    sum_coe_sort D (fun d => gWith (HasSolvableRadicalQuotientOrder d) n)
  rw [heq] at h
  refine h.trans (sum_le_sum fun d hd => ?_)
  obtain ⟨hdiv, h60⟩ := mem_filter.mp (show d ∈ sixtyTerminals n from hd)
  have h720 : d ∣ 720 := (Nat.dvd_of_mem_divisors hdiv).trans (Nat.gcd_dvd_right n 720)
  have hdpos := Nat.pos_of_dvd_of_pos h720 (by decide : 0 < 720)
  have hdlo : 60 ≤ d := Nat.le_of_dvd hdpos h60
  have hdhi : d ≤ 720 := Nat.le_of_dvd (by decide) h720
  exact gWith_radical_quotient_le_of_refined_terminal_cap d 8 n _ _ hn
    (g_le_exponent_ten_cap hdpos (by omega) (by rintro rfl; exact (by decide : ¬60 ∣ 512) h60))
    (by change n ≤ 256 * d; omega) rfl

@[expose] def singleSixtyOrders : Finset ℕ := [5220, 5520, 5700, 6900, 7500].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem sixty_5220 : singleSixtyCertificate 5220 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem sixty_5520 : singleSixtyCertificate 5520 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem sixty_5700 : singleSixtyCertificate 5700 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem sixty_6900 : singleSixtyCertificate 6900 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem sixty_7500 : singleSixtyCertificate 7500 := by decide +kernel

@[expose] def coveredSingleSixtyCap : ℕ → ℕ
  | 5220 => 145640803170960
  | 5520 => 307422034175689920
  | 5700 => 20561054565312000
  | 6900 => 23987896992864000
  | 7500 => 12551211974363141502870000
  | _ => 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem singleSixtyCost_5220 : singleSixtyCost 5220 = 145640803170960 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem singleSixtyCost_5520 : singleSixtyCost 5520 = 307422034175689920 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem singleSixtyCost_5700 : singleSixtyCost 5700 = 20561054565312000 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem singleSixtyCost_6900 : singleSixtyCost 6900 = 23987896992864000 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem singleSixtyCost_7500 : singleSixtyCost 7500 = 12551211974363141502870000 := by decide +kernel

theorem nonsolvable_le_of_mem_singleSixtyOrders {n : ℕ} (hn : n ∈ singleSixtyOrders) :
    gWith (fun G => ¬ Group.IsSolvable G) n ≤ coveredSingleSixtyCap n := by
  simp only [singleSixtyOrders, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · exact (nonsolvable_le_singleSixtyCost (by decide) (by decide) (by decide) sixty_5220).trans_eq singleSixtyCost_5220
  · exact (nonsolvable_le_singleSixtyCost (by decide) (by decide) (by decide) sixty_5520).trans_eq singleSixtyCost_5520
  · exact (nonsolvable_le_singleSixtyCost (by decide) (by decide) (by decide) sixty_5700).trans_eq singleSixtyCost_5700
  · exact (nonsolvable_le_singleSixtyCost (by decide) (by decide) (by decide) sixty_6900).trans_eq singleSixtyCost_6900
  · exact (nonsolvable_le_singleSixtyCost (by decide) (by decide) (by decide) sixty_7500).trans_eq singleSixtyCost_7500

end Erdos1160.SeedThirteen
