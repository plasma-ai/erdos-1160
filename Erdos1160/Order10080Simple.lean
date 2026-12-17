module

public import Erdos1160.Order10080CentralizerMarks
public import Erdos1160.Order10080SevenNormalizer
public import Erdos1160.InvolutionPrimeOrderParity
import Erdos1160.Order1680SimpleNormalizers
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # No simple group of order 10080 -/

@[expose] public section

open Subgroup

namespace Erdos1160.Order10080

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

variable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]

omit [Finite G] in
/-- A maximal proper subgroup containing the normalizer action on a nontrivial
proper mark is itself the mark's normalizer. -/
private theorem mark_normalizer_eq {N W : Subgroup G} (hN : IsCoatom N)
    (hW : 1 < Nat.card W) (hw : Nat.card W < Nat.card G)
    (hle : N ≤ normalizer (W : Set G)) : normalizer (W : Set G) = N := by
  apply le_antisymm _ hle
  by_contra he
  have ht := hN.2 _ (lt_of_le_not_ge hle he)
  let : W.Normal := normalizer_eq_top_iff.mp ht
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal W with h | h
  · rw [h,card_bot] at hW
    omega
  · rw [h,card_top] at hw
    omega

private theorem unique_seven_in_involution_centralizer (hg : Nat.card G = 10080)
    (hs : Nat.card (Sylow 7 G) = 120) (P : Sylow 7 G) (t : G) (ht : orderOf t = 2)
    (hD : centralizer ({t} : Set G) = normalizer (P : Set G)) : False := by
  let D := centralizer ({t} : Set G)
  have hN := (normalizer (P : Set G)).card_mul_index
  rw [← P.card_eq_index_normalizer,hs,hg] at hN
  have hDcard : Nat.card D = 84 := by change Nat.card (centralizer ({t} : Set G)) = 84; rw [hD]; omega
  have hPD : P.toSubgroup ≤ D := P.le_normalizer.trans hD.ge
  let R := P.subtype hPD
  let : R.toSubgroup.Normal := (normal_subgroupOf_iff_le_normalizer hPD).mpr hD.le
  let _ := Sylow.unique_of_normal R inferInstance
  have hcount : Nat.card (Sylow 7 D) = 1 := Nat.card_unique
  have h7 (S : Sylow 7 G) : Nat.card S = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul S (a := 1) (k := 1440) hg (by decide)).1
  have hd7 (S : Sylow 7 D) : Nat.card S = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul S (a := 1) (k := 12) hDcard (by decide)).1
  have h := involution_centralizer_prime_order_mod_four (by omega : 2 < Nat.card G) 7 t
    (ht ▸ pow_orderOf_eq_one t)
  change Nat.card {x : D // orderOf x = 7} ≡ Nat.card {x : G // orderOf x = 7} [MOD 4] at h
  rw [Nat.le_antisymm (card_prime_order_elements_le_sylow_mul hd7) (sylow_card_mul_pred_le_card_orderOf hd7),
    Nat.le_antisymm (card_prime_order_elements_le_sylow_mul h7) (sylow_card_mul_pred_le_card_orderOf h7),
    hcount,hs] at h
  exact (by decide : ¬ 1 * (7 - 1) ≡ 120 * (7 - 1) [MOD 4]) h

private theorem impossible_two_mark (hg : Nat.card G = 10080) (hs : Nat.card (Sylow 7 G) = 120)
    (P : Sylow 7 G) (W : Subgroup G) (hW : Nat.card W = 2)
    (he : normalizer (W : Set G) = normalizer (P : Set G)) : False := by
  let : IsCyclic W := isCyclic_of_prime_card hW
  have hau : Nat.card (MulAut W) = 1 := by rw [IsCyclic.card_mulAut,hW]; decide
  let : Subsingleton (MulAut W) := Finite.card_le_one_iff_subsingleton.mp hau.le
  obtain ⟨t,ht⟩ := exists_prime_orderOf_dvd_card' (G := W) 2 (by rw [hW])
  have ht' := (Subgroup.orderOf_coe t).trans ht
  have hgen : zpowers (t : G) = W := eq_of_le_of_card_ge (zpowers_le.mpr t.property)
    (by rw [Nat.card_zpowers,ht',hW])
  have hD : centralizer ({(t : G)} : Set G) = centralizer (W : Set G) := by
    calc
      _ = centralizer ((zpowers (t : G) : Subgroup G) : Set G) := by rw [zpowers_eq_closure,centralizer_closure]
      _ = _ := congrArg (fun U : Subgroup G => centralizer (U : Set G)) hgen
  apply unique_seven_in_involution_centralizer hg hs P t ht'
  rw [hD,← he]
  apply le_antisymm (centralizer_le_normalizer _)
  intro g hg'
  let y : normalizer (W : Set G) := ⟨g,hg'⟩
  have hy : y ∈ W.normalizerMonoidHom.ker := MonoidHom.mem_ker.mpr (Subsingleton.elim _ _)
  rwa [W.normalizerMonoidHom_ker] at hy

theorem false_of_simple (hg : Nat.card G = 10080) (hns : ¬ Group.IsSolvable G) : False := by
  let P : Sylow 7 G := default
  have hs := seven_sylows hg hns
  have hN := maximal_normalizer hg hs P
  have hn := (normalizer (P : Set G)).card_mul_index
  rw [← P.card_eq_index_normalizer,hs,hg] at hn
  have h84 : Nat.card (normalizer (P : Set G)) = 84 := by omega
  have hp : Nat.card P = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 1440) hg (by decide)).1
  obtain ⟨hm,hd,hgt⟩ := order1680_prime_sylow_centralizer_arithmetic hns P hp
  rw [h84] at hm
  have hc : ∀ d ∈ (6 : ℕ).divisors, 1 < d → d = 6 ∨ d = 3 ∨ d = 2 := by decide
  rcases hc _ (Nat.mem_divisors.mpr ⟨hd,by decide⟩) hgt with h | h | h
  · rw [h] at hm
    obtain ⟨W,hW,hNW⟩ := exists_normalized_mark P.toSubgroup hp (q := 2) (a := 1) (b := 7) (c := 14)
      (by change Nat.card (centralizer (P : Set G)) = 14; omega) (by decide) (by decide) (by decide +kernel)
    exact impossible_two_mark hg hs P W hW (mark_normalizer_eq hN (by omega) (by omega) hNW)
  · rw [h] at hm
    obtain ⟨W,hW,hNW⟩ := exists_normalized_mark P.toSubgroup hp (q := 2) (a := 2) (b := 7) (c := 28)
      (by change Nat.card (centralizer (P : Set G)) = 28; omega) (by decide) (by decide) (by decide +kernel)
    have h8 := next_prime_power_dvd_normalizer W Nat.prime_two (a := 2) hW (by rw [hg]; decide)
    rw [mark_normalizer_eq hN (by omega) (by omega) hNW,h84] at h8
    exact (by decide : ¬ 2^(2+1) ∣ 84) h8
  · rw [h] at hm
    obtain ⟨W,hW,hNW⟩ := exists_normalized_mark P.toSubgroup hp (q := 3) (a := 1) (b := 14) (c := 42)
      (by change Nat.card (centralizer (P : Set G)) = 42; omega) (by decide) (by decide) (by decide +kernel)
    have h9 := next_prime_power_dvd_normalizer W Nat.prime_three (a := 1) hW (by rw [hg]; decide)
    rw [mark_normalizer_eq hN (by omega) (by omega) hNW,h84] at h9
    exact (by decide : ¬ 3^(1+1) ∣ 84) h9

end Erdos1160.Order10080

namespace Erdos1160.SeedFourteen

theorem gWith_order10080_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 10080 = 0 := by
  have h : {G : FiniteGrp.{0} | Nat.card G = 10080 ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hg,hs⟩
    let : IsSimpleGroup G := hs
    apply Order10080.false_of_simple hg
    intro hsol
    let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr hsol)
    have hd := (Nat.dvd_prime (IsSimpleGroup.prime_card (α := G))).mp (hg ▸ (by decide : 2 ∣ 10080))
    rw [hg] at hd
    omega
  simp [gWith,h]

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.gWith_order10080_simple_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.gWith_order10080_simple_eq_zero
