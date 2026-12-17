module

public import Erdos1160.Order12096SevenLocal
import Erdos1160.SeedThirteenPrimeSocleDivisors
import Erdos1160.SharedSylowPrimeIndex
import Erdos1160.OrderOneHundredEightNormalKlein
import Mathlib.GroupTheory.IndexNormal

/-! # A seven-free subgroup of index at most 56 at order 12096 -/

@[expose] public section

open Subgroup Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem enlarge_order108_normal_klein (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 12096) (hns : ¬ Group.IsSolvable G) (N : Subgroup G)
    (hN : Nat.card N = 108) (T : Subgroup N) (hTn : T.Normal) (hT : Nat.card T = 4) :
    ∃ M : Subgroup G, ¬ 7 ∣ Nat.card M ∧ M.index ≤ 56 := by
  classical
  let : T.Normal := hTn
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := T.map N.subtype
  let M := Subgroup.normalizer (K : Set G)
  have hKN : K ≤ N := Subgroup.map_subtype_le T
  have hK : Nat.card K = 4 := (Subgroup.card_map_of_injective N.subtype_injective).trans hT
  have hNM : N ≤ M := by
    apply (Subgroup.normal_subgroupOf_iff_le_normalizer hKN).mp
    change ((T.map N.subtype).comap N.subtype).Normal
    rw [Subgroup.comap_map_eq_self_of_injective N.subtype_injective]
    infer_instance
  have hKp : IsPGroup 2 K := IsPGroup.of_card (n := 2) hK
  obtain ⟨U, hKU⟩ := hKp.exists_le_sylow
  have hU : Nat.card U = 64 :=
    (sylow_card_index_of_card_eq_prime_pow_mul U (a := 6) (k := 189) hG (by decide)).1
  let K' := K.subgroupOf (U : Subgroup G)
  have hK' : Nat.card K' = 4 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKU).toEquiv).trans hK
  have hproper : K' < ⊤ := lt_of_le_of_ne le_top (fun h => by
    rw [h, Subgroup.card_top, hU] at hK'
    omega)
  let : Group.IsNilpotent U := U.isPGroup'.isNilpotent
  let V := Subgroup.normalizer (K' : Set U)
  have hlarge : 4 < Nat.card V := by
    rw [← hK']
    exact Subgroup.card_lt_of_lt (Group.normalizerCondition_of_isNilpotent K' hproper)
  obtain ⟨a, ha⟩ := (U.isPGroup'.to_subgroup V).exists_card_eq
  have ha3 : 3 ≤ a := by
    by_contra! h
    have hp : 2 ^ a ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [ha] at hlarge
    omega
  have h8 : 8 ∣ Nat.card V := ha ▸ pow_dvd_pow 2 ha3
  have hVle : V ≤ M.subgroupOf (U : Subgroup G) :=
    le_of_eq (Subgroup.subgroupOf_normalizer_eq hKU).symm
  have hdV := Subgroup.card_dvd_of_le (Subgroup.map_le_iff_le_comap.mpr hVle :
    V.map (U : Subgroup G).subtype ≤ M)
  rw [Subgroup.card_map_of_injective (U : Subgroup G).subtype_injective] at hdV
  have h7 := order12096_seven_free_small_normalizer G hG hns K (by rw [hK]; decide)
  have h108 : 108 ∣ Nat.card M := hN ▸ card_dvd_of_le hNM
  have h216 := Nat.lcm_dvd h108 (h8.trans hdV)
  change 216 ∣ Nat.card M at h216
  have hl := Nat.le_of_dvd Nat.card_pos h216
  have he := (Nat.mul_le_mul_right M.index hl).trans_eq (M.card_mul_index.trans hG)
  exact ⟨M,h7,by omega⟩

theorem order12096_exists_seven_free_small_index (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 12096) (hns : ¬ Group.IsSolvable G) :
    ∃ H : Subgroup G, ¬ 7 ∣ Nat.card H ∧ H.index ≤ 56 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hP (P : Sylow 3 G) : Nat.card P = 27 ∧ P.index = 448 :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) hG (by decide)
  let P₀ : Sylow 3 G := default
  let N := normalizer (P₀ : Set G)
  have hn7 := order12096_seven_free_small_normalizer G hG hns P₀.toSubgroup (by rw [(hP _).1]; decide)
  have hn := N.card_mul_index
  rw [← P₀.card_eq_index_normalizer,hG] at hn
  have hd : Nat.card (Sylow 3 G) ∣ 448 := (hP P₀).2 ▸ P₀.card_dvd_index
  have ht : ∀ d ∈ (448 : ℕ).divisors, d ≡ 1 [MOD 3] → ¬ 7 ∣ 12096 / d →
      d ≤ 56 ∨ ¬ 3 ^ 2 ∣ d - 1 := by decide +kernel
  have hNN : Nat.card N = 12096 / Nat.card (Sylow 3 G) := by
    rw [← hn, Nat.mul_div_cancel _ Nat.card_pos]
  rcases ht _ (Nat.mem_divisors.mpr ⟨hd,by decide⟩) (card_sylow_modEq_one _ _) (hNN ▸ hn7) with he | he
  · exact ⟨N, hn7, P₀.card_eq_index_normalizer ▸ he⟩
  obtain ⟨P, Q, hpq, hs⟩ := exists_shared_sylow_subgroup_of_count (p := 3) (u := 27) (v := 9)
    (fun P => (hP P).1) (by decide) he (by decide +kernel)
  let L := P.toSubgroup ⊓ Q.toSubgroup
  let H := normalizer (L : Set G)
  have hL : Nat.card L = 9 := hs
  have hle (S : Sylow 3 G) (hS : L ≤ S) : S.toSubgroup ≤ H := by
    let B := L.subgroupOf S.toSubgroup
    have hB : Nat.card B = 9 := (Nat.card_congr (subgroupOfEquivOfLe hS).toEquiv).trans hL
    have hi : B.index = (Nat.card S).minFac := by
      rw [index_eq_card_div, hB, (hP S).1]
      decide +kernel
    exact (normal_subgroupOf_iff_le_normalizer hS).mp (normal_of_index_eq_minFac_card hi)
  have hPH := hle P inf_le_left
  have hQH := hle Q inf_le_right
  have hproper : H ≠ ⊤ := by
    intro he
    let : L.Normal := normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal L with he | he
    · rw [he, card_bot] at hL
      contradiction
    · rw [he, card_top, hG] at hL
      contradiction
  let U := P.subtype hPH
  let V := Q.subtype hQH
  let : Nontrivial (Sylow 3 H) := ⟨⟨U,V, fun he => hpq (Sylow.subtype_injective he)⟩⟩
  have hcount : 1 < Nat.card (Sylow 3 H) := Finite.one_lt_card
  have hmod := card_sylow_modEq_one 3 H
  have hU : Nat.card U = 27 := (Nat.card_congr (subgroupOfEquivOfLe hPH).toEquiv).trans (hP P).1
  have hdiv := U.card_dvd_index
  rw [index_eq_card_div, hU] at hdiv
  have hbig : 108 ≤ Nat.card H := by
    have hh : 4 ≤ Nat.card (Sylow 3 H) := by
      have hz : 3 ∣ Nat.card (Sylow 3 H) - 1 := hmod.symm.dvd'
      omega
    have hidx := (Nat.le_of_dvd (Nat.pos_of_ne_zero U.toSubgroup.index_ne_zero_of_finite) U.card_dvd_index)
    have hm := U.toSubgroup.card_mul_index
    rw [hU] at hm
    omega
  have h7 := order12096_seven_free_small_normalizer G hG hns L (by rw [hL]; decide)
  by_cases h216 : 216 ≤ Nat.card H
  · have he := (Nat.mul_le_mul_right H.index h216).trans_eq (H.card_mul_index.trans hG)
    exact ⟨H,h7,by omega⟩
  have hdH := H.card_subgroup_dvd_card
  rw [hG] at hdH
  have h27 : 27 ∣ Nat.card H := hU ▸ U.toSubgroup.card_subgroup_dvd_card
  have htest : ∀ d ∈ socleFactoredDivisors 12096, 108 ≤ d → d < 216 → 27 ∣ d → ¬ 7 ∣ d → d = 108 := by decide +kernel
  have hc := htest _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hdH,by decide⟩) hbig (by omega) h27 h7
  have hH := hc
  have hn : ¬ ∃ N : Subgroup H, N.Normal ∧ Nat.card N = 27 := by
    rintro ⟨B, hnB, hb⟩
    let V := (IsPGroup.of_card (p := 3) (n := 3) hb).toSylow
      (show ¬ 3 ∣ B.index by rw [index_eq_card_div, hb, hH]; decide)
    have hnorm : (V : Subgroup H).Normal := hnB
    let : Unique (Sylow 3 H) := V.unique_of_normal hnorm
    have h := Finite.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton (Sylow 3 H))
    omega
  obtain ⟨V, hVn, hV, _⟩ := order_one_hundred_eight_normal_klein_of_nonnormal_three hH hn
  exact enlarge_order108_normal_klein G hG hns H hH V hVn hV

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.order12096_exists_seven_free_small_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.order12096_exists_seven_free_small_index
