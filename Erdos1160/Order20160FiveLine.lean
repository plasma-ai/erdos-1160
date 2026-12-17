module

public import Erdos1160.Order20160Inventory
public import Erdos1160.OrderNinety

import Erdos1160.Order10080CentralizerMarks
import all Erdos1160.Order720SharedThreeFixedPoints

/-! # An order-three subgroup normalized by the Sylow five-normalizer -/

@[expose] public section

open Subgroup Erdos1160.CharacterRows

namespace Erdos1160.Order20160

set_option maxHeartbeats 3600000

local instance lineForFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
local instance lineForThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

theorem five_line (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 20160)
    (h : ∀ H : Subgroup G, H ≠ ⊤ → Nat.card H ≤ 360) (hr : Nat.card (Sylow 5 G) = 336) :
    ∃ (L : Subgroup G) (Q : Sylow 3 G), Nat.card L = 3 ∧ L ≤ Q.toSubgroup ∧
      (Nat.card (normalizer (L : Set G)) = 360 ∨
        Nat.card (normalizer (L : Set G)) = 180 ∧
          normalizer (L : Set G) ≤ centralizer (L : Set G)) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  have hns := not_solvable hG
  let P : Sylow 5 G := default
  have hP : Nat.card P = 5 := by rw [P.card_eq_multiplicity, hG]; decide +kernel
  have hN : Nat.card (normalizer (P : Set G)) = 60 := by
    have he := (normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer, hr, hG] at he
    omega
  obtain ⟨t, c, ht', hdiv, hsize, hc, _⟩ := prime_character_constraints hns P hP
  have htest : ∀ t ∈ (4 : ℕ).divisors, 1 < t → t = 2 ∨ t = 4 := by decide
  have hex : ∃ L : Subgroup G, Nat.card L = 3 ∧
      normalizer (P : Set G) ≤ normalizer (L : Set G) := by
    rcases htest _ (Nat.mem_divisors.mpr ⟨hdiv, by decide⟩) ht' with rfl | rfl
    · exact Order10080.exists_normalized_mark P.toSubgroup hP (q := 3) (a := 1) (b := 10) (c := 30)
        (by change Nat.card (centralizer (P : Set G)) = 30; omega) rfl (by decide)
        (by decide +kernel)
    · exact Order10080.exists_normalized_mark P.toSubgroup hP (q := 3) (a := 1) (b := 5) (c := 15)
        (by change Nat.card (centralizer (P : Set G)) = 15; omega) rfl (by decide)
        (by decide +kernel)
  obtain ⟨L, hl, hle⟩ := hex
  obtain ⟨Q, hq⟩ :=
      (IsPGroup.of_card (p := 3) (n := 1) hl).exists_le_sylow
  refine ⟨L, Q, hl, hq, ?_⟩
  let N := normalizer (L : Set G)
  let C := centralizer (L : Set G)
  have hp := (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 2) (k := 2240) hG (by decide)).1
  let : IsMulCommutative Q := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hp
  have hQC : Q.toSubgroup ≤ C := le_centralizer_iff.mp (hq.trans Q.le_centralizer)
  have h9 : 9 ∣ Nat.card N :=
    hp.symm.dvd.trans (card_dvd_of_le (hQC.trans (centralizer_le_normalizer _)))
  have h60 : 60 ∣ Nat.card N := hN ▸ card_dvd_of_le hle
  have hne : N ≠ ⊤ := by
    intro he
    let : L.Normal := normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal L with hL | hL
    · rw [hL, card_bot] at hl; contradiction
    · rw [hL, card_top, hG] at hl; contradiction
  have hb := h N hne
  have hpos : 0 < Nat.card N := Nat.card_pos
  change Nat.card N = 360 ∨ Nat.card N = 180 ∧ N ≤ C
  by_cases he : Nat.card N = 360
  · exact .inl he
  have hn : Nat.card N = 180 := by omega
  refine .inr ⟨hn, ?_⟩
  let : Finite (MulAut L) :=
    Finite.of_injective (fun e : MulAut L => (e : L → L)) DFunLike.coe_injective
  let f := L.normalizerMonoidHom
  have hd := f.range.card_subgroup_dvd_card
  rw [card_mulAut_of_card_three L hl] at hd
  have heq := card_ker_mul_card_range f
  rw [show f.ker = _ from L.normalizerMonoidHom_ker,
    Nat.card_congr (subgroupOfEquivOfLe (centralizer_le_normalizer (L : Set G))).toEquiv, hn] at heq
  change Nat.card C * _ = 180 at heq
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
  · rw [h1] at heq
    exact (eq_of_le_of_card_ge (show C ≤ N from centralizer_le_normalizer _) (by omega)).ge
  rw [h2] at heq
  obtain ⟨U, hu, hU⟩ := exists_normal_five_of_card_ninety (show Nat.card C = 90 by omega)
  let E := U.map C.subtype
  have hE : Nat.card E = 5 := (card_map_of_injective C.subtype_injective).trans hU
  let V : Sylow 5 G := Sylow.ofCard E (by rw [hE, hG]; decide +kernel)
  have hCV : C ≤ normalizer (V : Set G) := by
    apply (normal_subgroupOf_iff_le_normalizer (show E ≤ C from map_subtype_le U)).mp
    change ((U.map C.subtype).comap C.subtype).Normal
    rwa [comap_map_eq_self_of_injective C.subtype_injective]
  have hv := (normalizer (V : Set G)).card_mul_index
  rw [← V.card_eq_index_normalizer, hr, hG] at hv
  have := card_le_of_le hCV
  omega

end Erdos1160.Order20160
