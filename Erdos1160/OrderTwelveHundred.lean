module

public import Erdos1160.NormalPrime

import all Erdos1160.DihedralBinaryKernelCount
import Erdos1160.GroupExtensionRank
import Erdos1160.OrderFourHundredFiftyActions
import all Erdos1160.OrderSixtySimpleOrNormalFive
import Erdos1160.OrderSixtyNormalFive
import all Erdos1160.OrderThreeHundredSixtyNormalPrime
import Erdos1160.OrderTwoHundredForty
import Erdos1160.PointwiseSix
import Erdos1160.PrimeSquareAutOrder
import all Erdos1160.SolvableOrderOneTwenty
import Erdos1160.TISylowOrbit

/-!
# Groups of order twelve hundred

When the Sylow five subgroup is nonnormal, two of its conjugates
share an order-five subgroup. Its normalizer has index at most eight.
The core quotient of that normalizer forces a normal subgroup of order five.
-/

@[expose] public section

namespace Erdos1160

private theorem normal_five_of_small_core {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] (hkd : Nat.card K ∣ 1200) (hk5 : 5 ∣ Nat.card K)
    (hk25 : ¬ 25 ∣ Nat.card K) (hk48 : Nat.card K ≤ 48) :
    ∃ W : Subgroup G, W.Normal ∧ Nat.card W = 5 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have htest : ∀ d : Fin 49, (d : ℕ) ∣ 1200 → 5 ∣ (d : ℕ) → ¬ 25 ∣ (d : ℕ) →
      (d : ℕ) = 40 ∨ (d : ℕ) = 5 ∨ (d : ℕ) = 10 ∨
        (d : ℕ) = 15 ∨ (d : ℕ) = 20 ∨ (d : ℕ) = 30 := by decide +kernel
  rcases htest ⟨_, Nat.lt_succ_of_le hk48⟩ hkd hk5 hk25 with hk40 | hK
  · change Nat.card K = 40 at hk40
    obtain ⟨V, hVn, hV⟩ := exists_normal_five_of_card_forty hk40
    let P : Sylow 5 K := Sylow.ofCard V (by rw [hV, hk40]; decide +kernel)
    let : V.Characteristic := P.characteristic_of_normal hVn
    exact ⟨V.map K.subtype, inferInstance, (Subgroup.card_map_of_injective K.subtype_injective).trans hV⟩
  · exact normal_five_of_normal_subgroup_of_card_proper_five_multiple K hK

private theorem normal_five_of_all_sylow_five_in_line_normalizer
    {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 5)]
    (P Q : Sylow 5 G) (R : Subgroup G) (hR : R = (P : Subgroup G) ⊓ (Q : Subgroup G))
    (hRcard : Nat.card R = 5)
    (hAll : ∀ T : Sylow 5 G, (T : Subgroup G) ≤ Subgroup.normalizer (R : Set G)) :
    ∃ W : Subgroup G, W.Normal ∧ Nat.card W = 5 := by
  let N := Subgroup.normalizer (R : Set G)
  let V := R.subgroupOf N
  have hV : Nat.card V = 5 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe R.le_normalizer).toEquiv).trans hRcard
  have hVp : IsPGroup 5 V := IsPGroup.of_card (n := 1) hV
  have hS (S : Sylow 5 G) : R ≤ S := by
    have hle := hVp.le_sylow_of_normal (S.subtype (hAll S))
    have hm := Subgroup.map_mono (f := N.subtype) hle
    change (R.subgroupOf N).map N.subtype ≤
      ((S.subtype (hAll S) : Sylow 5 N) : Subgroup N).map N.subtype at hm
    rw [Sylow.coe_subtype, Subgroup.map_subgroupOf_eq_of_le R.le_normalizer,
      Subgroup.map_subgroupOf_eq_of_le (hAll S)] at hm
    exact hm
  let C := (P : Subgroup G).normalCore
  have hRC : R ≤ C := by
    change R ≤ (P : Subgroup G).normalCore
    rw [Subgroup.normalCore_eq_iInf_map_conj]
    exact le_iInf fun g => by
      change R ≤ ((g • P : Sylow 5 G) : Subgroup G)
      exact hS (g • P)
  have hCR : C ≤ R := by
    rw [hR]
    refine le_inf (P : Subgroup G).normalCore_le ?_
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
    change (P : Subgroup G).normalCore ≤ (Q : Subgroup G)
    rw [← hg, Sylow.coe_subgroup_smul, Subgroup.normalCore_eq_iInf_map_conj]
    exact iInf_le _ g
  have he : C = R := le_antisymm hCR hRC
  exact ⟨C, inferInstance, by rw [he, hRcard]⟩

private theorem order1200_normal_five_of_shared_line
    {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 5)]
    (hG : Nat.card G = 1200) (P Q : Sylow 5 G) (hPQ : P ≠ Q)
    (hP : ∀ T : Sylow 5 G, Nat.card T = 25)
    (R : Subgroup G) (hR : R = (P : Subgroup G) ⊓ (Q : Subgroup G))
    (hRcard : Nat.card R = 5) :
    ∃ W : Subgroup G, W.Normal ∧ Nat.card W = 5 := by
  let N := Subgroup.normalizer (R : Set G)
  have hPN : (P : Subgroup G) ≤ N := by
    let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) (hP P)
    exact (Subgroup.le_centralizer (H := (P : Subgroup G))).trans <|
      (Subgroup.centralizer_le (show (R : Set G) ⊆ (P : Set G) from hR.symm ▸ inf_le_left)).trans
        (Subgroup.centralizer_le_normalizer _)
  have hQN : (Q : Subgroup G) ≤ N := by
    let : IsMulCommutative Q := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) (hP Q)
    exact (Subgroup.le_centralizer (H := (Q : Subgroup G))).trans <|
      (Subgroup.centralizer_le (show (R : Set G) ⊆ (Q : Set G) from hR.symm ▸ inf_le_right)).trans
        (Subgroup.centralizer_le_normalizer _)
  let S := P.subtype hPN
  let T := Q.subtype hQN
  let : Nontrivial (Sylow 5 N) := ⟨⟨S, T, fun h => hPQ (Sylow.subtype_injective h)⟩⟩
  have hsone : 1 < Nat.card (Sylow 5 N) := Finite.one_lt_card
  have hmod := card_sylow_modEq_one 5 N
  change Nat.card (Sylow 5 N) % 5 = 1 % 5 at hmod
  have hsix : 6 ≤ Nat.card (Sylow 5 N) := by omega
  have hS : Nat.card S = 25 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPN).toEquiv).trans (hP P)
  have hSix : 6 ≤ S.index := hsix.trans
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (S : Subgroup N).index_ne_zero_of_finite) S.card_dvd_index)
  have hNlarge : 150 ≤ Nat.card N := by
    have h := S.card_mul_index
    rw [hS] at h
    omega
  have hNprod := N.card_mul_index
  rw [hG] at hNprod
  have hidx : N.index ≤ 8 := by
    by_contra! h
    have hb := Nat.mul_le_mul hNlarge h
    rw [hNprod] at hb
    omega
  have hIdxDvd : N.index ∣ 48 := by
    have hh : 25 ∣ Nat.card N := hP P ▸ Subgroup.card_dvd_of_le hPN
    obtain ⟨d, hd⟩ := hh
    rw [hd, mul_assoc] at hNprod
    have he : d * N.index = 48 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 25) hNprod
    exact ⟨d, he.symm.trans (Nat.mul_comm _ _)⟩
  let K := N.normalCore
  have hKprod := K.card_mul_index
  rw [K.index_eq_card, hG] at hKprod
  have hquot := card_core_quotient_dvd_factorial N
  have hq25 : ¬ 25 ∣ Nat.card (G ⧸ K) := fun h =>
    (by decide : ¬ 25 ∣ Nat.factorial 8) (h.trans (hquot.trans (Nat.factorial_dvd_factorial hidx)))
  by_cases hq5 : 5 ∣ Nat.card (G ⧸ K)
  · have hi5 : 5 ≤ N.index := by
      by_contra! hh
      exact (by decide : ¬ 5 ∣ Nat.factorial 4)
        (hq5.trans (hquot.trans (Nat.factorial_dvd_factorial (by omega : N.index ≤ 4))))
    have hindexq : N.index ∣ Nat.card (G ⧸ K) :=
      K.index_eq_card ▸ Subgroup.index_dvd_of_le N.normalCore_le
    have hcop : (5 : ℕ).Coprime N.index := Nat.prime_five.coprime_iff_not_dvd.mpr
      (fun h => (by decide : ¬ 5 ∣ 48) (h.trans hIdxDvd))
    have hqmin : 25 ≤ Nat.card (G ⧸ K) := (Nat.mul_le_mul_left 5 hi5).trans
      (Nat.le_of_dvd Nat.card_pos (hcop.mul_dvd_of_dvd_of_dvd hq5 hindexq))
    have hk48 : Nat.card K ≤ 48 := by
      by_contra! hh
      have hb := Nat.mul_le_mul hh hqmin
      rw [hKprod] at hb
      omega
    have hk5 : 5 ∣ Nat.card K := by
      by_contra! hh
      have hcop : (25 : ℕ).Coprime (Nat.card K) :=
        (Nat.prime_five.coprime_iff_not_dvd.mpr hh).pow_left 2
      exact hq25 (hcop.dvd_of_dvd_mul_left (hKprod.symm ▸ (by decide : 25 ∣ 1200)))
    have hk25 : ¬ 25 ∣ Nat.card K := fun h =>
      (by decide : ¬ 125 ∣ 1200) (hKprod ▸ Nat.mul_dvd_mul h hq5)
    exact normal_five_of_small_core K (hG ▸ K.card_subgroup_dvd_card) hk5 hk25 hk48
  · let q := QuotientGroup.mk' K
    have hcop : (25 : ℕ).Coprime (Nat.card (G ⧸ K)) :=
      (Nat.prime_five.coprime_iff_not_dvd.mpr hq5).pow_left 2
    have hAll (U : Sylow 5 G) : (U : Subgroup G) ≤ N := by
      have hd : Nat.card ((U : Subgroup G).map q) ∣ 25 := hP U ▸ Subgroup.card_map_dvd _ q
      have he : Nat.card ((U : Subgroup G).map q) = 1 :=
        Nat.eq_one_of_dvd_coprimes hcop hd ((U : Subgroup G).map q).card_subgroup_dvd_card
      have hb := (Subgroup.map_eq_bot_iff (U : Subgroup G)).mp
        (((U : Subgroup G).map q).eq_bot_of_card_eq he)
      change (U : Subgroup G) ≤ (QuotientGroup.mk' K).ker at hb
      rw [QuotientGroup.ker_mk'] at hb
      exact hb.trans N.normalCore_le
    exact normal_five_of_all_sylow_five_in_line_normalizer P Q R hR hRcard hAll

private theorem order1200_normal_five_or_twenty_five (G : FiniteGrp.{0})
    (hG : Nat.card G = 1200) :
    HasNormalPrime 5 G ∨ ∃ R : Subgroup G, R.Normal ∧ Nat.card R = 25 := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let S : Sylow 5 G := default
  have hP (P : Sylow 5 G) : Nat.card P = 25 ∧ P.index = 48 :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 48) hG (by decide)
  have hd : Nat.card (Sylow 5 G) ∣ 48 := (hP S).2 ▸ S.card_dvd_index
  have htest : ∀ d : Fin 49, (d : ℕ) ∣ 48 → (d : ℕ) ≡ 1 [MOD 5] →
      (d : ℕ) = 1 ∨ (d : ℕ) = 6 ∨ (d : ℕ) = 16 := by decide +kernel
  have hc : Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 6 ∨ Nat.card (Sylow 5 G) = 16 :=
    htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd (card_sylow_modEq_one 5 G)
  rcases hc with hc | hc
  · let : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp hc.le
    exact Or.inr ⟨S, S.normal_of_subsingleton, (hP S).1⟩
  obtain ⟨P, Q, x, hx, hxP, hxQ, hPQ⟩ :
      ∃ (P Q : Sylow 5 G) (x : G), x ≠ 1 ∧ x ∈ (P : Subgroup G) ∧ x ∈ (Q : Subgroup G) ∧ P ≠ Q := by
    by_contra! h
    have hm := card_sylow_modEq_one_of_trivial_intersections S (fun {P Q x} => h P Q x)
    rw [(hP S).1] at hm
    rcases hc with hc | hc
    · rw [hc] at hm
      exact (by decide : ¬ (6 : ℕ) ≡ 1 [MOD 25]) hm
    · rw [hc] at hm
      exact (by decide : ¬ (16 : ℕ) ≡ 1 [MOD 25]) hm
  let R := (P : Subgroup G) ⊓ (Q : Subgroup G)
  have hRdiv : Nat.card R ∣ 25 := (hP P).1 ▸
    Subgroup.card_dvd_of_le (show R ≤ (P : Subgroup G) from inf_le_left)
  have hRne : Nat.card R ≠ 1 := by
    intro he
    have hm : x ∈ R := ⟨hxP, hxQ⟩
    rw [R.eq_bot_of_card_eq he, Subgroup.mem_bot] at hm
    exact hx hm
  have hRlt : R < (P : Subgroup G) := lt_of_le_of_ne inf_le_left fun he => by
    apply hPQ
    apply Sylow.ext
    have hle : (P : Subgroup G) ≤ (Q : Subgroup G) := by
      rw [← he]
      exact inf_le_right
    exact Subgroup.eq_of_le_of_card_ge hle ((hP Q).1.trans (hP P).1.symm).le
  have hRcard : Nat.card R = 5 := by
    have htest : ∀ d : Fin 25, (d : ℕ) ∣ 25 → (d : ℕ) ≠ 1 → (d : ℕ) = 5 := by decide +kernel
    exact htest ⟨_, (Subgroup.card_lt_of_lt hRlt).trans_eq (hP P).1⟩ hRdiv hRne
  exact Or.inl (order1200_normal_five_of_shared_line hG P Q hPQ (fun T => (hP T).1) R rfl hRcard)

private theorem normal_five_order1200_le : gWith (HasNormalPrime 5) 1200 ≤ 2197680 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h := normal_prime_le_of_fixed_quotient_bound 5 240 240 fun Q hQ => by
    let P : Sylow 5 Q := default
    obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P
      (a := 1) (k := 48) hQ (by decide)
    have hA : Nat.card (Q →* MulAut (CyclicPrime 5)) ≤ 48 :=
      (card_actions_on_prime_le_index_of_coprime 5 (P : Subgroup Q)
        (by rw [hP]; decide)).trans_eq hi
    have he := prime_kernel_extensions_le_of_sylow_restriction 5 48 1 48 Q hQ (by decide) hA
    have hbound : 48 * 5 ^ ((1 : ℕ) + 1).choose 2 = 240 := by decide
    simpa only [hQ, hbound] using he
  exact h.trans (Nat.mul_le_mul_left 240 g_two_hundred_forty_le_9157)

private theorem order1200_fixed_split_le (N Q : FiniteGrp.{0}) (hN : Nat.card N = 25)
    (hQ : Nat.card Q = 48) :
    gWith (HasSplitPresentation N Q) 1200 ≤ 32 ^ 4 * 480 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 2 Q := default
  let R : Sylow 3 Q := default
  have hP : Nat.card P = 16 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 4) (k := 3) hQ (by decide)).1
  have hR : Nat.card R = 3 :=
    (sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 16) hQ (by decide)).1
  have hcomp : P.toSubgroup.IsComplement' R.toSubgroup :=
    Subgroup.isComplement'_of_coprime (by rw [hP, hR, hQ]) (by rw [hP, hR]; decide)
  have hgen : Subgroup.closure ((P : Set Q) ∪ (R : Set Q)) = ⊤ := by
    change Subgroup.closure ((P.toSubgroup : Set Q) ∪ (R.toSubgroup : Set Q)) = ⊤
    rw [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq]
    exact hcomp.sup_eq_top
  let : Finite (MulAut N) := Finite.of_injective (fun f : MulAut N => (f : N → N)) DFunLike.coe_injective
  let S : Sylow 2 (MulAut N) := default
  have hSp : Nat.card S ≤ 32 := card_sylow_two_mulAut_twenty_five_le hN S
  have haut : Nat.card (MulAut N) ≤ 480 :=
    Nat.le_of_dvd (by decide : 0 < 480) (card_mulAut_prime_square_dvd Nat.prime_five hN)
  have hPrank : Group.rank P ≤ 4 := rank_le_of_card_two_pow P (a := 4) hP
  let : IsCyclic R := isCyclic_of_prime_card hR
  have hRrank : Group.rank R ≤ 1 := rank_le_one_of_isCyclic
  have hb := gWith_split_le_of_sylow_restricted_action N Q 1200
    P.toSubgroup R.toSubgroup hgen P.isPGroup' S
  calc
    _ ≤ Nat.card S ^ Group.rank P * Nat.card (MulAut N) ^ Group.rank R := hb
    _ ≤ 32 ^ 4 * 480 ^ 1 := Nat.mul_le_mul
      ((Nat.pow_le_pow_left hSp _).trans (Nat.pow_le_pow_right (by decide) hPrank))
      ((Nat.pow_le_pow_left haut _).trans (Nat.pow_le_pow_right (by decide) hRrank))
    _ = _ := by rw [pow_one]

private theorem normal_twenty_five_order1200_le :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 25) 1200 ≤
      63417876480 := by
  let A (E : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 25 ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = 48 ∧ True ∧ HasSplitPresentation N Q E
  have hcover : classesWith (fun G => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 25) 1200 ⊆
      classesWith A 1200 := by
    rintro _ ⟨G, ⟨hG, N, hn, hN⟩, rfl⟩
    let : N.Normal := hn
    have hidx : N.index = 48 := by
      have h := N.card_mul_index
      rw [hN, hG] at h
      omega
    have hcop : (Nat.card N).Coprime N.index := by rw [hN, hidx]; decide
    obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime hcop
    exact ⟨G, ⟨hG, FiniteGrp.of N, hN, FiniteGrp.of Q,
      hQ.symm.index_eq_card.symm.trans hidx, trivial,
      _, ⟨(SemidirectProduct.mulEquivSubgroup hQ).symm⟩⟩, rfl⟩
  calc
    _ ≤ gWith A 1200 := Set.ncard_le_ncard hcover (classesWith_finite _ _)
    _ ≤ g 25 * (g 48 * (32 ^ 4 * 480)) := gWith_split_le_of_kernel_and_complement_bounds
      25 48 1200 (32 ^ 4 * 480) (fun _ => True) (fun _ _ _ _ => trivial)
      (fun N Q hN hQ _ => order1200_fixed_split_le N Q hN hQ)
    _ ≤ 63417876480 := by
      rw [show (25 : ℕ) = 5 ^ 2 by decide, g_prime_sq Nat.prime_five]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ g_forty_eight_le_sixty_three)

/-- There are at most 63420074160 group classes at order 1200. -/
theorem g_twelve_hundred_le : g 1200 ≤ 63420074160 := by
  let A := classesWith (HasNormalPrime 5) 1200
  let B := classesWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 25) 1200
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 1200} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order1200_normal_five_or_twenty_five G hG with h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ _ := Nat.add_le_add normal_five_order1200_le normal_twenty_five_order1200_le

end Erdos1160

/-- info: 'Erdos1160.g_twelve_hundred_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_twelve_hundred_le
