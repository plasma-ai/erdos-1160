module

public import Erdos1160.FullRankTernaryHallCore
public import Erdos1160.Order1152RankedCoreCount
import all Erdos1160.Order6912Normal
import Erdos1160.Order2304FaithfulNineCount
import Erdos1160.TernaryPlaneMixedCore
import Erdos1160.OrderFiftyFour
import Erdos1160.OrderOneHundredEightSharp
import Erdos1160.OrderThreeHundredEightyFourRankFiveSharp
import Erdos1160.HigmanThirdLayerRankOneUnion
public import Erdos1160.Order6912Structure
public import Erdos1160.SolvableChiefFactorRecurrence
import Erdos1160.SolvableChiefFactor
import Erdos1160.Order2304CoreCount
import Erdos1160.Order768ReducedNormalTwo
import Erdos1160.Order256RankBudget
import Erdos1160.OrderTwentySeven
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.FrattiniSylowThree
import Erdos1160.SplitActionCount
import all Erdos1160.Order1728NormalSylow
import all Erdos1160.CumulativeElevenSolvableChiefFactorCounts

@[expose] public section

namespace Erdos1160

/-- Bound the normal Sylow two family by the ternary action on its binary kernel. -/
theorem order3456_normal_two_le : gWith HasNormalSylowTwo 3456 ≤ 194945844825 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let R (E : FiniteGrp.{0}) := ∃ N : Subgroup E, N.Normal ∧ Nat.card N = 128
  have hcover : classesWith HasNormalSylowTwo 3456 ⊆ classesWith R 3456 := by
    rintro _ ⟨G, ⟨hG, P, hn⟩, rfl⟩
    exact ⟨G, ⟨hG, P, hn,
      (sylow_card_index_of_card_eq_prime_pow_mul P (a := 7) (k := 27) hG (by decide)).1⟩, rfl⟩
  have hbound (N Q : FiniteGrp.{0}) (hN : Nat.card N = 128) (hQ : Nat.card Q = 27) :
      gWith (HasSplitPresentation N Q) 3456 ≤ 81 ^ 3 := by
    let : Finite (MulAut N) := Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
    let S : Sylow 3 (MulAut N) := default
    have hR := rank_le_of_card_two_pow N (a := 7) hN
    have hweights : ∀ d : Fin 8, 3 ^ (d.val / 2 + (d.val / 2).factorial.factorization 3) ≤ 81 := by
      decide +kernel
    have hS := (Nat.le_of_dvd (by positivity) (card_sylow_three_mulAut_dvd_three_pow_frattini
      (IsPGroup.of_card (n := 7) hN) S)).trans (hweights ⟨Group.rank N, Nat.lt_succ_of_le hR⟩)
    have hQr : Group.rank Q ≤ 3 := by
      have he := rank_le_prime_factor_length Q
      rw [hQ] at he
      exact he.trans (by decide +kernel)
    exact gWith_split_le_of_sylow_aut N Q 3456 81 3 (IsPGroup.of_card (n := 3) hQ) hQr S hS (by decide)
  calc
    _ ≤ gWith R 3456 := Set.ncard_le_ncard hcover (classesWith_finite _ _)
    _ ≤ g 128 * (g 27 * 81 ^ 3) := normal_hall_splits_count (by decide) (by decide) hbound
    _ ≤ 194945844825 := by
      rw [g_twenty_seven]
      exact Nat.mul_le_mul_right _ g_one_hundred_twenty_eight_le_73365

private theorem smallOddChief (G : FiniteGrp.{0}) {a : ℕ} (hG : Nat.card G = 2 ^ a * 27)
    (ho : HasNormalTernarySubgroup G) :
    HasElementaryChiefFactorWithQuotient (fun Q => Group.IsSolvable Q) 3 1 (2 ^ a * 9) G ∨
    HasElementaryChiefFactorWithQuotient (fun Q => Group.IsSolvable Q) 3 2 (2 ^ a * 3) G ∨
    HasElementaryChiefFactorWithQuotient (fun Q => Group.IsSolvable Q) 3 3 (2 ^ a) G := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Group.IsSolvable G := isSolvable_of_card_two_pow_mul_prime_cube (p := 3) (a := a) hG
  obtain ⟨L, hLn, hL⟩ := ho
  let : L.Normal := hLn
  have hLd : Nat.card L ∣ 3 ^ 3 := by
    rcases hL with h | h | h <;> rw [h] <;> decide
  have hne : L ≠ ⊥ := by
    rintro rfl
    simp at hL
  obtain ⟨N, p, r, hNn, hNL, _, hmin, hp, hr, hN, he⟩ :=
    exists_minimal_normal_elementary_abelian L hne
  let : N.Normal := hNn
  have hdiv := (Subgroup.card_dvd_of_le hNL).trans hLd
  rw [hN] at hdiv
  have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
    (hp.dvd_of_dvd_pow ((dvd_pow_self p hr.ne').trans hdiv))
  subst p
  have hr3 := (Nat.pow_dvd_pow_iff_le_right Nat.prime_three.one_lt).mp hdiv
  have hq := N.card_mul_index
  rw [hN, N.index_eq_card, hG] at hq
  rcases (show r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl
  · exact Or.inl ⟨N, hNn, by omega, (inferInstance : Group.IsSolvable (G ⧸ N)), he, hmin⟩
  · exact Or.inr (Or.inl ⟨N, hNn, by omega, (inferInstance : Group.IsSolvable (G ⧸ N)), he, hmin⟩)
  · exact Or.inr (Or.inr ⟨N, hNn, by omega, (inferInstance : Group.IsSolvable (G ⧸ N)), he, hmin⟩)


private theorem small_normal_odd_le (a u v w x y z : ℕ)
    (h₁ : g (2 ^ a * 9) ≤ u) (h₂ : g (2 ^ a * 3) ≤ v) (h₃ : g (2 ^ a) ≤ w)
    (hw₁ : refinedChiefActionCount (3 ^ 1) (2 ^ a * 9) *
      (3 ^ 1) ^ ((2 ^ a * 9).factorization ((3 ^ 1 : ℕ).minFac) + 1).choose 2 = x)
    (hw₂ : refinedChiefActionCount (3 ^ 2) (2 ^ a * 3) *
      (3 ^ 2) ^ ((2 ^ a * 3).factorization ((3 ^ 2 : ℕ).minFac) + 1).choose 2 = y)
    (hw₃ : refinedChiefActionCount (3 ^ 3) (2 ^ a) *
      (3 ^ 3) ^ ((2 ^ a).factorization ((3 ^ 3 : ℕ).minFac) + 1).choose 2 = z) :
    gWith HasNormalTernarySubgroup (2 ^ a * 27) ≤ u * x + v * y + w * z := by
  let C (r q : ℕ) := classesWith
    (HasElementaryChiefFactorWithQuotient (fun Q => Group.IsSolvable Q) 3 r q) (2 ^ a * 27)
  have hcover : classesWith HasNormalTernarySubgroup (2 ^ a * 27) ⊆ C 1 (2 ^ a * 9) ∪ C 2 (2 ^ a * 3) ∪ C 3 (2 ^ a) := by
    rintro _ ⟨G, ⟨hG, ho⟩, rfl⟩
    rcases smallOddChief G hG ho with h|h|h
    · exact Or.inl (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨G, ⟨hG, h⟩, rfl⟩)
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  have hbound (r q : ℕ) (hr : 0 < r) (hn : 3 ^ r * q = (2 ^ a * 27)) (B w : ℕ) (hq : g q ≤ B)
      (hw : refinedChiefActionCount (3 ^ r) q * (3 ^ r) ^ (q.factorization (3 ^ r).minFac + 1).choose 2 = w) :
      (C r q).ncard ≤ B * w := by
    have h := order6912_oddChief_le r q hr
    rw [hn, hw] at h
    exact h.trans (Nat.mul_le_mul_right _ hq)
  calc
    _ ≤ _ := Set.ncard_le_ncard hcover
      (((classesWith_finite _ _).union (classesWith_finite _ _)).union (classesWith_finite _ _))
    _ ≤ _ := Set.ncard_union_le _ _
    _ ≤ _ := Nat.add_le_add_right (Set.ncard_union_le _ _) _
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add
      (hbound 1 (2 ^ a * 9) (by decide) (by omega) _ _ h₁ hw₁)
      (hbound 2 (2 ^ a * 3) (by decide) (by omega) _ _ h₂ hw₂))
      (hbound 3 (2 ^ a) (by decide) (by omega) _ _ h₃ hw₃)

/-- At binary exponent at most eight the mixed core has quotient order 54 or 108. -/
private theorem small_ternary_core (G : FiniteGrp.{0}) {a : ℕ} (ha : a ≤ 8)
    (hG : Nat.card G = 2 ^ a * 27)
    (htwo : ¬ HasNormalSylowTwo G) (hodd : ¬ HasNormalTernarySubgroup G) :
    ∃ (P : Sylow 2 G) (b : ℕ), (b = 1 ∨ b = 2) ∧
      6 ≤ Group.rank P.normalCore ∧ Nat.card P.normalCore = 2 ^ (a - b) ∧ Nat.card (G ⧸ P.normalCore) = 2 ^ b * 27 ∧
      ∃ H : Subgroup (G ⧸ P.normalCore), H.Normal ∧ Nat.card H = 27 := by
  let P : Sylow 2 G := default
  obtain ⟨b, hb1, _, hK, hQ⟩ := odd_part_twenty_seven_core_data (a := a) P hG
    (fun h => htwo ⟨P, h⟩)
  have hhigh : 6 ≤ Group.rank P.normalCore := by
    by_contra! hl
    exact hodd (normal_ternary_subgroup_of_binary_core_rank_le_five G (a := a) hG P (by omega))
  have hr := rank_le_of_card_two_pow P.normalCore hK
  have hb : b = 1 ∨ b = 2 := by omega
  let S : Sylow 3 (G ⧸ P.normalCore) := default
  have hnormal : S.toSubgroup.Normal := by
    by_contra h
    let : Group.IsSolvable G := isSolvable_of_card_two_pow_mul_prime_cube (p := 3) (a := a) hG
    have hcore (N : Subgroup (G ⧸ P.normalCore)) (hn : N.Normal) (hp : IsPGroup 2 N) : N = ⊥ := by
      let : N.Normal := hn
      exact normal_pgroup_eq_bot_sylowCore_quotient P N hp
    have he := (solvable_odd_twenty_seven_nonnormal_sylow_three_order_cases S hQ hcore h).1
    omega
  exact ⟨P, b, hb, hhigh, hK, hQ, S, hnormal,
    (odd_part_twenty_seven_core_normal_sylow_selfCentralizing (a := a) P hG hQ S hnormal).1⟩


private theorem fullRankTernaryHallCore_of_sylow (G : FiniteGrp.{0}) (P : Sylow 2 G) (b : ℕ)
    (hR : 6 ≤ Group.rank P.normalCore) (hK : Nat.card P.normalCore = 64)
    (hQ : Nat.card (G ⧸ P.normalCore) = 2 ^ b * 27)
    (hH : ∃ H : Subgroup (G ⧸ P.normalCore), H.Normal ∧ Nat.card H = 27) :
    FullRankTernaryHallCore b G :=
  ⟨FiniteGrp.of P.normalCore, hK, le_antisymm (rank_le_of_card_two_pow _ (a := 6) hK) hR,
    FiniteGrp.of (G ⧸ P.normalCore), hQ, hH, ⟨extensionOfQuotient P.normalCore (MulEquiv.refl _)⟩⟩

theorem order3456_ranked_core_count_le : g 3456 ≤ 1759806708287961 := by
  let F : Fin 3 → FiniteGrp.{0} → Prop := ![HasNormalSylowTwo, HasNormalTernarySubgroup,
    FullRankTernaryHallCore 1]
  have h := Higman.gWith_le_sum_of_order_cover (P := fun _ => True) F (n := 3456) (by
    intro G hG _
    by_cases htwo : HasNormalSylowTwo G
    · exact ⟨0, htwo⟩
    by_cases hodd : HasNormalTernarySubgroup G
    · exact ⟨1, hodd⟩
    obtain ⟨P, b, hb, hr, hK, hQ, hH⟩ := small_ternary_core G (a := 7) (by decide) hG htwo hodd
    rcases hb with rfl | rfl
    · exact ⟨2, fullRankTernaryHallCore_of_sylow G P 1 hr hK hQ hH⟩
    · have hu := rank_le_of_card_two_pow P.normalCore hK
      omega)
  have ho := small_normal_odd_le 7 _ _ _ 3456 3456 128 order1152_ranked_count_le
    g_three_hundred_eighty_four_le_2958358 g_one_hundred_twenty_eight_le_73365
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hm := (fullRankTernaryHallCore_le 1).trans (Nat.mul_le_mul_right _ g_fifty_four_le_thirty)
  have hs : g 3456 ≤ gWith HasNormalSylowTwo 3456 +
      (gWith HasNormalTernarySubgroup 3456 + gWith (FullRankTernaryHallCore 1) 3456) := by
    simpa only [F, g, gWith, and_true, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one] using h
  exact hs.trans ((Nat.add_le_add order3456_normal_two_le (Nat.add_le_add ho hm)).trans_eq (by decide +kernel))

theorem order6912_ranked_core_count_le : g 6912 ≤ 1133723551691667893046571 := by
  let F : Fin 4 → FiniteGrp.{0} → Prop := ![HasNormalSylowTwo, HasNormalTernarySubgroup,
    TernaryHallCoreExtension 7 1, FullRankTernaryHallCore 2]
  have h := Higman.gWith_le_sum_of_order_cover (P := fun _ => True) F (n := 6912) (by
    intro G hG _
    by_cases htwo : HasNormalSylowTwo G
    · exact ⟨0, htwo⟩
    by_cases hodd : HasNormalTernarySubgroup G
    · exact ⟨1, hodd⟩
    obtain ⟨P, b, hb, hr, hK, hQ, hH⟩ := small_ternary_core G (a := 8) (by decide) hG htwo hodd
    rcases hb with rfl | rfl
    · have he := extensionOfKernelOrder_of_quotient P.normalCore (MulEquiv.refl _)
      rw [hK] at he
      exact ⟨2, FiniteGrp.of (G ⧸ P.normalCore), hQ, hH, he⟩
    · exact ⟨3, fullRankTernaryHallCore_of_sylow G P 2 hr hK hQ hH⟩)
  have ho := small_normal_odd_le 8 _ _ _ 6912 6912 256 g_order2304_le_sharp
    g_order768_le_reduced order256_count_le_1966301197
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hm := (fullRankTernaryHallCore_le 2).trans (Nat.mul_le_mul_right _ g_one_hundred_eight_le_99)
  have hs : g 6912 ≤ gWith HasNormalSylowTwo 6912 + (gWith HasNormalTernarySubgroup 6912 +
      (gWith (TernaryHallCoreExtension 7 1) 6912 + gWith (FullRankTernaryHallCore 2) 6912)) := by
    simpa only [F, g, gWith, and_true, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one] using h
  exact hs.trans ((Nat.add_le_add order6912_normal_two_le (Nat.add_le_add ho
    (Nat.add_le_add order6912_mixed_one_le hm))).trans_eq (by decide +kernel))

end Erdos1160
