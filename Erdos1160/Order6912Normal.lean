module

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
theorem order6912_normal_two_le : gWith HasNormalSylowTwo 6912 ≤ 141071365048708395 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let R (E : FiniteGrp.{0}) := ∃ N : Subgroup E, N.Normal ∧ Nat.card N = 256
  have hcover : classesWith HasNormalSylowTwo 6912 ⊆ classesWith R 6912 := by
    rintro _ ⟨G, ⟨hG, P, hn⟩, rfl⟩
    exact ⟨G, ⟨hG, P, hn,
      (sylow_card_index_of_card_eq_prime_pow_mul P (a := 8) (k := 27) hG (by decide)).1⟩, rfl⟩
  have hbound (N Q : FiniteGrp.{0}) (hN : Nat.card N = 256) (hQ : Nat.card Q = 27) :
      gWith (HasSplitPresentation N Q) 6912 ≤ 243 ^ 3 := by
    let : Finite (MulAut N) := Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
    let S : Sylow 3 (MulAut N) := default
    have hR := rank_le_of_card_two_pow N (a := 8) hN
    have hweights : ∀ d : Fin 9, 3 ^ (d.val / 2 + (d.val / 2).factorial.factorization 3) ≤ 243 := by
      decide +kernel
    have hS := (Nat.le_of_dvd (by positivity) (card_sylow_three_mulAut_dvd_three_pow_frattini
      (IsPGroup.of_card (n := 8) hN) S)).trans (hweights ⟨Group.rank N, Nat.lt_succ_of_le hR⟩)
    have hQr : Group.rank Q ≤ 3 := by
      have he := rank_le_prime_factor_length Q
      rw [hQ] at he
      exact he.trans (by decide +kernel)
    exact gWith_split_le_of_sylow_aut N Q 6912 243 3 (IsPGroup.of_card (n := 3) hQ) hQr S hS (by decide)
  calc
    _ ≤ gWith R 6912 := Set.ncard_le_ncard hcover (classesWith_finite _ _)
    _ ≤ g 256 * (g 27 * 243 ^ 3) := normal_hall_splits_count (by decide) (by decide) hbound
    _ ≤ 141071365048708395 := by
      rw [g_twenty_seven]
      exact Nat.mul_le_mul_right _ order256_count_le_1966301197

private theorem oddChief (G : FiniteGrp.{0}) (hG : Nat.card G = 6912)
    (ho : HasNormalTernarySubgroup G) :
    HasElementaryChiefFactorWithQuotient (fun Q => Group.IsSolvable Q) 3 1 2304 G ∨
    HasElementaryChiefFactorWithQuotient (fun Q => Group.IsSolvable Q) 3 2 768 G ∨
    HasElementaryChiefFactorWithQuotient (fun Q => Group.IsSolvable Q) 3 3 256 G := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Group.IsSolvable G := isSolvable_of_card_two_pow_mul_prime_cube (p := 3) (a := 8) hG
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

private theorem order6912_oddChief_le (r q : ℕ) (hr : 0 < r) :
    gWith (HasElementaryChiefFactorWithQuotient (fun Q => Group.IsSolvable Q) 3 r q)
      (3 ^ r * q) ≤ g q * (refinedChiefActionCount (3 ^ r) q *
        (3 ^ r) ^ (q.factorization (3 ^ r).minFac + 1).choose 2) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact (gWith_elementary_chief_factor_with_quotient_le_of_bound _ 3 r q _ hr
    (refinedChiefFactorQuotientBounds 3 r q hr)).trans (Nat.mul_le_mul_right _
      (Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite _)))

theorem order6912_normal_odd_le : gWith HasNormalTernarySubgroup 6912 ≤
    3087713715561234855722 * 6912 + 26909237439 * 6912 + 1966301197 * 256 := by
  let C (r q : ℕ) := classesWith
    (HasElementaryChiefFactorWithQuotient (fun Q => Group.IsSolvable Q) 3 r q) 6912
  have hcover : classesWith HasNormalTernarySubgroup 6912 ⊆ C 1 2304 ∪ C 2 768 ∪ C 3 256 := by
    rintro _ ⟨G, ⟨hG, ho⟩, rfl⟩
    rcases oddChief G hG ho with h|h|h
    · exact Or.inl (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨G, ⟨hG, h⟩, rfl⟩)
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  have hbound (r q : ℕ) (hr : 0 < r) (hn : 3 ^ r * q = 6912) (B w : ℕ) (hq : g q ≤ B)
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
      (hbound 1 2304 (by decide) (by decide) _ _ g_order2304_le (by decide +kernel))
      (hbound 2 768 (by decide) (by decide) _ _ g_order768_le_reduced (by decide +kernel)))
      (hbound 3 256 (by decide) (by decide) _ _ order256_count_le_1966301197 (by decide +kernel))

end Erdos1160
