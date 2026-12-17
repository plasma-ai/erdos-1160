module

public import Erdos1160.OrderOneThousandFiftyThreeQuotientLift
import Erdos1160.External.Burnside.Burnside
import Erdos1160.SolvableNormalElementary
import Erdos1160.SylowCore
import Mathlib.GroupTheory.GroupAction.FixedPoints
import Mathlib.Tactic.IntervalCases

/-!
# Three families of groups of order 1053

The nonnormal Sylow thirteen subgroups have normalizers of order 39.
A nontrivial elementary abelian normal subgroup reduces the analysis to
a quotient lift or a fixed-point calculation.
-/

@[expose] public section

open MulAction

namespace Erdos1160

/-- A split presentation with a kernel of order 81 and cyclic complement of order 13. -/
def Order1053SplitEightyOne (G : FiniteGrp.{0}) : Prop :=
  ∃ N : FiniteGrp.{0}, Nat.card N = 81 ∧ HasSplitPresentation N (FiniteGrp.of (CyclicPrime 13)) G

/-- A split presentation with a kernel of order 27 and complement of order 39. -/
def Order1053SplitTwentySeven (G : FiniteGrp.{0}) : Prop :=
  ∃ N : FiniteGrp.{0}, Nat.card N = 27 ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = 39 ∧ HasSplitPresentation N Q G

private theorem order1053_normalizer_or_normal {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 13)] (P : Sylow 13 G) (hG : Nat.card G = 1053) :
    P.toSubgroup.Normal ∨ Nat.card (Subgroup.normalizer (P : Set G)) = 39 := by
  have hP : Nat.card P = 13 ∧ P.index = 81 :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 81) hG (by decide)
  have hd : Nat.card (Sylow 13 G) ∣ 3 ^ 4 := by
    change Nat.card (Sylow 13 G) ∣ 81
    exact hP.2 ▸ P.card_dvd_index
  have hm := card_sylow_modEq_one 13 G
  obtain ⟨r, hr, he⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
  change Nat.card (Sylow 13 G) % 13 = 1 at hm
  rw [he] at hm
  have hcases : Nat.card (Sylow 13 G) = 1 ∨ Nat.card (Sylow 13 G) = 27 := by
    interval_cases r <;> simp_all
  rcases hcases with h | h
  · let : Subsingleton (Sylow 13 G) := Finite.card_le_one_iff_subsingleton.mp h.le
    exact Or.inl P.normal_of_subsingleton
  · right
    have hindex : (Subgroup.normalizer (P : Set G)).index = 27 :=
      P.card_eq_index_normalizer.symm.trans h
    have hc := (Subgroup.normalizer (P : Set G)).card_mul_index
    rw [hindex, hG] at hc
    omega

private theorem order1053_normal_elementary_sizes {p r : ℕ} (hp : p.Prime) (hr : 0 < r)
    (hd : p ^ r ∣ 1053) :
    p ^ r = 3 ∨ p ^ r = 9 ∨ p ^ r = 27 ∨ p ^ r = 81 ∨ p ^ r = 13 := by
  have hpd : p ∣ 3 ^ 4 * 13 := (dvd_pow_self p hr.ne').trans hd
  rcases hp.dvd_mul.mp hpd with h3 | h13
  · have he : p = 3 := ((Nat.dvd_prime Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)).resolve_left hp.ne_one
    subst p
    have hdiv : 3 ^ r ∣ 3 ^ 4 :=
      ((by decide : (3 : ℕ).Coprime 13).pow_left r).dvd_of_dvd_mul_right hd
    have hle : r ≤ 4 := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp
      (Nat.le_of_dvd (by decide) hdiv)
    interval_cases r <;> decide
  · have he : p = 13 := ((Nat.dvd_prime (by decide : Nat.Prime 13)).mp h13).resolve_left hp.ne_one
    subst p
    have hdiv : 13 ^ r ∣ 13 :=
      ((by decide : (13 : ℕ).Coprime (3 ^ 4)).pow_left r).dvd_of_dvd_mul_left hd
    have hle : r ≤ 1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 13)).mp
      (Nat.le_of_dvd (by decide) hdiv)
    have he : r = 1 := by omega
    subst r
    decide

private theorem split_order1053_over_normal_eighty_one (G : FiniteGrp.{0})
    (hG : Nat.card G = 1053) (N : Subgroup G) [N.Normal] (hN : Nat.card N = 81) :
    Order1053SplitEightyOne G := by
  have hi : N.index = 13 := by rw [N.index_eq_card_div, hG, hN]
  have hcop : Nat.Coprime (Nat.card N) N.index := by rw [hN, hi]; decide
  obtain ⟨H, hH⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  have hcard : Nat.card H = 13 := hH.symm.index_eq_card.symm.trans hi
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let eH : H ≃* CyclicPrime 13 := mulEquivOfPrimeCardEq hcard (by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
  let e := (SemidirectProduct.mulEquivSubgroup hH).symm.trans
    (SemidirectProduct.congr' (MulEquiv.refl N) eH)
  exact ⟨FiniteGrp.of N, hN, _, ⟨e⟩⟩

private theorem complement_order1053_of_normal_small_three {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 13)] (hG : Nat.card G = 1053) (P : Sylow 13 G)
    (hH : Nat.card (Subgroup.normalizer (P : Set G)) = 39)
    (N : Subgroup G) [N.Normal] (hN : Nat.card N = 9 ∨ Nat.card N = 27) :
    Nat.card N = 27 ∧ N.IsComplement' (Subgroup.normalizer (P : Set G)) := by
  let H := Subgroup.normalizer (P : Set G)
  have hP : Nat.card (P : Subgroup G) = 13 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 81) hG (by decide)).1
  have hnorm : (P : Subgroup G) ≤ Subgroup.normalizer (N : Set G) := by
    rw [N.normalizer_eq_top]; exact le_top
  let f : P →* MulAut N := N.normalizerMonoidHom.comp (Subgroup.inclusion hnorm)
  let A := f.range
  let F := FixedPoints.subgroup A N
  have hA : IsPGroup 13 A := P.isPGroup'.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have hproper : F ≠ ⊤ := by
    intro hf
    have hcentral : N ≤ Subgroup.centralizer (P : Set G) := by
      intro n hn
      apply Subgroup.mem_centralizer_iff.mpr
      intro p hp
      let x : N := ⟨n, hn⟩
      have hx : x ∈ F := hf ▸ Subgroup.mem_top x
      have he := (FixedPoints.mem_subgroup A N x).mp hx (f.rangeRestrict ⟨p, hp⟩)
      have hconj : p * n * p⁻¹ = n := congrArg Subtype.val he
      exact mul_inv_eq_iff_eq_mul.mp hconj
    have hd : Nat.card N ∣ Nat.card H :=
      Subgroup.card_dvd_of_le (hcentral.trans (Subgroup.centralizer_le_normalizer _))
    change Nat.card H = 39 at hH
    rw [hH] at hd
    rcases hN with h | h
    · exact (by decide : ¬ 9 ∣ 39) (h ▸ hd)
    · exact (by decide : ¬ 27 ∣ 39) (h ▸ hd)
  have hlt : Nat.card F < Nat.card N := by
    apply lt_of_not_ge
    intro h
    exact hproper (F.eq_top_of_le_card h)
  have hmod := hA.card_modEq_card_fixedPoints N
  change Nat.card N % 13 = Nat.card F % 13 at hmod
  have hc : Nat.card N = 27 ∧ Nat.card F = 1 := by
    rcases hN with h | h
    · omega
    · refine ⟨h, ?_⟩
      have hcases : Nat.card F = 1 ∨ Nat.card F = 14 := by omega
      rcases hcases with hf | hf
      · exact hf
      · exact ((by decide : ¬ 14 ∣ 27) (hf ▸ h ▸ F.card_subgroup_dvd_card)).elim
  have hF := F.eq_bot_of_card_eq hc.2
  have hPN : Disjoint (P : Subgroup G) N := Subgroup.disjoint_of_coprime_natCard (by
    rw [hP, hc.1]
    decide)
  have hd : Disjoint N H := by
    apply disjoint_iff_inf_le.mpr
    intro n hn
    let x : N := ⟨n, hn.1⟩
    have hx : x ∈ F := by
      apply (FixedPoints.mem_subgroup A N x).mpr
      intro a
      obtain ⟨p, hp⟩ := a.property
      have ha : f.rangeRestrict p = a := Subtype.ext hp
      rw [← ha]
      apply Subtype.ext
      change (p : G) * n * (p : G)⁻¹ = n
      have hcommP : (p : G) * n * (p : G)⁻¹ * n⁻¹ ∈ (P : Subgroup G) := by
        have hconj : n * (p : G)⁻¹ * n⁻¹ ∈ (P : Subgroup G) :=
          (Subgroup.mem_normalizer_iff.mp hn.2 ((p : G)⁻¹)).mp (P.inv_mem p.property)
        simpa only [mul_assoc] using P.mul_mem p.property hconj
      have hcommN : (p : G) * n * (p : G)⁻¹ * n⁻¹ ∈ N :=
        N.mul_mem (Subgroup.Normal.conj_mem inferInstance n hn.1 p) (N.inv_mem hn.1)
      exact mul_inv_eq_one.mp (Subgroup.mem_bot.mp
        ((disjoint_iff_inf_le.mp hPN) ⟨hcommP, hcommN⟩))
    have hxone : x = 1 := Subgroup.mem_bot.mp (hF ▸ hx)
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val hxone)
  exact ⟨hc.1, Subgroup.isComplement'_of_card_mul_and_disjoint (by rw [hc.1, hH, hG]) hd⟩

/-- Every group of order 1053 is in one of the three stated families. -/
theorem order1053_three_family_cover (G : FiniteGrp.{0}) (hG : Nat.card G = 1053) :
    HasNormalPrime 13 G ∨ Order1053SplitEightyOne G ∨ Order1053SplitTwentySeven G := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let P : Sylow 13 G := default
  have hP : Nat.card P = 13 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 81) hG (by decide)).1
  rcases order1053_normalizer_or_normal P hG with hPnormal | hH
  · exact Or.inl ⟨P, hPnormal, hP⟩
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by rw [hG]; decide)
  let : Group.IsSolvable G := burnside_solvable (p := 3) (q := 13) (a := 4) (b := 1) hG
  obtain ⟨N, p, r, hnormal, hp, hr, ⟨e⟩⟩ := exists_normal_elementary_abelian (G := G)
  let : N.Normal := hnormal
  have hN : Nat.card N = p ^ r := by
    rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd,
      Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have hd : p ^ r ∣ 1053 := hG ▸ hN ▸ N.card_subgroup_dvd_card
  have hsizes := order1053_normal_elementary_sizes hp hr hd
  rw [← hN] at hsizes
  rcases hsizes with h3 | h9 | h27 | h81 | h13
  · rcases order1053_normal_or_lift_from_orderThree hG N h3 with h | ⟨R, hRnormal, hR⟩
    · exact Or.inl h
    · let : R.Normal := hRnormal
      exact Or.inr (Or.inl (split_order1053_over_normal_eighty_one G hG R hR))
  · exact (by decide : ¬ 9 = 27)
      (h9.symm.trans (complement_order1053_of_normal_small_three hG P hH N (Or.inl h9)).1) |>.elim
  · obtain ⟨_, hcomp⟩ := complement_order1053_of_normal_small_three hG P hH N (Or.inr h27)
    exact Or.inr (Or.inr ⟨FiniteGrp.of N, h27,
      FiniteGrp.of (Subgroup.normalizer (P : Set G)), hH, _,
      ⟨(SemidirectProduct.mulEquivSubgroup hcomp).symm⟩⟩)
  · exact Or.inr (Or.inl (split_order1053_over_normal_eighty_one G hG N h81))
  · exact Or.inl ⟨N, inferInstance, h13⟩

end Erdos1160

/--
info: 'Erdos1160.order1053_three_family_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1053_three_family_cover
