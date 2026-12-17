module

public import Erdos1160.SeedFourteenTwoSocleLifts
import all Erdos1160.SeedFourteenTwoSocleCases
import all Erdos1160.SeedFourteenProperCatalogue
import Erdos1160.Order2400NonsolvableCount

public section

open Finset Erdos1160.SeedThirteen
namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private abbrev A (H : FiniteGrp.{0}) := IsSimpleGroup H ∧ ¬ IsMulCommutative H
private abbrev profile (a b : ℕ) : Fin 2 → ℕ := ![a,b]

theorem mixed_socle_count : gWith MixedSocle 10080 ≤ 2800 := by
  classical
  let T (r : ℕ) := if r ∈ catalogueOrders then catalogueCap r else gWith A r
  have hT (r : ℕ) : gWith A r ≤ T r := by
    dsimp only [T]
    split
    · exact catalogueCap_le ‹_›
    · exact le_rfl
  have ht60 : T 60 = 1 := by
    rw [show T 60 = catalogueCap 60 from ite_eq_left (by decide +kernel)]
    decide +kernel
  have ht168 : T 168 = 1400 := by
    rw [show T 168 = catalogueCap 168 from ite_eq_left (by decide +kernel)]
    decide +kernel
  let X : Fin 2 → FiniteGrp.{0} → Prop := ![HasProductSocleProfile A (profile 60 168),
    HasProductSocleProfile A (profile 168 60)]
  have h := Higman.gWith_le_sum_of_order_cover X (n := 10080) (P := MixedSocle) (by
    rintro G _ ⟨s,hs,h⟩
    rcases hs with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · have he : s = profile 60 168 := by funext i; fin_cases i; exact ha; exact hb
      subst s
      exact ⟨0,h⟩
    · have he : s = profile 168 60 := by funext i; fin_cases i; exact ha; exact hb
      subst s
      exact ⟨1,h⟩)
  simp only [X, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  apply h.trans
  have ha := gWith_product_socle_profile_le_tuple_cost_with (d := 10080) (profile 60 168) T hT
  have hb := gWith_product_socle_profile_le_tuple_cost_with (d := 10080) (profile 168 60) T hT
  apply (Nat.add_le_add ha hb).trans
  simp only [socleTupleCostWith,Fin.prod_univ_two,profile,Matrix.cons_val_zero,Matrix.cons_val_one,ht60,ht168]
  decide +kernel

def HasSimpleRadicalSocle (G : FiniteGrp.{0}) : Prop :=
  ¬ Group.IsSolvable G ∧ IsSimpleGroup (socle (G ⧸ solvableRadical G))

private abbrev PairTerminal := HasRadicalFreeSocleType TwoAlternatingFive

private theorem terminal_cases {G : FiniteGrp.{0}} {n : ℕ} (hG : Nat.card G = n)
    (hn : n ≤ 16384) (hns : ¬ Group.IsSolvable G) :
    HasSimpleRadicalSocle G ∨ HasSolvableRadicalQuotientOrderIn MixedSocle 10080 G ∨
    ∃ d, d ∣ n ∧ 3600 ∣ d ∧ d / 3600 ∣ 8 ∧ HasSolvableRadicalQuotientOrderIn PairTerminal d G := by
  let R := solvableRadical G
  let Q := FiniteGrp.of (G ⧸ R)
  have hd : Nat.card Q ∣ n := hG ▸ R.card_quotient_dvd_card
  have hpos : 1 < Nat.card Q := by
    by_contra! hh
    let : Subsingleton (G ⧸ R) := Finite.card_le_one_iff_subsingleton.mp hh
    exact hns (Group.isSolvable_of_subgroup_quotient R)
  have hrad : ∀ N : Subgroup Q, N.Normal → Group.IsSolvable N → N = ⊥ :=
    quotient_solvableRadical_no_solvable_normal_subgroup G
  have hb : solvableRadical Q = ⊥ := hrad _ (solvableRadical_normal _) (solvableRadical_isSolvable _)
  rcases radical_free_socle_cases_to_16384 Q hb (by omega) ((Nat.le_of_dvd (hG ▸ Nat.card_pos) hd).trans hn)
    with hs | hp | ⟨h,m⟩
  · exact Or.inl ⟨hns,hs⟩
  · exact Or.inr (Or.inr ⟨Nat.card Q,hd,(two_a5_order hp).1,(two_a5_order hp).2,rfl,hp⟩)
  · exact Or.inr (Or.inl ⟨h,m⟩)

private theorem mixed_order_dvd {G : FiniteGrp.{0}} (h : HasSolvableRadicalQuotientOrderIn MixedSocle 10080 G) :
    10080 ∣ Nat.card G := h.1 ▸ (solvableRadical G).card_quotient_dvd_card

private theorem classify_pair {n : ℕ} (D : Finset ℕ)
    (ht : ∀ d ∈ socleFactoredDivisors n, 3600 ∣ d → d / 3600 ∣ 8 → d ∈ D)
    {d : ℕ} (hn : 0 < n) (hd : d ∣ n) (h1 : 3600 ∣ d) (h2 : d / 3600 ∣ 8) : d ∈ D :=
  ht _ (socleFactoredDivisors_eq n ▸ Nat.mem_divisors.mpr ⟨hd,hn.ne'⟩) h1 h2

theorem nonsolvable_order10080_le_single_socle :
    gWith (fun G => ¬ Group.IsSolvable G) 10080 ≤ gWith HasSimpleRadicalSocle 10080 + 2800 := by
  let X : Fin 2 → FiniteGrp.{0} → Prop := ![HasSimpleRadicalSocle,HasSolvableRadicalQuotientOrderIn MixedSocle 10080]
  have h := Higman.gWith_le_sum_of_order_cover X (n := 10080) (P := fun G => ¬ Group.IsSolvable G) (by
    intro G hG hns
    rcases terminal_cases hG (by decide) hns with h | h | ⟨_,hd,h1,_,_⟩
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ((by decide : ¬ 3600 ∣ 10080) (h1.trans hd)).elim)
  simp only [X,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at h
  exact h.trans (Nat.add_le_add_left ((restricted_radical_lift MixedSocle 10080 10080 0
    (by decide) (by decide)).trans (by simpa [refinedRadicalChiefLiftMultiplier,radicalChiefLiftMultiplier] using mixed_socle_count)) _)

theorem nonsolvable_order10800_le_single_socle :
    gWith (fun G => ¬ Group.IsSolvable G) 10800 ≤ gWith HasSimpleRadicalSocle 10800 + 432 := by
  let X : Fin 2 → FiniteGrp.{0} → Prop := ![HasSimpleRadicalSocle,
    HasSolvableRadicalQuotientOrderIn PairTerminal 3600]
  have h := Higman.gWith_le_sum_of_order_cover X (n := 10800) (P := fun G => ¬ Group.IsSolvable G) (by
    intro G hG hns
    rcases terminal_cases hG (by decide) hns with h | h | ⟨d,hd,h1,h2,hp⟩
    · exact ⟨0,h⟩
    · exact ((by decide : ¬ 10080 ∣ 10800) (hG ▸ mixed_order_dvd h)).elim
    · have hh := classify_pair {3600} (by decide +kernel) (by decide) hd h1 h2
      simp only [mem_singleton] at hh
      rcases hh with rfl
      · exact ⟨1,hp⟩)
  simp only [X,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero] at h
  have h0 : gWith (HasSolvableRadicalQuotientOrderIn PairTerminal 3600) 10800 ≤ 432 :=
    (two_a5_radical_lift 3600 10800 2 (by decide) (by decide)).trans (by decide +kernel)
  omega

theorem nonsolvable_order14400_le_single_socle :
    gWith (fun G => ¬ Group.IsSolvable G) 14400 ≤ gWith HasSimpleRadicalSocle 14400 + 3808690240 := by
  let X : Fin 4 → FiniteGrp.{0} → Prop := ![HasSimpleRadicalSocle,
    HasSolvableRadicalQuotientOrderIn PairTerminal 3600,
    HasSolvableRadicalQuotientOrderIn PairTerminal 7200,
    HasSolvableRadicalQuotientOrderIn PairTerminal 14400]
  have h := Higman.gWith_le_sum_of_order_cover X (n := 14400) (P := fun G => ¬ Group.IsSolvable G) (by
    intro G hG hns
    rcases terminal_cases hG (by decide) hns with h | h | ⟨d,hd,h1,h2,hp⟩
    · exact ⟨0,h⟩
    · exact ((by decide : ¬ 10080 ∣ 14400) (hG ▸ mixed_order_dvd h)).elim
    · have hh := classify_pair {3600,7200,14400} (by decide +kernel) (by decide) hd h1 h2
      simp only [mem_insert,mem_singleton] at hh
      rcases hh with rfl | rfl | rfl
      · exact ⟨1,hp⟩
      · exact ⟨2,hp⟩
      · exact ⟨3,hp⟩)
  simp only [X,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero] at h
  have h0 : gWith (HasSolvableRadicalQuotientOrderIn PairTerminal 3600) 14400 ≤ 3808428032 :=
    (two_a5_radical_lift 3600 14400 2 (by decide) (by decide)).trans (by decide +kernel)
  have h1 : gWith (HasSolvableRadicalQuotientOrderIn PairTerminal 7200) 14400 ≤ 262144 :=
    (two_a5_radical_lift 7200 14400 2 (by decide) (by decide)).trans (by decide +kernel)
  have h2 : gWith (HasSolvableRadicalQuotientOrderIn PairTerminal 14400) 14400 ≤ 64 :=
    (two_a5_radical_lift 14400 14400 2 (by decide) (by decide)).trans (by decide +kernel)
  apply h.trans
  exact Nat.add_le_add_left (Nat.add_le_add h0 (Nat.add_le_add h1 h2)) _

end Erdos1160.SeedFourteen
