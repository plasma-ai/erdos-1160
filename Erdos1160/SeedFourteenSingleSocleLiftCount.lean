module

public import Erdos1160.SeedFourteenTwoSocleRows
public import Erdos1160.SeedThirteenPrimeSocleDivisors
import all Erdos1160.SeedFourteenTwoSocleRows
import all Erdos1160.SingleSimpleSocleClassBudget
import all Erdos1160.SeedFourteenProperCatalogue
import Erdos1160.Order2400NonsolvableCount

public section

open Finset Erdos1160.SeedThirteen
namespace Erdos1160.SeedFourteen

def singleSoclePairs (S : Finset ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ socleFactoredDivisors n).filter fun i => i.1 ∣ i.2

noncomputable def singleSocleLiftCharge (S : Finset ℕ) (n fuel : ℕ) (A C : ℕ → ℕ) :=
  ∑ i ∈ singleSoclePairs S n, C i.1 * (A i.1 / i.1) ^ (i.2 / i.1).primeFactorsList.length *
    refinedRadicalChiefLiftMultiplier i.2 fuel n

theorem single_radical_socle_lift_bound {n fuel : ℕ} (hn : 0 < n) (S : Finset ℕ) (A C : ℕ → ℕ)
    (hclass : ∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ Group.IsSolvable H → Nat.card H ∣ n →
      Nat.card H = n ∨ Nat.card H ∈ S)
    (hAut : ∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H → Nat.card H ∈ S →
      Nat.card (MulAut H) ≤ A (Nat.card H))
    (hcap : ∀ s ∈ S, gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s ≤ C s)
    (hfuel : ∀ s ∈ S, n ≤ 2 ^ fuel * s) :
    gWith HasSimpleRadicalSocle n ≤ gWith (fun G => IsSimpleGroup G) n +
      singleSocleLiftCharge S n fuel A C := by
  classical
  let J := singleSoclePairs S n
  let Y (j : J) := HasSolvableRadicalQuotientOrderIn (HasSimpleSocleOrder j.val.1) j.val.2
  let P (G : FiniteGrp.{0}) := ∃ j, Y j G
  let X : Fin 2 → FiniteGrp.{0} → Prop := ![fun G => IsSimpleGroup G,P]
  have hc := Higman.gWith_le_sum_of_order_cover X (n := n) (P := HasSimpleRadicalSocle) (by
    rintro G hG ⟨_,hs⟩
    let R := solvableRadical G
    let Q := FiniteGrp.of (G ⧸ R)
    let H := FiniteGrp.of (socle Q)
    have hi : IsSimpleGroup H := hs
    let : IsSimpleGroup H := hi
    have hb : ∀ N : Subgroup Q, N.Normal → Group.IsSolvable N → N = ⊥ :=
      quotient_solvableRadical_no_solvable_normal_subgroup G
    have hns : ¬ Group.IsSolvable H := by
      intro h
      have he := hb (socle Q) inferInstance h
      have h1 : Nat.card H = 1 := by change Nat.card (socle Q) = 1; rw [he,Subgroup.card_bot]
      exact (Finite.one_lt_card (α := H)).ne' h1
    have hna : ¬ IsMulCommutative H := fun hh =>
      hns (IsSimpleGroup.comm_iff_isSolvable.mp (isMulCommutative_iff.mp hh))
    have hd : Nat.card Q ∣ n := hG ▸ R.card_quotient_dvd_card
    have hsd : Nat.card H ∣ Nat.card Q := (socle Q).card_subgroup_dvd_card
    have hmem {t : ℕ} (ht : t ∣ n) : t ∈ socleFactoredDivisors n :=
      socleFactoredDivisors_eq n ▸ Nat.mem_divisors.mpr ⟨ht,hn.ne'⟩
    rcases hclass H hi hns (hsd.trans hd) with he | h
    · have hq : Nat.card Q = n := Nat.dvd_antisymm hd (he ▸ hsd)
      have ht := (socle Q).eq_top_of_card_eq (he.trans hq.symm)
      let e : Q ≃* H := ((MulEquiv.subgroupCongr ht).trans Subgroup.topEquiv).symm
      have hprod := R.card_eq_card_quotient_mul_card_subgroup
      change Nat.card G = Nat.card Q * Nat.card R at hprod
      rw [hG,hq] at hprod
      have hR := R.eq_bot_of_card_eq (Nat.eq_of_mul_eq_mul_left hn
        (show n * Nat.card R = n * 1 by rw [mul_one]; exact hprod.symm))
      let f : Q ≃* G := (QuotientGroup.quotientMulEquivOfEq hR).trans QuotientGroup.quotientBot
      exact ⟨0,(f.symm.trans e).isSimpleGroup⟩
    · have hj : (Nat.card H,Nat.card Q) ∈ J :=
        mem_filter.mpr ⟨mem_product.mpr ⟨h,hmem hd⟩,hsd⟩
      exact ⟨1,⟨_,hj⟩,rfl,H,rfl,hi,hna,hb,⟨MulEquiv.refl _⟩⟩
 )
  simp only [X,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at hc
  apply hc.trans
  apply Nat.add_le_add_left
  have h := Higman.gWith_le_sum_of_order_cover Y (n := n) (P := P) (fun _ _ hp => hp)
  rw [sum_coe_sort J (fun j => gWith (HasSolvableRadicalQuotientOrderIn (HasSimpleSocleOrder j.1) j.2) n)] at h
  refine h.trans (sum_le_sum fun j hj => ?_)
  obtain ⟨hm,hsd⟩ := mem_filter.mp hj
  obtain ⟨hs,hd⟩ := mem_product.mp hm
  have hdvd := Nat.dvd_of_mem_divisors (socleFactoredDivisors_eq n ▸ hd)
  have hpos := Nat.pos_of_dvd_of_pos hdvd hn
  have hb := (hfuel _ hs).trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd hpos hsd))
  have hcst := class_cost_of_single_simple_socle (s := j.1) (n := j.2) (a := A j.1)
    (fun H hi hna he => by simpa only [he] using hAut H hi hna (he ▸ hs))
  exact (restricted_radical_lift _ j.2 n fuel hn hb).trans
    (Nat.mul_le_mul_right _ (hcst.trans (Nat.mul_le_mul_right _ (hcap _ hs))))

end Erdos1160.SeedFourteen
