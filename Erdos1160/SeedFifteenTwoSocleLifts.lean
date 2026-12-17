module

public import Erdos1160.SeedFifteenTwoSocleCases
public import Erdos1160.SeedFourteenSingleSocleLiftCount
public import Erdos1160.SeedThirteenPrimeSocleCost
import all Erdos1160.SeedThirteenPrimeSocleCost
import Erdos1160.SingleSimpleSocleClassBudget
import all Erdos1160.SeedFourteenTwoSocleRows

/-! # Radical lifts for the two-factor socles through order 32768 -/

public section

open Finset Erdos1160.SeedThirteen Erdos1160.SeedFourteen
namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192

@[expose] def pairIndices (n : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  (((pairFactorOrders ×ˢ pairFactorOrders).filter (fun ab => ab.1*ab.2 ∣ n)) ×ˢ socleFactoredDivisors n).filter
    fun i => i.1.1 * i.1.2 ∣ i.2

@[expose] def pairTerminalCost (a b d : ℕ) : ℕ :=
  if a = 60 ∧ b = 60 then 8 ^ (d / 3600).primeFactorsList.length
  else socleTupleCostWith primeSocleTerminalCap ![a,b] d

@[expose] noncomputable def twoSocleLiftCharge (n : ℕ) : ℕ :=
  ∑ i ∈ pairIndices n, pairTerminalCost i.1.1 i.1.2 i.2 * refinedRadicalChiefLiftMultiplier i.2 4 n

private theorem pair_lift (a b d n : ℕ) (ha : a ∈ pairFactorOrders) (hb : b ∈ pairFactorOrders)
    (hn : 0 < n) (hf : n ≤ 2 ^ 4 * d) :
    gWith (HasSolvableRadicalQuotientOrderIn (pairTerminal a b) d) n ≤
      pairTerminalCost a b d * refinedRadicalChiefLiftMultiplier d 4 n := by
  classical
  by_cases hs : a = 60 ∧ b = 60
  · have he : pairTerminal a b = HasRadicalFreeSocleType TwoAlternatingFive := by
      funext G
      simp [pairTerminal,hs]
    simpa only [he,pairTerminalCost,ite_eq_left hs] using two_a5_radical_lift d n 4 hn hf
  · let T (r : ℕ) := if r ∈ pairFactorOrders then primeSocleTerminalCap r else gWith FactorFamily r
    have hT (r : ℕ) : gWith FactorFamily r ≤ T r := by
      dsimp only [T]
      split
      · rename_i h
        have he : pairFactorOrders ⊆ primeSocleTerminals := by decide +kernel
        exact (simple_nonabelian_le_radical_free r).trans (terminal_le (he h))
      · exact le_rfl
    have h := gWith_product_socle_profile_le_tuple_cost_with (d := d) ![a,b] T hT
    have he : socleTupleCostWith T ![a,b] d = socleTupleCostWith primeSocleTerminalCap ![a,b] d := by
      have hTa : T a = primeSocleTerminalCap a := ite_eq_left ha
      have hTb : T b = primeSocleTerminalCap b := ite_eq_left hb
      simp only [socleTupleCostWith,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,hTa,hTb]
    have ht : pairTerminal a b = HasProductSocleProfile FactorFamily ![a,b] := by
      funext G
      simp [pairTerminal,hs]
    rw [ht,pairTerminalCost,ite_eq_right hs]
    exact (restricted_radical_lift _ d n 4 hn hf).trans (Nat.mul_le_mul_right _ (h.trans_eq he))

theorem nonsolvable_le_single_socle_add_pair_charge {n : ℕ} (hn : 0 < n) (hle : n ≤ 32768) :
    gWith (fun G => ¬ Group.IsSolvable G) n ≤
      gWith HasSimpleRadicalSocle n + twoSocleLiftCharge n := by
  classical
  let J := pairIndices n
  let Y (i : J) := HasSolvableRadicalQuotientOrderIn (pairTerminal i.val.1.1 i.val.1.2) i.val.2
  let P (G : FiniteGrp.{0}) := ∃ i, Y i G
  let X : Fin 2 → FiniteGrp.{0} → Prop := ![HasSimpleRadicalSocle,P]
  have h := Higman.gWith_le_sum_of_order_cover X (n := n) (P := fun G => ¬ Group.IsSolvable G) (by
    intro G hG hns
    let R := solvableRadical G
    let Q := FiniteGrp.of (G ⧸ R)
    have hd : Nat.card Q ∣ n := hG ▸ R.card_quotient_dvd_card
    have hpos : 1 < Nat.card Q := by
      by_contra! hh
      let : Subsingleton (G ⧸ R) := Finite.card_le_one_iff_subsingleton.mp hh
      exact hns (Group.isSolvable_of_subgroup_quotient R)
    have hr := quotient_solvableRadical_no_solvable_normal_subgroup G
    have hb : solvableRadical Q = ⊥ := hr _ (solvableRadical_normal _) (solvableRadical_isSolvable _)
    rcases radical_free_socle_cases_to_32768 Q hb (by omega) ((Nat.le_of_dvd hn hd).trans hle) with h | ⟨a,ha,b,hb,hp,ht⟩
    · exact ⟨0,hns,h⟩
    · have hj : ((a,b),Nat.card Q) ∈ J := mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hp.trans hd⟩,
        socleFactoredDivisors_eq n ▸ Nat.mem_divisors.mpr ⟨hd,hn.ne'⟩⟩,hp⟩
      exact ⟨1,⟨_,hj⟩,rfl,ht⟩)
  simp only [X,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at h
  apply h.trans
  apply Nat.add_le_add_left
  have hs := Higman.gWith_le_sum_of_order_cover Y (n := n) (P := P) (fun _ _ hp => hp)
  rw [sum_coe_sort J (fun i => gWith (HasSolvableRadicalQuotientOrderIn (pairTerminal i.1.1 i.1.2) i.2) n)] at hs
  refine hs.trans (sum_le_sum fun j hj => ?_)
  obtain ⟨hm,hp⟩ := mem_filter.mp hj
  obtain ⟨hfac,hd⟩ := mem_product.mp hm
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hfac).1
  have hdvd := Nat.dvd_of_mem_divisors (socleFactoredDivisors_eq n ▸ hd)
  have hd0 := Nat.pos_of_dvd_of_pos hdvd hn
  have h60 : ∀ m ∈ pairFactorOrders, 60 ≤ m := by decide +kernel
  have hsmall := (Nat.mul_le_mul (h60 _ ha) (h60 _ hb)).trans (Nat.le_of_dvd hd0 hp)
  exact pair_lift _ _ _ _ ha hb hn (by omega)

end Erdos1160.SeedFifteen
