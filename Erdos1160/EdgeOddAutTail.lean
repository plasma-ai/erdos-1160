module

public import Erdos1160.EdgeOddAutCensus
public import Erdos1160.BoundedOddPartVanishing
public import Erdos1160.RelativeDyadicGapCount
import all Erdos1160.VariableOddBinaryLightTail
import Erdos1160.RelativeSmallOddArithmetic
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Ring

/-! # The exact moving-row allowance for a binary matrix and an odd automorphism group -/

@[expose] public section

open Filter Finset

namespace Erdos1160

def edgeOddAutBase (a s R : ℕ) : ℕ := 2*a+3*s+(a^2+s^2)*R+a^2+a*(s+2)

theorem gWith_edgeOddAutLift_le {a q s R H : ℕ} (hq : Odd q) (hs : q ≤ 2^s) :
    gWith (HasBinaryCoreTerminalIn (HasEdgeOddAutTerminal a q R H)) (2^a*q) ≤
      g (2^a)*2^(edgeOddAutBase a s R+H) := by
  let b := a+3*s+(a^2+s^2)*R+H
  have h := gWith_binary_core_terminal_le_of_sized_census (a:=a) (c:=2^b) hq _
    (fun u _ => gWith_edgeOddAutTerminal_le (dvd_mul_left q (2^u)) hs)
  apply h.trans
  apply Nat.mul_le_mul_left
  have hi : min a q + 1 ≤ 2^a := (Nat.add_le_add_right (min_le_left _ _) 1).trans (Nat.lt_two_pow_self (n:=a))
  have hq' : 3*q ≤ 2^(s+2) := by
    rw [pow_add,mul_comm (2^s)]
    exact Nat.mul_le_mul (by decide) hs
  have hp := Nat.pow_le_pow_left hq' a
  rw [← pow_mul,Nat.mul_comm (s+2)] at hp
  apply (Nat.mul_le_mul (Nat.mul_le_mul_right _ hi) (Nat.mul_le_mul_left _ hp)).trans_eq
  simp only [← pow_add]
  congr 1
  dsimp [b,edgeOddAutBase]
  omega

noncomputable def edgeOddAutBudget (a m : ℕ) : ℕ :=
  ⌊higmanExponent m - higmanExponent (a+1)⌋₊ - (m-(a+1)+3*Nat.clog 2 (m+1))

/-- Each possible generator rank has its own allowance for lifting the represented quotient. -/
def EdgeOddAutClass (m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  let a := n.factorization 2
  let s := (oddPart n).log2+1
  let B := edgeOddAutBudget a m
  ∃ R ≤ m, edgeOddAutBase a s R ≤ B ∧
    HasBinaryCoreTerminalIn (HasEdgeOddAutTerminal a (oddPart n) R (B-edgeOddAutBase a s R)) G

private theorem edgeOddAutClass_le {m n : ℕ} (hn : 0<n) :
    gWith (EdgeOddAutClass m n) n ≤
      g (2^(n.factorization 2))*2^(edgeOddAutBudget (n.factorization 2) m+Nat.clog 2 (m+1)) := by
  classical
  let a := n.factorization 2
  let q := oddPart n
  let s := q.log2+1
  let B := edgeOddAutBudget a m
  let C (R : Fin (m+1)) (G : FiniteGrp.{0}) :=
    edgeOddAutBase a s R ≤ B ∧ HasBinaryCoreTerminalIn (HasEdgeOddAutTerminal a q R (B-edgeOddAutBase a s R)) G
  have hcell (R : Fin (m+1)) : gWith (C R) n ≤ g (2^a)*2^B := by
    by_cases hb : edgeOddAutBase a s R ≤ B
    · apply (Higman.gWith_le_of_order_cover (Q := HasBinaryCoreTerminalIn (HasEdgeOddAutTerminal a q R (B-edgeOddAutBase a s R))) (fun _ _ h => h.2)).trans
      have h := gWith_edgeOddAutLift_le (a:=a) (R:=R.val) (H:=B-edgeOddAutBase a s R) (odd_oddPart hn.ne') (Nat.lt_log2_self (n:=q)).le
      rw [show 2^a*q=n from two_pow_mul_oddPart n, Nat.add_sub_of_le hb] at h
      exact h
    · have h0 (G : FiniteGrp.{0}) : ¬ C R G := fun h => hb h.1
      simp [gWith,h0]
  calc
    _ ≤ ∑ R, gWith (C R) n := by
      apply Higman.gWith_le_sum_of_order_cover
      rintro G _ ⟨R,hR,hb,h⟩
      exact ⟨⟨R,by omega⟩,hb,h⟩
    _ ≤ ∑ _ : Fin (m+1), g (2^a)*2^B := sum_le_sum fun R _ => hcell R
    _ ≤ _ := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_add]
      apply (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < 2) (m+1))).trans_eq
      ac_rfl

/-- Above any moving odd cutoff, the dyadic sum of the automorphism-coded extensions has vanishing relative mass. -/
theorem eventually_mul_sum_edgeOddAut_le {M C : ℕ} (hpower : PowerUpperBound M C)
    (b : ℕ → ℕ) (hb : Tendsto b atTop atTop) (L : ℕ) :
    ∀ᶠ m : ℕ in atTop, L * (∑ n ∈ (Ico 1 (2^m)).filter (fun n => b m < oddPart n),
      gWith (EdgeOddAutClass m n) n) ≤ g (2^m) := by
  classical
  obtain ⟨C',hpow⟩ := exists_powerUpperBound_zero hpower
  filter_upwards [eventually_relative_gap_of_moving_odd_part hb 5,
    eventually_ge_atTop (L*C'+7)] with m hcut hm
  let S := (Ico 1 (2^m)).filter (fun n => b m < oddPart n)
  let f (n : ℕ) := gWith (EdgeOddAutClass m n) n
  change L*(∑ n ∈ S, f n) ≤ _
  rw [← sum_filter_ne_zero]
  apply mul_sum_le_of_relative_dyadic_gap_by_binary_exponent hpow (by omega) ((filter_subset _ _).trans (filter_subset _ _))
  intro n hn
  obtain ⟨hn,hpos⟩ := mem_filter.mp hn
  obtain ⟨hn,hbq⟩ := mem_filter.mp hn
  obtain ⟨hn,hnm⟩ := mem_Ico.mp hn
  let a := n.factorization 2
  let t := m-(a+1)
  let g₀ := higmanExponent m-higmanExponent (a+1)
  let l := Nat.clog 2 (m+1)
  have ht : 5 ≤ t := hcut n hnm hbq
  have hg₀ : 0 ≤ g₀ := by
    have h := higmanExponent_add_relative_gap_ge a t ht
    rw [show a+1+t=m by dsimp [t]; omega] at h
    exact (by positivity : (0:ℝ) ≤ 2/9*(a:ℝ)^2*t).trans h
  have hc : Nat.clog 2 (L*m*C') ≤ 2*l := by
    apply Nat.clog_le_of_le_pow
    rw [pow_mul']
    have h : m+1 ≤ 2^l := Nat.le_pow_clog (by decide : 1<2) (m+1)
    calc
      L*m*C' = (L*C')*m := by ring
      _ ≤ (2^l)*(2^l) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := (pow_two _).symm
  have hB : 0 < edgeOddAutBudget a m := by
    by_contra! h
    have hz (G : FiniteGrp.{0}) : ¬ EdgeOddAutClass m n G := by
      rintro ⟨R,_,hR,_⟩
      change edgeOddAutBase a ((oddPart n).log2+1) R ≤ edgeOddAutBudget a m at hR
      unfold edgeOddAutBase at hR
      omega
    exact hpos (by simp [f,gWith,hz])
  refine ⟨Nat.zero_le _,_,edgeOddAutClass_le hn,?_⟩
  have hnat : edgeOddAutBudget a m+l+t+Nat.clog 2 (L*m*C') ≤ ⌊g₀⌋₊ := by
    change 0 < ⌊g₀⌋₊ - (t+3*l) at hB
    change (⌊g₀⌋₊ - (t+3*l))+l+t+_ ≤ _
    omega
  exact (show ((edgeOddAutBudget a m+l+t+Nat.clog 2 (L*m*C') : ℕ) : ℝ) ≤ ⌊g₀⌋₊ by exact_mod_cast hnat).trans (Nat.floor_le hg₀)

end Erdos1160

/-- info: 'Erdos1160.eventually_mul_sum_edgeOddAut_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.eventually_mul_sum_edgeOddAut_le
