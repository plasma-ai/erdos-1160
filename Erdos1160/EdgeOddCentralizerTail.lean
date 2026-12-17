module

public import Erdos1160.EdgeOddCentralizerCoverage
public import Erdos1160.EdgeOddCentralizerWindow
import all Erdos1160.VariableOddBinaryLightTail
import Erdos1160.RelativeSmallOddArithmetic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Ring

/-! # The class count for odd centralizers with a low-rank terminal quotient -/

@[expose] public section

open Filter Finset

namespace Erdos1160

private theorem gWith_centralizerLift_le_of_census {a q s R : ℕ} (hq : Odd q) (hs : q≤2^s)
    (C : FiniteGrp.{0} → Prop)
    (hc : ∀ u ≤ a, gWith C (2^u*q) ≤ 2^(a+3*s+(a^2+s^2)*R+(s^2*R+2*s^3))) :
    gWith (HasBinaryCoreTerminalIn C) (2^a*q) ≤
      g (2^a)*2^(edgeOddAutBase a s R+(s^2*R+2*s^3)) := by
  let b := a+3*s+(a^2+s^2)*R+(s^2*R+2*s^3)
  have h := gWith_binary_core_terminal_le_of_sized_census (a:=a) (c:=2^b) hq C hc
  apply h.trans
  apply Nat.mul_le_mul_left
  have hi : min a q+1 ≤ 2^a := (Nat.add_le_add_right (min_le_left _ _) 1).trans (Nat.lt_two_pow_self (n:=a))
  have hq' : 3*q ≤ 2^(s+2) := by
    rw [pow_add,mul_comm (2^s)]
    exact Nat.mul_le_mul (by decide) hs
  have hp := Nat.pow_le_pow_left hq' a
  rw [←pow_mul,Nat.mul_comm (s+2)] at hp
  apply (Nat.mul_le_mul (Nat.mul_le_mul_right _ hi) (Nat.mul_le_mul_left _ hp)).trans_eq
  simp only [←pow_add]
  congr 1
  dsimp [b,edgeOddAutBase]
  omega

theorem gWith_oddCentralizerLift_le {a q s R : ℕ} (hq : Odd q) (hs : q≤2^s) :
    gWith (HasBinaryCoreTerminalIn (HasOddCentralizerTerminal a q R)) (2^a*q) ≤
      g (2^a)*2^(edgeOddAutBase a s R+(s^2*R+2*s^3)) := by
  apply gWith_centralizerLift_le_of_census hq hs
  intro u _
  exact gWith_oddCentralizerTerminal_le (Nat.mul_pos (Nat.two_pow_pos _) hq.pos)
    (by rw [show oddPart (2^u*q)=q from Nat.ordCompl_pow_mul_of_not_dvd u Nat.prime_two hq.not_two_dvd_nat]; exact hs)
    hq (dvd_mul_left q (2^u)) hs

def edgeOddCentralizerCost (a s R : ℕ) : ℕ := edgeOddAutBase a s R+(s^2*R+2*s^3)

private theorem cost_eq (a s R : ℕ) :
    edgeOddCentralizerCost a s R=edgeOddCentralizerCost a s 0+R*(a^2+2*s^2) := by
  unfold edgeOddCentralizerCost edgeOddAutBase
  ring

/-- The actual centralizer and terminal rank fit the full row allowance. -/
def OddCentralizerEdgeClass (m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  let a := n.factorization 2
  let s := (oddPart n).log2+1
  ∃ P : Sylow 2 G, Odd (Nat.card (binaryCoreCentralizerImage P)) ∧
    edgeOddCentralizerCost a s (Group.rank (G ⧸ P.normalCore))≤edgeOddAutBudget a m

private theorem edgeOddCentralizerCost_le_of_rank_window {m n R : ℕ}
    (hn : 0<n) (hnm : n<2^m)
    (ht : 1024≤m-(n.factorization 2+1)) (ha : 16*(m-(n.factorization 2+1)+1)≤n.factorization 2)
    (hr : 5*R≤m-(n.factorization 2+1)) :
    edgeOddCentralizerCost (n.factorization 2) ((oddPart n).log2+1) R≤edgeOddAutBudget (n.factorization 2) m := by
  let a := n.factorization 2
  let q := oddPart n
  let s := q.log2+1
  let t := m-(a+1)
  have hqt : a+q.log2 < m := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    rw [pow_add]
    exact ((Nat.mul_le_mul_left _ (Nat.log2_self_le (odd_oddPart hn.ne').pos.ne')).trans_eq (two_pow_mul_oddPart n)).trans_lt hnm
  change 1024≤t at ht
  have hm : a+1+t=m := by dsimp [t] at *; omega
  have hs : s≤t+1 := by dsimp [s]; omega
  exact edgeOddAutBase_add_center_le_budget ht ha hs hr hm

/-- Every odd canonical centralizer is covered in the one-fifth rank window, independently of all its Sylow factors. -/
theorem oddCentralizerEdgeClass_of_rank_window {m n : ℕ} {G : FiniteGrp.{0}} (P : Sylow 2 G)
    (hn : 0<n) (hnm : n<2^m) (ho : Odd (Nat.card (binaryCoreCentralizerImage P)))
    (ht : 1024≤m-(n.factorization 2+1)) (ha : 16*(m-(n.factorization 2+1)+1)≤n.factorization 2)
    (hr : 5*Group.rank (G ⧸ P.normalCore)≤m-(n.factorization 2+1)) : OddCentralizerEdgeClass m n G := by
  exact ⟨P,ho,edgeOddCentralizerCost_le_of_rank_window hn hnm ht ha hr⟩

private theorem centralizerEdgeRow_le {m n : ℕ} (C : FiniteGrp.{0} → Prop)
    (T : ℕ → FiniteGrp.{0} → Prop) (hpos : gWith C n ≠ 0)
    (hfamily : ∀ G : FiniteGrp.{0}, Nat.card G = n → C G →
      ∃ r, edgeOddCentralizerCost (n.factorization 2) ((oddPart n).log2+1) r ≤ edgeOddAutBudget (n.factorization 2) m ∧
        ∀ R, r ≤ R → HasBinaryCoreTerminalIn (T R) G)
    (hcount : ∀ R, gWith (HasBinaryCoreTerminalIn (T R)) n ≤
      g (2^(n.factorization 2))*2^(edgeOddCentralizerCost (n.factorization 2) ((oddPart n).log2+1) R)) :
    let a := n.factorization 2
    gWith C n ≤ g (2^a)*2^(edgeOddAutBudget a m) ∧ 0<edgeOddAutBudget a m := by
  let a := n.factorization 2
  let q := oddPart n
  let s := q.log2+1
  let B := edgeOddAutBudget a m
  let c := a^2+2*s^2
  let E₀ := edgeOddCentralizerCost a s 0
  let R := (B-E₀)/c
  have hc : 0<c := by dsimp [c,s]; positivity
  have hzero : E₀≤B := by
    by_contra h
    have hnone : {G : FiniteGrp.{0} | Nat.card G = n ∧ C G} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro G ⟨hG,hC⟩
      obtain ⟨r,hr,_⟩ := hfamily G hG hC
      change edgeOddCentralizerCost a s r ≤ B at hr
      rw [cost_eq] at hr
      exact h ((Nat.le_add_right ..).trans hr)
    exact hpos (by simp [gWith,hnone])
  have hcost : edgeOddCentralizerCost a s R≤B := by
    rw [cost_eq]
    change E₀+((B-E₀)/c)*c≤B
    have h := Nat.div_mul_le_self (B-E₀) c
    omega
  have hcover : gWith C n ≤ gWith (HasBinaryCoreTerminalIn (T R)) n := by
    apply Higman.gWith_le_of_order_cover
    intro G hG hC
    obtain ⟨r,hr,hG'⟩ := hfamily G hG hC
    apply hG' R
    apply (Nat.le_div_iff_mul_le hc).mpr
    change edgeOddCentralizerCost a s r ≤ B at hr
    rw [cost_eq] at hr
    change E₀+r*c≤B at hr
    omega
  constructor
  · apply hcover.trans
    exact (hcount R).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hcost))
  · have h : 0<E₀ := by dsimp [E₀,edgeOddCentralizerCost,edgeOddAutBase,s]; omega
    exact h.trans_le hzero

private theorem row_le {m n : ℕ} (hn : 0<n) (hpos : gWith (OddCentralizerEdgeClass m n) n≠0) :
    let a := n.factorization 2
    gWith (OddCentralizerEdgeClass m n) n ≤ g (2^a)*2^(edgeOddAutBudget a m) ∧
      0<edgeOddAutBudget a m := by
  apply centralizerEdgeRow_le (OddCentralizerEdgeClass m n)
    (HasOddCentralizerTerminal (n.factorization 2) (oddPart n)) hpos
  · rintro G hG ⟨P,ho,hr⟩
    exact ⟨Group.rank (G ⧸ P.normalCore),hr,fun R hR => hasOddCentralizerTerminal_of_odd_centralizer P hG ho hR⟩
  · intro R
    have h := gWith_oddCentralizerLift_le (a:=n.factorization 2) (R:=R)
      (odd_oddPart hn.ne') (Nat.lt_log2_self (n:=oddPart n)).le
    simpa only [two_pow_mul_oddPart,edgeOddCentralizerCost] using h

private theorem eventually_mul_sum_edgeCentralizer_le_of_count {M C : ℕ} (hpower : PowerUpperBound M C)
    (b : ℕ → ℕ) (hb : Tendsto b atTop atTop) (L : ℕ) (f : ℕ → ℕ → ℕ)
    (hrow : ∀ m n, 0<n → f m n≠0 →
      let a := n.factorization 2
      f m n ≤ g (2^a)*2^(edgeOddAutBudget a m) ∧ 0<edgeOddAutBudget a m) :
    ∀ᶠ m : ℕ in atTop, L * (∑ n ∈ (Ico 1 (2^m)).filter (fun n => b m < oddPart n), f m n) ≤ g (2^m) := by
  classical
  obtain ⟨C',hpow⟩ := exists_powerUpperBound_zero hpower
  filter_upwards [eventually_relative_gap_of_moving_odd_part hb 5,
    eventually_ge_atTop (L*C'+7)] with m hcut hm
  let S := (Ico 1 (2^m)).filter (fun n => b m < oddPart n)
  change L*(∑ n ∈ S, f m n) ≤ _
  rw [←sum_filter_ne_zero]
  apply mul_sum_le_of_relative_dyadic_gap_by_binary_exponent hpow (by omega) ((filter_subset _ _).trans (filter_subset _ _))
  intro n hn
  obtain ⟨hn,hpos⟩ := mem_filter.mp hn
  obtain ⟨hn,hbq⟩ := mem_filter.mp hn
  obtain ⟨hn,hnm⟩ := mem_Ico.mp hn
  let a := n.factorization 2
  let t := m-(a+1)
  let g₀ := higmanExponent m-higmanExponent (a+1)
  let l := Nat.clog 2 (m+1)
  obtain ⟨hrow,hB⟩ := hrow m n hn hpos
  have ht : 5≤t := hcut n hnm hbq
  have hg : 0≤g₀ := by
    have h := higmanExponent_add_relative_gap_ge a t ht
    rw [show a+1+t=m by dsimp [t]; omega] at h
    exact (by positivity : (0:ℝ) ≤ 2/9*(a:ℝ)^2*t).trans h
  have hc : Nat.clog 2 (L*m*C') ≤ 2*l := by
    apply Nat.clog_le_of_le_pow
    rw [pow_mul']
    have h : m+1≤2^l := Nat.le_pow_clog (by decide : 1<2) (m+1)
    calc
      L*m*C' = (L*C')*m := by ring
      _ ≤ (2^l)*(2^l) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := (pow_two _).symm
  refine ⟨Nat.zero_le _,edgeOddAutBudget a m,hrow,?_⟩
  have hnat : edgeOddAutBudget a m+t+Nat.clog 2 (L*m*C') ≤ ⌊g₀⌋₊ := by
    change 0<⌊g₀⌋₊-(t+3*l) at hB
    change (⌊g₀⌋₊-(t+3*l))+t+_≤_
    omega
  exact (show ((edgeOddAutBudget a m+t+Nat.clog 2 (L*m*C') : ℕ):ℝ) ≤ ⌊g₀⌋₊ by exact_mod_cast hnat).trans (Nat.floor_le hg)

/-- The total contribution of the odd centralizers in this rank window is negligible on every moving odd-part tail. -/
theorem eventually_mul_sum_oddCentralizerEdge_le {M C : ℕ} (hpower : PowerUpperBound M C)
    (b : ℕ → ℕ) (hb : Tendsto b atTop atTop) (L : ℕ) :
    ∀ᶠ m : ℕ in atTop, L * (∑ n ∈ (Ico 1 (2^m)).filter (fun n => b m < oddPart n),
      gWith (OddCentralizerEdgeClass m n) n) ≤ g (2^m) := by
  exact eventually_mul_sum_edgeCentralizer_le_of_count hpower b hb L
    (fun m n => gWith (OddCentralizerEdgeClass m n) n) (fun _ _ hn hpos => row_le hn hpos)

end Erdos1160

/-- info: 'Erdos1160.eventually_mul_sum_oddCentralizerEdge_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.eventually_mul_sum_oddCentralizerEdge_le
