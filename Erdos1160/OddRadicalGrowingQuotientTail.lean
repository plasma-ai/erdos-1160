module

public import Erdos1160.OddRadicalGrowingQuotientCensus
public import Erdos1160.OddRadicalFixedQuotientTail
import all Erdos1160.EdgeOddCentralizerTail
import all Erdos1160.VariableOddBinaryLightTail
import Erdos1160.RelativeSmallOddArithmetic
import Mathlib.Algebra.Order.Floor.Semiring

/-! # Moving-tail coverage for growing centralizer quotients -/

@[expose] public section

open Filter Finset

namespace Erdos1160

/-- A fixed action enters the growing terminal census at the actual quotient order. -/
theorem hasOddRadicalGrowingTerminal_of_action (L : FiniteGrp.{0}) {G : FiniteGrp.{0}}
    (P : Sylow 2 G) {n x R : ℕ} (hG : Nat.card G=n) (hact : HasOddRadicalFixedAction L P)
    (hL : Nat.card L≤2^x) (hS : GrowingQuotientSocle x L) (hr : Group.rank (G ⧸ P.normalCore)≤R) :
    HasBinaryCoreTerminalIn (HasOddRadicalGrowingTerminal (n.factorization 2) (oddPart n) x R) G := by
  obtain ⟨T,w,hw,d,hd,H,hH,hs,hF⟩ := hasOddRadicalFixedTerminal_of_action L P hG hact hr
  exact ⟨T,w,hw,d,hd,H,hH,hs,Nat.card L,mem_Icc.mpr ⟨Nat.card_pos,hL⟩,L,rfl,hS,hF⟩

theorem gWith_oddRadicalGrowingLift_le {a q s x R : ℕ} (hq : Odd q) (hs : q≤2^s)
    (hscale : 24≤s) (hx : 12≤x) (hxs : 2*x≤s) :
    gWith (HasBinaryCoreTerminalIn (HasOddRadicalGrowingTerminal a q x R)) (2^a*q) ≤
      g (2^a)*2^(edgeOddAutBase a s R+(s^2*R+2*s^3)) := by
  let b := a+3*s+(a^2+s^2)*R+(s^2*R+2*s^3)
  have h := gWith_binary_core_terminal_le_of_sized_census (a:=a) (c:=2^b) hq _
    (fun u _ => gWith_oddRadicalGrowingTerminal_le (Nat.mul_pos (Nat.two_pow_pos _) hq.pos)
      (by rw [show oddPart (2^u*q)=q from Nat.ordCompl_pow_mul_of_not_dvd u Nat.prime_two hq.not_two_dvd_nat]; exact hs)
      hq (dvd_mul_left q (2^u)) hs hscale hx hxs)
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

/-- The binary action uses a quotient whose order and socle costs fit half the odd logarithm. -/
def OddRadicalGrowingEdgeClass (m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  let a := n.factorization 2
  let s := (oddPart n).log2+1
  let x := s/2
  ∃ (P : Sylow 2 G) (L : FiniteGrp.{0}), Nat.card L≤2^x ∧ GrowingQuotientSocle x L ∧
    HasOddRadicalFixedAction L P ∧ edgeOddCentralizerCost a s (Group.rank (G ⧸ P.normalCore))≤edgeOddAutBudget a m

/-- The canonical quotient supplies the class whenever its order and actual socle factors
fit the growing census on a row in the one-fifth rank window. -/
theorem exists_oddRadicalGrowingEdgeClass_of_rank_window {m n : ℕ} {G : FiniteGrp.{0}}
    (P : Sylow 2 G) (hn : 0<n) (hnm : n<2^m) (ht : 1024≤m-(n.factorization 2+1))
    (ha : 16*(m-(n.factorization 2+1)+1)≤n.factorization 2)
    (hr : 5*Group.rank (G ⧸ P.normalCore)≤m-(n.factorization 2+1)) :
    let s := (oddPart n).log2+1
    let W := binaryCoreCentralizerImage P
    ∃ H : Subgroup W, H.Characteristic ∧ H ≤ solvableRadical W ∧ Odd (Nat.card H) ∧
      let C := Subgroup.centralizer (H : Set W)
      let L := FiniteGrp.of (C ⧸ solvableRadical C)
      Nat.card L≤2^(s/2) → GrowingQuotientSocle (s/2) L → OddRadicalGrowingEdgeClass m n G := by
  obtain ⟨H,hchar,hrad,ho,hact⟩ := exists_hasOddRadicalFixedAction P
  refine ⟨H,hchar,hrad,ho,?_⟩
  intro C L hL hsoc
  obtain ⟨_,T,hT,hcost⟩ := oddRadicalFixedEdgeClass_of_rank_window _ P hn hnm hact
    (growing_quotient_aut_budget _ (s:=(oddPart n).log2+1) (x:=((oddPart n).log2+1)/2) hL (by omega)) ht ha hr
  exact ⟨T,_,hL,hsoc,hT,hcost⟩

/-- A diverging odd-part cutoff gives the logarithmic scale of the growing census. -/
theorem eventually_growing_quotient_scale (b : ℕ → ℕ) (hb : Tendsto b atTop atTop) :
    ∀ᶠ m : ℕ in atTop, ∀ n, b m < oddPart n → 24 ≤ (oddPart n).log2+1 := by
  filter_upwards [(tendsto_atTop.1 hb) (2^23)] with m hm
  intro n hn
  have hq : 2^23 ≤ oddPart n := hm.trans hn.le
  have hpos : 0<oddPart n := (Nat.two_pow_pos 23).trans_le hq
  have hlog := (Nat.le_log2 hpos.ne').mpr hq
  omega

private theorem growing_row_le {m n : ℕ} (hn : 0<n) (hscale : 24≤(oddPart n).log2+1) (hpos : gWith (OddRadicalGrowingEdgeClass m n) n≠0) :
    let a := n.factorization 2
    gWith (OddRadicalGrowingEdgeClass m n) n ≤ g (2^a)*2^(edgeOddAutBudget a m) ∧
      0<edgeOddAutBudget a m := by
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
    have hnone (G : FiniteGrp.{0}) : ¬OddRadicalGrowingEdgeClass m n G := by
      rintro ⟨P,_,_,_,_,hp⟩
      change edgeOddCentralizerCost a s _≤B at hp
      rw [cost_eq] at hp
      exact h ((Nat.le_add_right ..).trans hp)
    exact hpos (by simp [gWith,hnone])
  have hcost : edgeOddCentralizerCost a s R≤B := by
    rw [cost_eq]
    change E₀+((B-E₀)/c)*c≤B
    have h := Nat.div_mul_le_self (B-E₀) c
    omega
  have hcover : gWith (OddRadicalGrowingEdgeClass m n) n ≤
      gWith (HasBinaryCoreTerminalIn (HasOddRadicalGrowingTerminal a q (s/2) R)) n := by
    apply Higman.gWith_le_of_order_cover
    rintro G hG ⟨P,L,hL,hsoc,hact,hr⟩
    apply hasOddRadicalGrowingTerminal_of_action L P hG hact hL hsoc
    apply (Nat.le_div_iff_mul_le hc).mpr
    change edgeOddCentralizerCost a s _≤B at hr
    rw [cost_eq] at hr
    change E₀+Group.rank (G ⧸ P.normalCore)*c≤B at hr
    omega
  constructor
  · apply hcover.trans
    have h := gWith_oddRadicalGrowingLift_le (a:=a) (x:=s/2) (R:=R) (odd_oddPart hn.ne') (Nat.lt_log2_self (n:=q)).le hscale (by dsimp [s,q]; omega) (by omega)
    rw [show 2^a*q=n from two_pow_mul_oddPart n] at h
    exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hcost))
  · have h : 0<E₀ := by dsimp [E₀,edgeOddCentralizerCost,edgeOddAutBase,s]; omega
    exact h.trans_le hzero

/-- The total contribution of the growing quotients is negligible on every moving odd-part tail. -/
theorem eventually_mul_sum_oddRadicalGrowingEdge_le {M C : ℕ} (hpower : PowerUpperBound M C)
    (b : ℕ → ℕ) (hb : Tendsto b atTop atTop) (L : ℕ) :
    ∀ᶠ m : ℕ in atTop, L * (∑ n ∈ (Ico 1 (2^m)).filter (fun n => b m < oddPart n),
      gWith (OddRadicalGrowingEdgeClass m n) n) ≤ g (2^m) := by
  classical
  obtain ⟨C',hpow⟩ := exists_powerUpperBound_zero hpower
  filter_upwards [eventually_relative_gap_of_moving_odd_part hb 5,
    eventually_ge_atTop (L*C'+7),eventually_growing_quotient_scale b hb] with m hcut hm hscale
  let S := (Ico 1 (2^m)).filter (fun n => b m < oddPart n)
  let f (n : ℕ) := gWith (OddRadicalGrowingEdgeClass m n) n
  change L*(∑ n ∈ S, f n) ≤ _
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
  obtain ⟨hrow,hB⟩ := growing_row_le hn (hscale n hbq) hpos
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

end Erdos1160

/-- info: 'Erdos1160.exists_oddRadicalGrowingEdgeClass_of_rank_window' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_oddRadicalGrowingEdgeClass_of_rank_window

/-- info: 'Erdos1160.eventually_growing_quotient_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.eventually_growing_quotient_scale

/-- info: 'Erdos1160.eventually_mul_sum_oddRadicalGrowingEdge_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.eventually_mul_sum_oddRadicalGrowingEdge_le
