module

public import Erdos1160.OddRadicalFixedQuotientCensus
public import Erdos1160.BinaryCentralizerJointOddAction
public import Erdos1160.EdgeOddCentralizerTail
import all Erdos1160.EdgeOddCentralizerTail
import all Erdos1160.BinaryLinearCoreCoverage
import all Erdos1160.VariableOddBinaryLightTail
import Erdos1160.RelativeSmallOddArithmetic
import OddOrder.FeitThompson
import Mathlib.Algebra.Order.Floor.Semiring

/-! # The moving-tail contribution of a fixed centralizer quotient -/

@[expose] public section

open Filter Finset

namespace Erdos1160

/-- Mark the automorphism coordinates and the odd center that forms the exact kernel. -/
def HasOddRadicalFixedAction (L : FiniteGrp.{0}) {G : FiniteGrp.{0}} (P : Sylow 2 G) : Prop :=
  let K := P.normalCore
  let W := binaryCoreCentralizerImage P
  ∃ H : Subgroup W, Odd (Nat.card H) ∧
    ∃ F : (G ⧸ K) →* MulAut (Multiplicative (Fin (Group.rank K) → ZMod 2)) × (MulAut H × MulAut L),
      F.ker = ((Subgroup.center H).map H.subtype).map W.subtype

/-- The canonical centralizer supplies a marked action at its realized radical-free quotient. -/
theorem exists_hasOddRadicalFixedAction {G : FiniteGrp.{0}} (P : Sylow 2 G) :
    let W := binaryCoreCentralizerImage P
    ∃ H : Subgroup W, H.Characteristic ∧ H ≤ solvableRadical W ∧ Odd (Nat.card H) ∧
      let C := Subgroup.centralizer (H : Set W)
      HasOddRadicalFixedAction (FiniteGrp.of (C ⧸ solvableRadical C)) P := by
  obtain ⟨H, hchar, hrad, ho, f, hf⟩ := exists_binary_core_joint_odd_action_with_exact_kernel P
  exact ⟨H, hchar, hrad, ho, H, ho, f, hf⟩

/-- A change of representative for the fixed quotient preserves the marked action. -/
theorem HasOddRadicalFixedAction.of_mulEquiv {G : FiniteGrp.{0}} {P : Sylow 2 G}
    {L L' : FiniteGrp.{0}} (h : HasOddRadicalFixedAction L P) (e : L ≃* L') :
    HasOddRadicalFixedAction L' P := by
  obtain ⟨H, ho, f, hf⟩ := h
  let V := Multiplicative (Fin (Group.rank P.normalCore) → ZMod 2)
  let j := (MulEquiv.refl (MulAut V)).prodCongr ((MulEquiv.refl (MulAut H)).prodCongr (MulAut.congr e))
  refine ⟨H, ho, j.toMonoidHom.comp f, ?_⟩
  rw [MonoidHom.ker_comp_of_injective _ _ j.injective, hf]

/-- The marked action gives an odd abelian extension of its image. -/
theorem hasOddRadicalFixedTerminal_of_action (L : FiniteGrp.{0}) {G : FiniteGrp.{0}}
    (P : Sylow 2 G) {n R : ℕ} (hG : Nat.card G=n) (h : HasOddRadicalFixedAction L P)
    (hr : Group.rank (G ⧸ P.normalCore) ≤ R) :
    HasBinaryCoreTerminalIn (HasOddRadicalFixedTerminal L (n.factorization 2) (oddPart n) R) G := by
  classical
  let K := P.normalCore
  let W := binaryCoreCentralizerImage P
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨H,ho,F,hF⟩ := h
  let N := Subgroup.center H
  let i := W.subtype.comp H.subtype
  have hi : F.ker = N.map i := by
    rw [hF, Subgroup.map_map]
  let e : N ≃* F.ker := (N.equivMapOfInjective i (W.subtype_injective.comp H.subtype_injective)).trans
    (MulEquiv.subgroupCongr hi.symm)
  let T := F.range
  let S : GroupExtension N (G ⧸ K) T :=
    changeKernel e (extensionOfQuotient F.ker (QuotientGroup.quotientKerEquivRange F))
  have hd : Group.rank K ≤ n.factorization 2 := by simpa only [K,hG] using rank_binary_core_le P
  have hc : Nat.card N * Nat.card T=Nat.card (G ⧸ K) := by
    simpa only [Nat.card_prod] using Nat.card_congr S.normalizedSection.coordinateEquiv
  have hv : Nat.card (G ⧸ K) / Nat.card N=Nat.card T := by rw [←hc,Nat.mul_div_cancel_left _ Nat.card_pos]
  have hw : Nat.card H ∣ oddPart n := by
    have hdiv : Nat.card H ∣ n := H.card_subgroup_dvd_card.trans <|
      W.card_subgroup_dvd_card.trans ((K.index_eq_card ▸ K.index_dvd_card).trans (dvd_of_eq hG))
    apply ((Nat.coprime_two_right.mpr ho).pow_right (n.factorization 2)).dvd_of_dvd_mul_left
    rwa [two_pow_mul_oddPart]
  have hRT : Group.rank T ≤ R := (Group.rank_le_of_surjective S.rightHom S.rightHom_surjective).trans hr
  refine ⟨P,Nat.card H,Nat.mem_divisors.mpr ⟨hw,(odd_oddPart (hG ▸ Nat.card_pos.ne')).pos.ne'⟩,
    Group.rank K,hd,FiniteGrp.of H,rfl,OddOrder.feitThompson ho,FiniteGrp.of T,hv.symm,
    ⟨⟨T.subtype,T.subtype_injective⟩,hRT⟩,hr,⟨S⟩⟩

theorem gWith_oddRadicalFixedLift_le (L : FiniteGrp.{0}) {a q s R : ℕ} (hq : Odd q) (hs : q≤2^s)
    (hL : 3*Nat.clog 2 (Nat.card (MulAut L)) ≤ s^2) :
    gWith (HasBinaryCoreTerminalIn (HasOddRadicalFixedTerminal L a q R)) (2^a*q) ≤
      g (2^a)*2^(edgeOddAutBase a s R+(s^2*R+2*s^3)) := by
  let b := a+3*s+(a^2+s^2)*R+(s^2*R+2*s^3)
  have h := gWith_binary_core_terminal_le_of_sized_census (a:=a) (c:=2^b) hq _
    (fun u _ => gWith_oddRadicalFixedTerminal_le L (Nat.mul_pos (Nat.two_pow_pos _) hq.pos)
      (by rw [show oddPart (2^u*q)=q from Nat.ordCompl_pow_mul_of_not_dvd u Nat.prime_two hq.not_two_dvd_nat]; exact hs)
      hq (dvd_mul_left q (2^u)) hs hL)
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

/-- The fixed action and terminal rank fit the full row allowance. -/
def OddRadicalFixedEdgeClass (L : FiniteGrp.{0}) (m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  let a := n.factorization 2
  let s := (oddPart n).log2+1
  3*Nat.clog 2 (Nat.card (MulAut L)) ≤ s^2 ∧
  ∃ P : Sylow 2 G, HasOddRadicalFixedAction L P ∧
    edgeOddCentralizerCost a s (Group.rank (G ⧸ P.normalCore))≤edgeOddAutBudget a m

/-- The fixed action fits in the one-fifth rank window. -/
theorem oddRadicalFixedEdgeClass_of_rank_window (L : FiniteGrp.{0}) {m n : ℕ} {G : FiniteGrp.{0}} (P : Sylow 2 G)
    (hn : 0<n) (hnm : n<2^m) (hact : HasOddRadicalFixedAction L P)
    (hL : 3*Nat.clog 2 (Nat.card (MulAut L)) ≤ ((oddPart n).log2+1)^2)
    (ht : 1024≤m-(n.factorization 2+1)) (ha : 16*(m-(n.factorization 2+1)+1)≤n.factorization 2)
    (hr : 5*Group.rank (G ⧸ P.normalCore)≤m-(n.factorization 2+1)) : OddRadicalFixedEdgeClass L m n G := by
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
  exact ⟨hL,P,hact,edgeOddAutBase_add_center_le_budget ht ha hs hr hm⟩

private theorem fixed_row_le (L : FiniteGrp.{0}) {m n : ℕ} (hn : 0<n) (hpos : gWith (OddRadicalFixedEdgeClass L m n) n≠0) :
    let a := n.factorization 2
    gWith (OddRadicalFixedEdgeClass L m n) n ≤ g (2^a)*2^(edgeOddAutBudget a m) ∧
      0<edgeOddAutBudget a m := by
  let a := n.factorization 2
  let q := oddPart n
  let s := q.log2+1
  let B := edgeOddAutBudget a m
  let c := a^2+2*s^2
  let E₀ := edgeOddCentralizerCost a s 0
  let R := (B-E₀)/c
  have hc : 0<c := by dsimp [c,s]; positivity
  have hL : 3*Nat.clog 2 (Nat.card (MulAut L)) ≤ s^2 := by
    by_contra h
    have hnone (G : FiniteGrp.{0}) : ¬OddRadicalFixedEdgeClass L m n G := fun hg => h hg.1
    exact hpos (by simp [gWith,hnone])
  have hzero : E₀≤B := by
    by_contra h
    have hnone (G : FiniteGrp.{0}) : ¬OddRadicalFixedEdgeClass L m n G := by
      rintro ⟨_,P,_,hp⟩
      change edgeOddCentralizerCost a s _≤B at hp
      rw [cost_eq] at hp
      exact h ((Nat.le_add_right ..).trans hp)
    exact hpos (by simp [gWith,hnone])
  have hcost : edgeOddCentralizerCost a s R≤B := by
    rw [cost_eq]
    change E₀+((B-E₀)/c)*c≤B
    have h := Nat.div_mul_le_self (B-E₀) c
    omega
  have hcover : gWith (OddRadicalFixedEdgeClass L m n) n ≤
      gWith (HasBinaryCoreTerminalIn (HasOddRadicalFixedTerminal L a q R)) n := by
    apply Higman.gWith_le_of_order_cover
    rintro G hG ⟨_,P,hact,hr⟩
    apply hasOddRadicalFixedTerminal_of_action L P hG hact
    apply (Nat.le_div_iff_mul_le hc).mpr
    change edgeOddCentralizerCost a s _≤B at hr
    rw [cost_eq] at hr
    change E₀+Group.rank (G ⧸ P.normalCore)*c≤B at hr
    omega
  constructor
  · apply hcover.trans
    have h := gWith_oddRadicalFixedLift_le L (a:=a) (R:=R) (odd_oddPart hn.ne') (Nat.lt_log2_self (n:=q)).le hL
    rw [show 2^a*q=n from two_pow_mul_oddPart n] at h
    exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hcost))
  · have h : 0<E₀ := by dsimp [E₀,edgeOddCentralizerCost,edgeOddAutBase,s]; omega
    exact h.trans_le hzero

/-- The total contribution of the fixed quotient is negligible on every moving odd-part tail. -/
theorem eventually_mul_sum_oddRadicalFixedEdge_le (S₀ : FiniteGrp.{0}) {M C : ℕ} (hpower : PowerUpperBound M C)
    (b : ℕ → ℕ) (hb : Tendsto b atTop atTop) (L : ℕ) :
    ∀ᶠ m : ℕ in atTop, L * (∑ n ∈ (Ico 1 (2^m)).filter (fun n => b m < oddPart n),
      gWith (OddRadicalFixedEdgeClass S₀ m n) n) ≤ g (2^m) := by
  classical
  obtain ⟨C',hpow⟩ := exists_powerUpperBound_zero hpower
  filter_upwards [eventually_relative_gap_of_moving_odd_part hb 5,
    eventually_ge_atTop (L*C'+7)] with m hcut hm
  let S := (Ico 1 (2^m)).filter (fun n => b m < oddPart n)
  let f (n : ℕ) := gWith (OddRadicalFixedEdgeClass S₀ m n) n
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
  obtain ⟨hrow,hB⟩ := fixed_row_le S₀ hn hpos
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

/-- info: 'Erdos1160.hasOddRadicalFixedTerminal_of_action' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.hasOddRadicalFixedTerminal_of_action

/-- info: 'Erdos1160.gWith_oddRadicalFixedLift_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_oddRadicalFixedLift_le

/-- info: 'Erdos1160.eventually_mul_sum_oddRadicalFixedEdge_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.eventually_mul_sum_oddRadicalFixedEdge_le

/-- info: 'Erdos1160.exists_hasOddRadicalFixedAction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_hasOddRadicalFixedAction

/-- info: 'Erdos1160.HasOddRadicalFixedAction.of_mulEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.HasOddRadicalFixedAction.of_mulEquiv
