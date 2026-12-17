module

public import Erdos1160.OddHolomorphCoreCount
public import Erdos1160.RelativeDyadicGapCount
import Erdos1160.OrderSixtyFourCount
import Erdos1160.TwoGroupExtremeRanks
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.RelativeSmallOddArithmetic
import Erdos1160.SylowCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A shorter-order induction for canonical binary quotients -/

@[expose] public section

open Finset

namespace Erdos1160

private theorem g_two_pow_nine_mul_le {M t : ℕ} (hM : M ≤ 9*(t+1)+1) (hpower : PowerUpperBound M 16) :
    g (2^(9*(t+1))) ≤ 2^(54*(t+1)^3) := by
  let z := 9*(t+1)
  have h := hpower z (by dsimp [z]; omega)
  have he : 4+(higmanExponent (z+1)-(z:ℝ)) ≤ ((54*(t+1)^3 : ℕ) : ℝ) := by
    dsimp [higmanExponent,z]
    push_cast
    nlinarith only [sq_nonneg (t : ℝ),Nat.cast_nonneg (α := ℝ) t]
  have hh : (g (2^z) : ℝ) ≤ (2 : ℝ)^(54*(t+1)^3 : ℕ) := by
    calc
      _ ≤ (16 : ℝ)*2^(higmanExponent (z+1)-(z:ℝ)) := h
      _ = (2 : ℝ)^(4+(higmanExponent (z+1)-(z:ℝ))) := by
        rw [Real.rpow_add (by norm_num)]
        norm_num
      _ ≤ _ := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he
  exact_mod_cast hh

private theorem gWith_shortTerminal_le {m v t B : ℕ} (hv : 0 < v) (ht : 216 ≤ t)
    (hz : 9*(t+1) < m) (hp : FinitePointwise m) (hbits : g (2^(9*(t+1))) ≤ 2^B) :
    gWith (fun D => Nat.card D ≤ 2^(9*(t+1))) v ≤ 2^B := by
  by_cases h : v ≤ 2^(9*(t+1))
  · have hg : g v ≤ g (2^(9*(t+1))) := by
      rcases lt_or_eq_of_le h with h | h
      · exact hp (9*(t+1)) (by omega) hz v hv h
      · rw [h]
    exact ((Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite v)).trans hg).trans
      hbits
  · have hc : gWith (fun D => Nat.card D ≤ 2^(9*(t+1))) v ≤ gWith (fun _ => False) v :=
      Higman.gWith_le_of_order_cover fun D hD hp => h (hD ▸ hp)
    exact hc.trans (by simp [gWith])

private theorem gWith_shortTerminalLift_le_of_bits {a q s t m B : ℕ} (hq : Odd q) (hs : q ≤ 2^s)
    (ht : 216 ≤ t) (hz : 9*(t+1) < m) (hp : FinitePointwise m) (hbits : g (2^(9*(t+1))) ≤ 2^B) :
    gWith (HasBinaryCoreTerminalIn (fun D => Nat.card D ≤ 2^(9*(t+1)))) (2^a*q) ≤
      g (2^a)*2^(a+B+(a^2+a*(s+2))) := by
  apply (gWith_binary_core_terminal_le_of_sized_census hq _ (fun u _ =>
    gWith_shortTerminal_le (Nat.mul_pos (Nat.two_pow_pos u) hq.pos) ht hz hp hbits)).trans
  apply Nat.mul_le_mul_left
  have hi : min a q + 1 ≤ 2^a :=
    (Nat.add_le_add_right (min_le_left _ _) 1).trans (Nat.lt_two_pow_self (n := a))
  have h3 : 3*q ≤ 2^(s+2) := by
    rw [pow_add,mul_comm (2^s)]
    exact Nat.mul_le_mul (by decide) hs
  have hm : (3*q)^a ≤ 2^(a*(s+2)) := by
    rw [Nat.mul_comm a,pow_mul]
    exact Nat.pow_le_pow_left h3 _
  conv_rhs => rw [pow_add,pow_add 2 a (B),pow_add 2 (a^2)]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hi) (Nat.mul_le_mul_left _ hm)

/-- At a fixed exponent, the pointwise comparisons at smaller exponents count all types of short terminal groups. -/
theorem gWith_inductiveShortTerminalLift_le {a q s t m : ℕ} (hq : Odd q) (hs : q ≤ 2^s)
    (ht : 216 ≤ t) (hz : 9*(t+1) < m) (hp : FinitePointwise m) (hpower : PowerUpperBound 56 16) :
    gWith (HasBinaryCoreTerminalIn (fun D => Nat.card D ≤ 2^(9*(t+1)))) (2^a*q) ≤
      g (2^a)*2^(a+54*(t+1)^3+(a^2+a*(s+2))) :=
  gWith_shortTerminalLift_le_of_bits hq hs ht hz hp (g_two_pow_nine_mul_le (by omega) hpower)

private theorem shortTerminal_gap_of_bits {a s t B : ℕ} (ht : 216 ≤ t)
    (ha : 16*(t+1) ≤ a) (hs : s ≤ t+1)
    (hcube : 9*B+20*a^2 ≤ 2*a^2*t) :
    ((a+B+(a^2+a*(s+2)) : ℕ) : ℝ)+2*((a+1+t : ℕ) : ℝ) ≤
      higmanExponent (a+1+t)-higmanExponent (a+1) := by
  have hprod : a*(s+2) ≤ a^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_left _ (by omega)
  have hlin := Nat.mul_le_mul_right a (show 45 ≤ 2*a by omega)
  have hm : a+1+t ≤ 2*a := by omega
  have hcost : 9*((a+B+(a^2+a*(s+2)))+2*(a+1+t)) ≤ 2*a^2*t := by
    nlinarith only [hcube,hprod,hlin,hm]
  apply le_trans _ (higmanExponent_add_relative_gap_ge a t (by omega))
  have hreal : (9 : ℝ)*(((a+B+(a^2+a*(s+2)))+2*(a+1+t) : ℕ) : ℝ) ≤
      2*(a : ℝ)^2*t := by exact_mod_cast hcost
  push_cast at hreal ⊢
  linarith only [hreal]

private theorem inductiveShortTerminal_gap {a s t : ℕ} (ht : 216 ≤ t)
    (ha : 16*(t+1) ≤ a) (hs : s ≤ t+1) :
    ((a+54*(t+1)^3+(a^2+a*(s+2)) : ℕ) : ℝ)+2*((a+1+t : ℕ) : ℝ) ≤
      higmanExponent (a+1+t)-higmanExponent (a+1) := by
  have hcube : 9*(54*(t+1)^3)+20*a^2 ≤ 2*a^2*t := by
    have h1 := Nat.mul_le_mul_right (2*t-20) (Nat.pow_le_pow_left ha 2)
    have h2 := Nat.mul_le_mul_left ((t+1)^2) (show 486*(t+1) ≤ 256*(2*t-20) by omega)
    have h3 := congrArg (fun k => a^2*k) (show (2*t-20)+20=2*t by omega)
    nlinarith only [h1,h2,h3]
  exact shortTerminal_gap_of_bits ht ha hs hcube

/-- Only the order of the quotient by the largest normal binary subgroup is restricted. -/
def InductiveShortTerminalEdgeClass (m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  let a := n.factorization 2
  let t := m-(a+1)
  216 ≤ t ∧ 16*(t+1) ≤ a ∧
    HasBinaryCoreTerminalIn (fun D => Nat.card D ≤ 2^(9*(t+1))) G

/-- A terminal binary valuation at most eight times the gap is enough, at every terminal rank. -/
theorem inductiveShortTerminalEdgeClass_of_binary_exponent {m n : ℕ} {G : FiniteGrp.{0}}
    (P : Sylow 2 G) (hG : Nat.card G = n) (hnm : n < 2^m)
    (ht : 216 ≤ m-(n.factorization 2+1)) (ha : 16*(m-(n.factorization 2+1)+1) ≤ n.factorization 2)
    (hu : (Nat.card (G ⧸ P.normalCore)).factorization 2 ≤ 8*(m-(n.factorization 2+1)+1))
    : InductiveShortTerminalEdgeClass m n G := by
  let a := n.factorization 2
  let q := oddPart n
  let t := m-(a+1)
  have hq : Odd q := odd_oddPart (hG ▸ Nat.card_pos.ne')
  have he : 2^a*q = n := two_pow_mul_oddPart n
  have hqt : a+q.log2 < m := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_add]
    exact ((Nat.mul_le_mul_left _ (Nat.log2_self_le hq.pos.ne')).trans_eq he).trans_lt hnm
  have hqs : q ≤ 2^(t+1) := (Nat.lt_log2_self (n := q)).le.trans
    (Nat.pow_le_pow_right Nat.two_pos (by dsimp [t]; omega))
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨u,_,hD,_⟩ := exists_card_sylow_core_quotient P (hG.trans he.symm) hq.not_two_dvd_nat
  have hfac : (Nat.card (G ⧸ P.normalCore)).factorization 2 = u := by
    rw [hD,Nat.factorization_mul (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) hq.pos.ne',
      Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd hq.not_two_dvd_nat,add_zero]
  refine ⟨ht,ha,P,?_⟩
  change Nat.card (G ⧸ P.normalCore) ≤ 2^(9*(t+1))
  rw [hD,show 9*(t+1)=8*(t+1)+(t+1) by omega,pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right Nat.two_pos (hfac ▸ hu)) hqs

/-- In the transition range the midpoint lies above the power cutoff. Its count
fits the dyadic gap even when the terminal exponent lies below the cutoff. -/
private theorem shortTerminal_midpoint_gap {a s w b : ℕ} (hw : 217≤w) (ha : a≤21*w) (hs : s≤w)
    (hb : 108*b ≤ (a+w)^3+540) :
    ((a+b+(a^2+a*(s+2)) : ℕ) : ℝ)+2*((a+w : ℕ) : ℝ) ≤
      higmanExponent (a+w)-higmanExponent (a+1) := by
  have haR : (a:ℝ)≤21*w := by exact_mod_cast ha
  have hwR : (217:ℝ)≤w := by exact_mod_cast hw
  have hsR : (s:ℝ)≤w := by exact_mod_cast hs
  have hbR : 108*(b:ℝ)≤(a+w)^3+540 := by exact_mod_cast hb
  have h₁ := mul_le_mul_of_nonneg_right haR (sq_nonneg (a:ℝ))
  have h₂ := mul_le_mul_of_nonneg_right haR (Nat.cast_nonneg (α:=ℝ) a)
  have h₃ := mul_le_mul_of_nonneg_right hwR (mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) (Nat.cast_nonneg (α:=ℝ) w))
  have h₄ := mul_le_mul_of_nonneg_right hwR (Nat.cast_nonneg (α:=ℝ) a)
  have h₅ := mul_le_mul_of_nonneg_right hwR (sq_nonneg (w:ℝ))
  have h₆ := mul_le_mul_of_nonneg_right hwR (Nat.cast_nonneg (α:=ℝ) w)
  have h₇ := mul_le_mul_of_nonneg_left hsR (Nat.cast_nonneg (α:=ℝ) a)
  unfold higmanExponent
  push_cast
  nlinarith only [hbR,h₁,h₂,h₃,h₄,h₅,h₆,h₇,hwR]

private theorem g_two_pow_le_midpoint_bits {M k : ℕ} (hM : M≤k+1) (hpower : PowerUpperBound M 16) :
    g (2^k) ≤ 2^(5+2*k^3/27) := by
  let b := 2*k^3/27
  have hlow : 2*k^3≤27*b+26 := by dsimp [b]; omega
  have hR : 2*(k:ℝ)^3 ≤ 27*(b:ℝ)+26 := by exact_mod_cast hlow
  have he : 4+(higmanExponent (k+1)-(k:ℝ)) ≤ ((5+b:ℕ):ℝ) := by
    dsimp [higmanExponent]
    push_cast
    nlinarith only [hR,sq_nonneg (k:ℝ),Nat.cast_nonneg (α:=ℝ) k]
  have h : (g (2^k):ℝ) ≤ (2:ℝ)^(5+b:ℕ) := by
    calc
      _ ≤ (16:ℝ)*2^(higmanExponent (k+1)-(k:ℝ)) := hpower k hM
      _ = (2:ℝ)^(4+(higmanExponent (k+1)-(k:ℝ))) := by rw [Real.rpow_add (by norm_num)]; norm_num
      _ ≤ _ := by rw [←Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he
  exact_mod_cast h

private theorem exists_shortTerminal_bits_of_later_power {M m a s t : ℕ} (hpower : PowerUpperBound M 16)
    (hm : M≤1954 ∨ 2*M≤m) (hmt : a+1+t=m) (ht : 216≤t) (ha : 16*(t+1)≤a) (hs : s≤t+1) :
    ∃ B : ℕ, g (2^(9*(t+1)))≤2^B ∧ ((a+B+(a^2+a*(s+2)) : ℕ):ℝ)+2*(m:ℝ) ≤
      higmanExponent m-higmanExponent (a+1) := by
  let w := t+1
  have hw : 217≤w := by dsimp [w]; omega
  have hmw : a+w=m := by dsimp [w]; omega
  by_cases hM : M≤9*(t+1)+1
  · exact ⟨_,g_two_pow_nine_mul_le hM hpower,hmt ▸ inductiveShortTerminal_gap ht ha hs⟩
  have hm₂ : 2*M≤m := by omega
  by_cases hl : 21*w≤a
  · have hcost : (9*w)^3/8+3*(9*w)≤92*w^3 := by
      have h₁ := Nat.div_mul_le_self ((9*w)^3) 8
      have h₂ := Nat.mul_le_mul_right w (Nat.pow_le_pow_left hw 2)
      nlinarith only [h₁,h₂]
    have hcount := (g_two_pow_le_rank_cubic (9*w)).trans (Nat.pow_le_pow_right Nat.two_pos hcost)
    have hcube : 9*(92*w^3)+20*a^2≤2*a^2*t := by
      have h₁ := Nat.mul_le_mul_right (2*t-20) (Nat.pow_le_pow_left hl 2)
      have h₂ := Nat.mul_le_mul_left (w^2) (show 828*w≤441*(2*t-20) by dsimp [w]; omega)
      have h₃ := congrArg (fun k => a^2*k) (show (2*t-20)+20=2*t by omega)
      nlinarith only [h₁,h₂,h₃]
    exact ⟨_,hcount,hmt ▸ shortTerminal_gap_of_bits ht ha hs hcube⟩
  · let k := m/2
    have hk : M≤k := by dsimp [k]; omega
    have hz : 9*(t+1)≤k := by omega
    have hb : 108*(5+2*k^3/27) ≤ (a+w)^3+540 := by
      have h₁ := Nat.div_mul_le_self (2*k^3) 27
      have h₂ := Nat.pow_le_pow_left (show 2*k≤a+w by dsimp [k]; omega) 3
      nlinarith only [h₁,h₂]
    refine ⟨_,(g_pow_mono hz).trans (g_two_pow_le_midpoint_bits (by omega : M≤k+1) hpower),?_⟩
    rw [←hmw]
    exact shortTerminal_midpoint_gap hw (by omega) hs hb

/-- A later power estimate suffices from twice its cutoff. Cutoffs through 1954 already cover
every terminal exponent in this family. -/
theorem mul_sum_inductiveShortTerminal_le_of_later_power {M C m L : ℕ} (hm : 7 ≤ m) (hL : L*16 ≤ 2^m)
    (hM : M≤1954 ∨ 2*M≤m) (hp : FinitePointwise m) (hpower : PowerUpperBound M C) (hC : C≤16) :
    L*(∑ n ∈ Ico 1 (2^m), gWith (InductiveShortTerminalEdgeClass m n) n) ≤ g (2^m) := by
  classical
  have hpower' : PowerUpperBound M 16 := fun k hk =>
    (hpower k hk).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (by positivity))
  let I := Ico 1 (2 ^ m)
  let F (n : ℕ) := gWith (InductiveShortTerminalEdgeClass m n) n
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
  calc
    _ = ∑ n ∈ I, L * 2 ^ m * F n := by rw [← mul_sum]; ring
    _ ≤ ∑ _ ∈ I, g (2 ^ m) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hn₁, hnm⟩ := mem_Ico.mp hn
      let a := n.factorization 2
      let q := oddPart n
      let t := m - (a + 1)
      by_cases hrow : 216 ≤ t ∧ 16*(t+1) ≤ a
      · obtain ⟨ht, hta⟩ := hrow
        have hq := odd_oddPart (by omega : n ≠ 0)
        have he : 2 ^ a * q = n := two_pow_mul_oddPart n
        have hstep : a + q.log2 < m := by
          apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
          rw [pow_add]
          exact ((Nat.mul_le_mul_left _ (Nat.log2_self_le hq.pos.ne')).trans_eq he).trans_lt hnm
        have hs : q.log2 ≤ t := by dsimp [t]; omega
        have hmt : a + 1 + t = m := by dsimp [t]; omega
        let z := 9*(t+1)
        have hz : z < m := by dsimp [z]; omega
        have hg : F n ≤ gWith (HasBinaryCoreTerminalIn (fun D => Nat.card D ≤ 2^z)) n :=
          Higman.gWith_le_of_order_cover (fun _ _ h => h.2.2)
        obtain ⟨B,hbits,hgap⟩ := exists_shortTerminal_bits_of_later_power hpower' hM hmt ht hta
          (Nat.add_le_add_right hs 1)
        have hcount := hg.trans (show gWith (HasBinaryCoreTerminalIn (fun D => Nat.card D ≤ 2^z)) n ≤ _ from
          he ▸ gWith_shortTerminalLift_le_of_bits (a := a) hq (Nat.lt_log2_self (n := q)).le ht hz hp hbits)
        apply class_count_le_of_relative_dyadic_gap hpower' (by omega : M ≤ a+1) hm hL hcount
        exact hgap
      · have hzero : F n = 0 := by
          have hc (G : FiniteGrp.{0}) : ¬ InductiveShortTerminalEdgeClass m n G := fun h => hrow ⟨h.1,h.2.1⟩
          simp [F, gWith, hc]
        simp [hzero]
    _ = I.card * g (2 ^ m) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by dsimp [I]; rw [Nat.card_Ico]; exact Nat.sub_le _ _)

/-- The same-exponent conclusion uses only earlier pointwise comparisons. -/
theorem mul_sum_inductiveShortTerminal_le {m L : ℕ} (hm : 7 ≤ m) (hL : L*16 ≤ 2^m)
    (hp : FinitePointwise m) (hpower : PowerUpperBound 56 16) :
    L*(∑ n ∈ Ico 1 (2^m), gWith (InductiveShortTerminalEdgeClass m n) n) ≤ g (2^m) :=
  mul_sum_inductiveShortTerminal_le_of_later_power hm hL (Or.inl (by decide)) hp hpower le_rfl

end Erdos1160

/-- info: 'Erdos1160.mul_sum_inductiveShortTerminal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_inductiveShortTerminal_le

/-- info: 'Erdos1160.mul_sum_inductiveShortTerminal_le_of_later_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_inductiveShortTerminal_le_of_later_power
