module

public import Erdos1160.GrowingSectionCentralizerCubic
public import Erdos1160.OddHolomorphCoreCount
public import Erdos1160.RelativeDyadicGapCount
import Erdos1160.RelativeSmallOddArithmetic
import Erdos1160.SylowCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting the canonical quotient by the binary core directly -/

@[expose] public section

open Finset Filter

namespace Erdos1160

/-- The logarithmic size and the simple-type census refer to the whole terminal quotient. -/
def HasDirectGrowingTerminal (z : ℕ) (D : FiniteGrp.{0}) : Prop :=
  Nat.card D ≤ 2^z ∧ HasRadicalSocleOrdersIn (fun r => 3*(r*r.primeFactorsList.length) ≤ z^2) D

private theorem gWith_directGrowingTerminal_le {v z : ℕ} (hv : 0 < v) (hz : 12 ≤ z) :
    gWith (HasDirectGrowingTerminal z) v ≤ 2^(z^3+2*z) := by
  by_cases h : v ≤ 2^z
  · exact (Higman.gWith_le_of_order_cover (P := HasDirectGrowingTerminal z)
      (fun _ _ hD => hD.2)).trans (gWith_growingRegularSocle_le_binary_cubic hv h hz)
  · have hc : gWith (HasDirectGrowingTerminal z) v ≤ gWith (fun _ => False) v :=
      Higman.gWith_le_of_order_cover fun D hD hp => h (hD ▸ hp.1)
    exact hc.trans (by simp [gWith])

/-- The lifting cost is independent of the generator rank and of the centralizer order. -/
theorem gWith_directGrowingTerminalLift_le {a q s z : ℕ} (hq : Odd q)
    (hs : q ≤ 2^s) (hz : 12 ≤ z) :
    gWith (HasBinaryCoreTerminalIn (HasDirectGrowingTerminal z)) (2^a*q) ≤
      g (2^a)*2^(a+(z^3+2*z)+(a^2+a*(s+2))) := by
  apply (gWith_binary_core_terminal_le_of_sized_census hq _ (fun u _ =>
    gWith_directGrowingTerminal_le (Nat.mul_pos (Nat.two_pow_pos u) hq.pos) hz)).trans
  apply Nat.mul_le_mul_left
  have hi : min a q + 1 ≤ 2^a :=
    (Nat.add_le_add_right (min_le_left _ _) 1).trans (Nat.lt_two_pow_self (n := a))
  have h3 : 3*q ≤ 2^(s+2) := by
    rw [pow_add,mul_comm (2^s)]
    exact Nat.mul_le_mul (by decide) hs
  have hm : (3*q)^a ≤ 2^(a*(s+2)) := by
    rw [Nat.mul_comm a,pow_mul]
    exact Nat.pow_le_pow_left h3 _
  conv_rhs => rw [pow_add,pow_add 2 a (z^3+2*z),pow_add 2 (a^2)]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hi) (Nat.mul_le_mul_left _ hm)

/-- With a sixteen-to-one ratio, a quotient of logarithmic size three times the gap fits. -/
private theorem directGrowingTerminal_gap {a t s : ℕ} (ht : 72 ≤ t)
    (ha : 16*(t+1) ≤ a) (hs : s ≤ t+1) :
    let z := 3*(t+1)
    ((a+(z^3+2*z)+(a^2+a*(s+2)) : ℕ) : ℝ)+2*((a+1+t : ℕ) : ℝ) ≤
      higmanExponent (a+1+t)-higmanExponent (a+1) := by
  let z := 3*(t+1)
  have hcube : 9*z^3 ≤ a^2*t := by
    have h1 := Nat.mul_le_mul_right t (Nat.pow_le_pow_left ha 2)
    have h2 := Nat.mul_le_mul_left ((t+1)^2) (show 243*(t+1) ≤ 256*t by omega)
    dsimp [z]
    nlinarith only [h1,h2]
  have hprod : a*(s+2) ≤ a^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_left _ (by omega)
  have hpay := Nat.mul_le_mul_left (a^2) ht
  have hlin : a ≤ a^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hcost : 9*((a+(z^3+2*z)+(a^2+a*(s+2)))+2*(a+1+t)) ≤ 2*a^2*t := by
    have hz : 2*z ≤ a := by dsimp [z]; omega
    have hm : a+1+t ≤ 2*a := by omega
    nlinarith only [hcube,hprod,hpay,hlin,hz,hm]
  apply le_trans _ (higmanExponent_add_relative_gap_ge a t (by omega))
  have hreal : (9 : ℝ)*(((a+(z^3+2*z)+(a^2+a*(s+2)))+2*(a+1+t) : ℕ) : ℝ) ≤
      2*(a : ℝ)^2*t := by exact_mod_cast hcost
  change ((a+(z^3+2*z)+(a^2+a*(s+2)) : ℕ) : ℝ)+2*((a+1+t : ℕ) : ℝ) ≤ _
  push_cast at hreal ⊢
  linarith only [hreal]

/-- These groups have a short canonical quotient with a controlled census of simple socle types. -/
def DirectGrowingTerminalEdgeClass (m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  let a := n.factorization 2
  let t := m-(a+1)
  72 ≤ t ∧ 16*(t+1) ≤ a ∧ HasBinaryCoreTerminalIn (HasDirectGrowingTerminal (3*(t+1))) G

/-- A terminal binary valuation at most twice the gap is enough, at every terminal rank. -/
theorem directGrowingTerminalEdgeClass_of_binary_exponent {m n : ℕ} {G : FiniteGrp.{0}}
    (P : Sylow 2 G) (hG : Nat.card G = n) (hnm : n < 2^m)
    (ht : 72 ≤ m-(n.factorization 2+1)) (ha : 16*(m-(n.factorization 2+1)+1) ≤ n.factorization 2)
    (hu : (Nat.card (G ⧸ P.normalCore)).factorization 2 ≤ 2*(m-(n.factorization 2+1)+1))
    (hF : HasRadicalSocleOrdersIn
      (fun r => 3*(r*r.primeFactorsList.length) ≤ (3*(m-(n.factorization 2+1)+1))^2)
      (FiniteGrp.of (G ⧸ P.normalCore))) : DirectGrowingTerminalEdgeClass m n G := by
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
  refine ⟨ht,ha,P,?_,hF⟩
  change Nat.card (G ⧸ P.normalCore) ≤ 2^(3*(t+1))
  rw [hD,show 3*(t+1)=2*(t+1)+(t+1) by omega,pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right Nat.two_pos (hfac ▸ hu)) hqs

/-- Counting the terminal directly pays for every fixed multiple of the full dyadic interval. -/
theorem eventually_mul_sum_directGrowingTerminalEdge_le {M C : ℕ} (hpower : PowerUpperBound M C) (L : ℕ) :
    ∀ᶠ m : ℕ in atTop, L * (∑ n ∈ Ico 1 (2 ^ m), gWith (DirectGrowingTerminalEdgeClass m n) n) ≤ g (2 ^ m) := by
  classical
  filter_upwards [eventually_ge_atTop (2 * M + L * C + 10000)] with m hm
  let I := Ico 1 (2 ^ m)
  let F (n : ℕ) := gWith (DirectGrowingTerminalEdgeClass m n) n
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
      by_cases hrow : 72 ≤ t ∧ 16*(t+1) ≤ a
      · obtain ⟨ht, hta⟩ := hrow
        have hq := odd_oddPart (by omega : n ≠ 0)
        have he : 2 ^ a * q = n := two_pow_mul_oddPart n
        have hstep : a + q.log2 < m := by
          apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
          rw [pow_add]
          exact ((Nat.mul_le_mul_left _ (Nat.log2_self_le hq.pos.ne')).trans_eq he).trans_lt hnm
        have hs : q.log2 ≤ t := by dsimp [t]; omega
        have hmt : a + 1 + t = m := by dsimp [t]; omega
        let z := 3*(t+1)
        have hz : 12 ≤ z := by dsimp [z]; omega
        have hg : F n ≤ gWith (HasBinaryCoreTerminalIn (HasDirectGrowingTerminal z)) n :=
          Higman.gWith_le_of_order_cover (fun _ _ h => h.2.2)
        have hcount := hg.trans (show gWith (HasBinaryCoreTerminalIn (HasDirectGrowingTerminal z)) n ≤ _ from
          he ▸ gWith_directGrowingTerminalLift_le (a := a) hq (Nat.lt_log2_self (n := q)).le hz)
        apply class_count_le_of_relative_dyadic_gap hpower (by omega : M ≤ a+1) (by omega)
          ((by omega : L*C ≤ m).trans (Nat.lt_two_pow_self (n := m)).le) hcount
        simpa only [hmt] using directGrowingTerminal_gap ht hta (Nat.add_le_add_right hs 1)
      · have hzero : F n = 0 := by
          have hc (G : FiniteGrp.{0}) : ¬ DirectGrowingTerminalEdgeClass m n G := fun h => hrow ⟨h.1,h.2.1⟩
          simp [F, gWith, hc]
        simp [hzero]
    _ = I.card * g (2 ^ m) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by dsimp [I]; rw [Nat.card_Ico]; exact Nat.sub_le _ _)

end Erdos1160

/-- info: 'Erdos1160.eventually_mul_sum_directGrowingTerminalEdge_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.eventually_mul_sum_directGrowingTerminalEdge_le
