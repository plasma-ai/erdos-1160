module

public import Erdos1160.EdgeOddAutCoverage
public import Erdos1160.EdgeOddAutTail
import all Erdos1160.FullIndexPrimeSylowCount
import all Erdos1160.OddHolomorphCensus
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith

/-! # A rank window for abelian centralizer extensions near the dyadic edge -/

public section

namespace Erdos1160

/-- The marked quotient and the full Sylow relator allowance fit up to one sixth of the dyadic gap in generators. -/
theorem edgeOddAutBase_add_sylow_le_budget {a t s R m : ℕ} (ht : 1024 ≤ t)
    (ha : 16*(t+1) ≤ a) (hs : s ≤ t+1) (hR : 6*R ≤ t) (hm : a+1+t=m) :
    edgeOddAutBase a s R + (s^2*R+s^3) ≤ edgeOddAutBudget a m := by
  let l := Nat.clog 2 (m+1)
  have hl : l ≤ m := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n:=m))
  have hs₁ : 16*s ≤ a := (Nat.mul_le_mul_left 16 hs).trans ha
  have hs₂ := Nat.pow_le_pow_left hs₁ 2
  have hs₃ := Nat.mul_le_mul hs₂ (show s ≤ 2*t by omega)
  have hj := Nat.mul_le_mul (show 128*(a^2+2*s^2) ≤ 129*a^2 by nlinarith only [hs₂]) hR
  have ht₂ := Nat.mul_le_mul_left (a^2) ht
  have hsa := Nat.mul_le_mul_left a (show s ≤ a by omega)
  have haa : a ≤ a^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hnat : 9*(edgeOddAutBase a s R + (s^2*R+s^3) + t+3*l) ≤ 2*a^2*t := by
    unfold edgeOddAutBase
    nlinarith only [hs₃,hj,ht₂,hsa,haa,hl,hm,hs₁,ha,ht]
  have hreal : ((edgeOddAutBase a s R + (s^2*R+s^3) + t+3*l : ℕ) : ℝ) ≤
      2/9*(a:ℝ)^2*t := by
    have h : (9:ℝ)*((edgeOddAutBase a s R+(s^2*R+s^3)+t+3*l : ℕ) : ℝ) ≤ 2*(a:ℝ)^2*t := by exact_mod_cast hnat
    linarith
  have hgap := higmanExponent_add_relative_gap_ge a t (by omega)
  rw [hm] at hgap
  have hfloor := Nat.le_floor (hreal.trans hgap)
  change edgeOddAutBase a s R + (s^2*R+s^3) ≤
    ⌊higmanExponent m-higmanExponent (a+1)⌋₊-(m-(a+1)+3*l)
  omega

/-- This sufficient condition uses no representation of the odd kernel automorphisms by permutations. -/
theorem edgeOddAutClass_of_abelian_small_rank {G : FiniteGrp.{0}} (P : Sylow 2 G) {m n : ℕ}
    (hG : Nat.card G = n) (hn : n < 2^m)
    (hab : IsMulCommutative (binaryCoreCentralizerImage P))
    (ht : 1024 ≤ m-(n.factorization 2+1))
    (ha : 16*(m-(n.factorization 2+1)+1) ≤ n.factorization 2)
    (hrank : 6*Group.rank (G ⧸ P.normalCore) ≤ m-(n.factorization 2+1))
    (hloc : let W := binaryCoreCentralizerImage P
            let k := Nat.card W
            let v := Nat.card (G ⧸ P.normalCore) / k
            k.Coprime v ∨ ∃ p : ℕ, p.Prime ∧ k.Coprime (v/p^v.factorization p) ∧
              (v.factorization p+1).choose 2 ≤ ((oddPart n).log2+1)^2) :
    EdgeOddAutClass m n G := by
  let a := n.factorization 2
  let t := m-(a+1)
  let q := oddPart n
  let s := q.log2+1
  let R := Group.rank (G ⧸ P.normalCore)
  let W := binaryCoreCentralizerImage P
  let k := Nat.card W
  let v := Nat.card (G ⧸ P.normalCore)/k
  let B := edgeOddAutBudget a m
  let H := B-edgeOddAutBase a s R
  have hpos := odd_oddPart (show n≠0 by rw [←hG]; exact Nat.card_pos.ne')
  have hm : a+1+t=m := by change 1024≤t at ht; dsimp [t] at *; omega
  have hqt : a+q.log2 < m := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    rw [pow_add]
    exact ((Nat.mul_le_mul_left _ (Nat.log2_self_le hpos.pos.ne')).trans_eq (two_pow_mul_oddPart n)).trans_lt hn
  have hs : s≤t+1 := by dsimp [s]; omega
  have hcost := edgeOddAutBase_add_sylow_le_budget ht ha hs hrank hm
  change edgeOddAutBase a s R+(s^2*R+s^3)≤B at hcost
  have hH : s^2*R+s^3≤H := by dsimp only [H]; omega
  let : IsMulCommutative W := hab
  let z := (MulEquiv.subgroupCongr (Subgroup.center_eq_top (G:=W))).trans Subgroup.topEquiv
  have hdiv : k ∣ q := by
    change Nat.card W ∣ oddPart n
    rw [← hG,← Nat.card_congr z.toEquiv]
    exact card_binary_core_center_dvd_oddPart P
  have hlog : k.log2 ≤ q.log2 := (Nat.le_log2 hpos.pos.ne').mpr
    ((Nat.log2_self_le Nat.card_pos.ne').trans (Nat.le_of_dvd hpos.pos hdiv))
  have hN : Group.rank W ≤ s := ((rank_le_prime_factor_length W).trans (factors_le_log_bits Nat.card_pos)).trans (hlog.trans (Nat.le_succ _))
  have hk : k≤2^s := (Nat.le_of_dvd hpos.pos hdiv).trans (Nat.lt_log2_self (n:=q)).le
  have hv : 0<v := Nat.div_pos (Nat.card_le_card_of_injective W.subtype W.subtype_injective) Nat.card_pos
  have hlocal : ∃ p : ℕ, p.Prime ∧ k.Coprime (v/p^v.factorization p) ∧ (v.factorization p+1).choose 2 ≤ s^2 := by
    rcases hloc with hc | h
    · obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (v+1)
      have hn : ¬ p ∣ v := fun h => (Nat.not_le_of_lt hp) (Nat.le_of_dvd hv h)
      exact ⟨p,hprime,by simpa [Nat.factorization_eq_zero_of_not_dvd hn] using hc,
        by simp [Nat.factorization_eq_zero_of_not_dvd hn]⟩
    · exact h
  obtain ⟨p,hp,hcop,hu⟩ := hlocal
  refine ⟨R,by change 6*R≤t at hrank; omega,(Nat.le_add_right ..).trans hcost,?_⟩
  apply hasEdgeOddAutTerminal_of_abelian_centralizer P hG hab le_rfl
  refine Or.inr ⟨p,hp,hcop,?_⟩
  change k^(Group.rank W*R+(v.factorization p+1).choose 2) ≤ 2^H
  apply (Nat.pow_le_pow_left hk _).trans
  rw [←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply le_trans _ hH
  have h := Nat.mul_le_mul_left s (Nat.add_le_add (Nat.mul_le_mul_right R hN) hu)
  nlinarith only [h]

end Erdos1160

/-- info: 'Erdos1160.edgeOddAutClass_of_abelian_small_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.edgeOddAutClass_of_abelian_small_rank
