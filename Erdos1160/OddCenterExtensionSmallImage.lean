module

public import Erdos1160.OddCenterExtensionCoverage
import Erdos1160.OddCenterAllowanceArithmetic
import all Erdos1160.BinaryLinearCoreCoverage
import all Erdos1160.FullIndexPrimeSylowCount
import all Erdos1160.OddHolomorphCensus
import Mathlib.Tactic.Linarith

/-! # Odd central extensions with small detected image and small binary valuation -/

public section

namespace Erdos1160

/-- A small joint image and short actions leave room for all normalized sections over any abelian kernel. -/
theorem oddCenterProfileFits_of_small_image {a t q k r v l d e : ℕ}
    (ha : a ≤ t) (hq : 0 < q) (hq' : q ≤ 2 ^ (t+1)) (hk : 0 < k) (hk' : k ≤ q)
    (hr : r ≤ t+1) (hl : l ≤ 3*t) (hd : 1024*(d+1) ≤ t)
    (he : 1024*(e+1) ≤ t) (hv : 1024*(v+1) ≤ t) :
    OddCenterProfileFits a t q k r v l d e := by
  classical
  let b := binaryCoreMatrixBudget a t
  let j := binaryCoreProductGeneratorBits d e
  let c := e+1+j*l
  let w := v-1
  let u := r*w+w^2
  let z := t+1
  have hb : b = t^3/64 := by simp [b,binaryCoreMatrixBudget,max_eq_right ha,pow_succ]
  have hj : j ≤ (d+1)^2+(e+1)^2 := by
    apply Nat.add_le_add
    · exact max_le (Nat.one_le_pow _ _ (by omega)) (Nat.pow_le_pow_left (by omega) _)
    · rw [pow_two]
      exact Nat.mul_le_mul (Nat.le_succ _) (Nat.add_le_add_right (Nat.log2_le_self e) 1)
  have hd' := Nat.mul_le_mul hd (show d+1 ≤ t by omega)
  have he' := Nat.mul_le_mul he (show e+1 ≤ t by omega)
  have hj' : 1024*j ≤ 2*t^2 := by nlinarith only [hj,hd',he']
  have hjl := Nat.mul_le_mul hj' hl
  have hw : 1024*w ≤ t := by dsimp [w]; omega
  have hwr := Nat.mul_le_mul hw (show r ≤ 2*t by omega)
  have hww := Nat.mul_le_mul hw (show w ≤ t by omega)
  have hu : 1024*u ≤ 3*t^2 := by dsimp [u]; nlinarith only [hwr,hww]
  have huz := Nat.mul_le_mul hu (show z ≤ 2*t by dsimp [z]; omega)
  have hbig : 16384*t ≤ t^3 := by
    have hsq := Nat.pow_le_pow_left (show 128 ≤ t by omega) 2
    rw [pow_succ t 2]
    exact Nat.mul_le_mul_right t (by simpa using hsq)
  have hE : z + 3*t + 2*z + c + z*u ≤ b := by
    rw [hb]
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mpr
    dsimp [z,c] at *
    nlinarith only [he,hjl,huz,hbig,show 1 ≤ t by omega]
  have hbpow : b+1 ≤ 2^(3*t) := by
    simpa only [b,max_eq_right ha] using binaryCoreMatrixBudget_add_one_le a t
  obtain ⟨hc,hu⟩ := oddCenterFiberAllowance_of_bits hq hq' hk hk' hbpow hE
  exact ⟨hc,Or.inl hu⟩

/-- Small index of the odd centralizer kernel covers the entire binary-light row. -/
theorem oddCenterExtensionClass_of_small_detected_image {G : FiniteGrp.{0}} (P : Sylow 2 G) {m n : ℕ}
    (hG : Nat.card G = n) (hn : n < 2^m)
    (ha : 1024 * (n.factorization 2 + 1) ≤ m - (n.factorization 2 + 1))
    (hv : 1024 * (Nat.card (G ⧸ P.normalCore) / Nat.card (Subgroup.center (binaryCoreCentralizerImage P)) + 1) ≤
      m - (n.factorization 2 + 1)) :
    OddCenterExtensionClass m n G := by
  let a := n.factorization 2
  let t := m-(a+1)
  let q := oddPart n
  let D := G ⧸ P.normalCore
  let N := Subgroup.center (binaryCoreCentralizerImage P)
  have ha' : 1024 * (a+1) ≤ t := ha
  have hq := odd_oddPart (show n ≠ 0 by rw [← hG]; exact Nat.card_pos.ne')
  have he : 2^a*q = n := two_pow_mul_oddPart n
  have hlt : a + q.log2 < m := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_add]
    exact ((Nat.mul_le_mul_left _ (Nat.log2_self_le hq.pos.ne')).trans_eq he).trans_lt hn
  have hqt : q.log2 ≤ t := by dsimp [t]; omega
  have hq' : q ≤ 2^(t+1) := Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hkq : Nat.card N ≤ q := Nat.le_of_dvd hq.pos (by simpa only [q,← hG] using card_binary_core_center_dvd_oddPart P)
  have hN := (rank_le_prime_factor_length N).trans (factors_le_log_bits Nat.card_pos)
  have hlog : (Nat.card N).log2 ≤ q.log2 :=
    (Nat.le_log2 hq.pos.ne').mpr ((Nat.log2_self_le Nat.card_pos.ne').trans hkq)
  have hr : Group.rank N ≤ t+1 := hN.trans (hlog.trans (hqt.trans (Nat.le_succ _)))
  have hD : Nat.card D < 2^m :=
    ((Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective P.normalCore)).trans_eq hG).trans_lt hn
  have hl : Group.rank D ≤ m := by
    apply ((rank_le_prime_factor_length _).trans (factors_le_log_bits Nat.card_pos)).trans
    exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ((Nat.log2_self_le Nat.card_pos.ne').trans_lt hD)).le
  have hd : Group.rank P.normalCore ≤ a := by simpa only [a,hG] using rank_binary_core_le P
  have hm : a+1+t=m := by dsimp [t]; omega
  obtain ⟨e,he,j,hj⟩ := exists_small_degree_conjugation (binaryCoreCentralizerImage P)
  apply oddCenterExtensionClass_of_center_data P hG ⟨j,hj⟩ (by change 256 ≤ t; omega)
  exact oddCenterProfileFits_of_small_image (by omega) hq.pos hq' Nat.card_pos hkq hr
    (by change Group.rank D ≤ 3*t; omega) (by omega) ((Nat.mul_le_mul_left 1024 (Nat.add_le_add_right he 1)).trans hv) hv

end Erdos1160

/-- info: 'Erdos1160.oddCenterExtensionClass_of_small_detected_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.oddCenterExtensionClass_of_small_detected_image
