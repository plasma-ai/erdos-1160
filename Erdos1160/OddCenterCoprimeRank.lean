module

public import Erdos1160.OddCenterExtensionCoverage
import Erdos1160.OddCenterAllowanceArithmetic
import all Erdos1160.BinaryLinearCoreCoverage
import all Erdos1160.FullIndexPrimeSylowCount
import all Erdos1160.OddHolomorphCensus
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith

/-! # Coprime odd-center lifts with few quotient generators -/

public section

namespace Erdos1160

/-- A single Sylow restriction fits the stated fraction of the relative matrix budget. Coprime orders use zero bits. -/
def OddCenterSylowFits (k v M t : ℕ) : Prop :=
  k.Coprime v ∨ ∃ p : ℕ, p.Prime ∧ k.Coprime (v / p ^ v.factorization p) ∧
    1024 * (v.factorization p + 1).choose 2 ≤ M*t

/-- Few quotient generators and one affordable Sylow restriction suffice at every image order. -/
theorem oddCenterProfileFits_of_small_rank_sylow {a t q k r v l d e : ℕ}
    (ht : 256 ≤ t) (hq : 0 < q) (hq' : q ≤ 2^(t+1)) (hk : 0 < k) (hkq : k ≤ q)
    (hv : 0 < v) (hsyl : OddCenterSylowFits k v (max a t) t) (hr : r ≤ t+1) (hl : 1024*l ≤ t)
    (hd : d ≤ a) (he : e+1 ≤ max a t) :
    OddCenterProfileFits a t q k r v l d e := by
  let M := max a t
  let z := t+1
  let j := binaryCoreProductGeneratorBits d e
  let c := e+1+j*l
  have htM : t ≤ M := le_max_right ..
  have hdM : d ≤ M := hd.trans (le_max_left ..)
  have heM : e+1 ≤ M := he
  have hj : j ≤ 2*M^2 := by
    have h₁ : max 1 (d^2) ≤ M^2 := max_le (Nat.one_le_pow _ _ (by omega)) (Nat.pow_le_pow_left hdM _)
    have h₂ : e*(e.log2+1) ≤ M^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) ((Nat.add_le_add_right (Nat.log2_le_self e) 1).trans heM)
    dsimp [j,binaryCoreProductGeneratorBits]
    omega
  have hz : z ≤ 2*M := by dsimp [z]; omega
  have hJ := Nat.mul_le_mul hj hl
  have hR := Nat.mul_le_mul (Nat.mul_le_mul hz (hr.trans hz)) hl
  obtain ⟨p,hprime,hcop,hslot⟩ : ∃ p : ℕ, p.Prime ∧ k.Coprime (v/p^v.factorization p) ∧
      1024*(v.factorization p+1).choose 2 ≤ M*t := by
    rcases hsyl with hc | h
    · obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (v+1)
      have hn : ¬ p ∣ v := fun h => (Nat.not_le_of_lt hp) (Nat.le_of_dvd hv h)
      exact ⟨p,hprime,by simpa [Nat.factorization_eq_zero_of_not_dvd hn] using hc,
        by simp [Nat.factorization_eq_zero_of_not_dvd hn]⟩
    · exact h
  let w := (v.factorization p+1).choose 2
  have hW := Nat.mul_le_mul hz hslot
  have h₀ := Nat.mul_le_mul (show 256 ≤ M by omega) ht
  have h₁ := Nat.mul_le_mul_left M h₀
  have hbits : z+3*M+2*z+c+z*(r*l+w) ≤ binaryCoreMatrixBudget a t := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mpr
    change (z+3*M+2*z+c+z*(r*l+w))*64 ≤ M^2*t
    change z*(1024*w) ≤ 2*M*(M*t) at hW
    dsimp only [c]
    nlinarith only [hz,heM,hJ,hR,hW,h₁]
  obtain ⟨hc,hf⟩ := oddCenterFiberAllowance_of_bits hq hq' hk hkq (binaryCoreMatrixBudget_add_one_le a t) hbits
  exact ⟨hc,Or.inr ⟨p,hprime,hcop,hf⟩⟩

/-- No upper bound on the detected image order is needed when a Sylow restriction fits and the quotient has few generators. -/
theorem oddCenterExtensionClass_of_small_rank_sylow {G : FiniteGrp.{0}} (P : Sylow 2 G) {m n e : ℕ}
    (hG : Nat.card G = n) (hn : n < 2^m) (ht : 256 ≤ m-(n.factorization 2+1))
    (hj : ∃ j : (MulAut.conjNormal (H := binaryCoreCentralizerImage P)).range →* Equiv.Perm (Fin e), Function.Injective j)
    (he : e+1 ≤ max (n.factorization 2) (m-(n.factorization 2+1)))
    (hsyl : let k := Nat.card (Subgroup.center (binaryCoreCentralizerImage P))
            let t := m-(n.factorization 2+1)
            OddCenterSylowFits k (Nat.card (G ⧸ P.normalCore) / k) (max (n.factorization 2) t) t)
    (hl : 1024*Group.rank (G ⧸ P.normalCore) ≤ m-(n.factorization 2+1)) :
    OddCenterExtensionClass m n G := by
  let a := n.factorization 2
  let t := m-(a+1)
  let q := oddPart n
  let D := G ⧸ P.normalCore
  let W := binaryCoreCentralizerImage P
  let N := Subgroup.center W
  have hq := odd_oddPart (show n ≠ 0 by rw [← hG]; exact Nat.card_pos.ne')
  have hqt : q.log2 ≤ t := by
    have h : a+q.log2 < m := by
      apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      rw [pow_add]
      exact ((Nat.mul_le_mul_left _ (Nat.log2_self_le hq.pos.ne')).trans_eq (two_pow_mul_oddPart n)).trans_lt hn
    dsimp [t]; omega
  have hq' : q ≤ 2^(t+1) := Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hkq : Nat.card N ≤ q := Nat.le_of_dvd hq.pos (by simpa only [q,← hG] using card_binary_core_center_dvd_oddPart P)
  have hN := (rank_le_prime_factor_length N).trans (factors_le_log_bits Nat.card_pos)
  have hlog : (Nat.card N).log2 ≤ q.log2 :=
    (Nat.le_log2 hq.pos.ne').mpr ((Nat.log2_self_le Nat.card_pos.ne').trans hkq)
  have hr : Group.rank N ≤ t+1 := hN.trans (hlog.trans (hqt.trans (Nat.le_succ _)))
  have hkD : Nat.card N ≤ Nat.card D := (Nat.card_le_card_of_injective _ N.subtype_injective).trans
    (Nat.card_le_card_of_injective _ W.subtype_injective)
  apply oddCenterExtensionClass_of_center_data P hG hj ht
  exact oddCenterProfileFits_of_small_rank_sylow ht hq.pos hq' Nat.card_pos hkq
    (Nat.div_pos hkD Nat.card_pos) hsyl hr hl (by simpa only [a,hG] using rank_binary_core_le P) he

end Erdos1160

/-- info: 'Erdos1160.oddCenterExtensionClass_of_small_rank_sylow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.oddCenterExtensionClass_of_small_rank_sylow
