module

public import Erdos1160.Order7920SocleBitBudget
public import Erdos1160.Order7920SimpleCount
import all Erdos1160.OddPrimeActionBudget
import all Erdos1160.ChiefFactorLogBound

@[expose] public section

open Finset Subgroup

namespace Erdos1160

/-- Every simple factor has this order, with arbitrary multiplicity and arbitrary outer quotient. -/
def HasOrder7920ProductSocle (D : FiniteGrp.{0}) : Prop :=
  ∃ j : ℕ, HasProductSocleProfile (fun S => IsSimpleGroup S ∧ ¬ IsMulCommutative S)
    (fun _ : Fin (j+1) => 7920) D

private theorem order7920_tuple_bits {m d k : ℕ} (hd : 0 < d) (hm : d < 2^m) (hdiv : 7920^k ∣ d) :
    socleTupleCostWith (fun r => gWith (fun S => IsSimpleGroup S ∧ ¬ IsMulCommutative S) r)
      (fun _ : Fin k => 7920) d ≤ 2^(order7920SocleBits k m) := by
  let c := gWith (fun S => IsSimpleGroup S ∧ ¬ IsMulCommutative S) 7920
  have hc : c ≤ 2^83 := (Higman.gWith_le_of_order_cover (Q := fun S => IsSimpleGroup S)
    (fun _ _ h => h.1)).trans (gWith_order7920_simple_le.trans (by decide))
  have ht : 7920 ^ (7920 : ℕ).primeFactorsList.length ≤ 2^104 := by decide +kernel
  have hf : k.factorial ≤ 2^(k^2) := by
    rw [pow_two,pow_mul]
    exact (Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  let v := (d / 7920^k).primeFactorsList.length
  have hq : 0 < d / 7920^k := Nat.div_pos (Nat.le_of_dvd hd hdiv) (by positivity)
  have hv : v ≤ m := by
    have hlog := (Nat.le_log2 hq.ne').mpr ((two_pow_length_le_prod (d / 7920^k).primeFactorsList
      (fun _ hp => (Nat.prime_of_mem_primeFactorsList hp).two_le)).trans_eq (Nat.prod_primeFactorsList hq.ne'))
    have hlt : d / 7920^k < 2^m := (Nat.div_le_self _ _).trans_lt hm
    exact hlog.trans ((Nat.log2_lt hq.ne').mpr hlt).le
  have hbase : (7920 ^ (7920 : ℕ).primeFactorsList.length)^k * k.factorial ≤ 2^(104*k+k^2) := by
    rw [pow_add,pow_mul]; exact Nat.mul_le_mul (Nat.pow_le_pow_left ht k) hf
  unfold socleTupleCostWith
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  change c^k * _^v ≤ _
  unfold order7920SocleBits
  rw [pow_add,pow_mul,pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hc k)
    ((Nat.pow_le_pow_left hbase v).trans (Nat.pow_le_pow_right (by positivity) hv))

theorem order7920_socle_order_dvd {D : FiniteGrp.{0}} {k : ℕ} (F : Fin k → FiniteGrp.{0})
    (hF : ∀ i, Nat.card (F i) = 7920) (hD : HasRadicalFreeSocleType (∀ i, F i) D) :
    7920^k ∣ Nat.card D := by
  obtain ⟨e⟩ := hD.2
  have hc := Nat.card_congr e.toEquiv
  rw [Nat.card_pi] at hc
  simp only [hF,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hc
  exact hc ▸ (socle D).card_subgroup_dvd_card

theorem order7920_count_height {m n k : ℕ} (hn : 0 < n) (hnm : n < 2^m) (hd : 7920^k ∣ n) :
    12*k ≤ m ∧ 8*k ≤ m-(n.factorization 2+1) := by
  have hpow : 2^(12*k) ≤ n := by rw [pow_mul]; exact (Nat.pow_le_pow_left (by decide : 2^12 ≤ 7920) k).trans (Nat.le_of_dvd hn hd)
  have hop (l : ℕ) : oddPart (7920^l) = 495^l := by
    induction l with
    | zero => rw [pow_zero,pow_zero,oddPart]; decide +kernel
    | succ l ih =>
      rw [pow_succ,pow_succ,oddPart,Nat.ordCompl_mul]
      change oddPart (7920^l) * oddPart 7920 = _
      rw [ih,show oddPart 7920 = 495 by rw [oddPart]; decide +kernel]
  have hodd : 495^k ∣ oddPart n := by
    obtain ⟨c,hc⟩ := hd
    rw [hc,oddPart,Nat.ordCompl_mul,← oddPart,hop]
    exact dvd_mul_right _ _
  have hbit : 2^(n.factorization 2+8*k) ≤ n := by
    rw [pow_add,pow_mul]
    exact (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by decide : 2^8 ≤ 495) k).trans
      (Nat.le_of_dvd (odd_oddPart hn.ne').pos hodd))).trans_eq (two_pow_mul_oddPart n)
  have h₁ := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (hpow.trans_lt hnm)
  have h₂ := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (hbit.trans_lt hnm)
  omega

theorem lowCostSocleProfile_of_order7920 {D : FiniteGrp.{0}} {j m b : ℕ} (hm : Nat.card D < 2^m)
    (hD : HasProductSocleProfile (fun S => IsSimpleGroup S ∧ ¬ IsMulCommutative S) (fun _ : Fin (j+1) => 7920) D)
    (hb : order7920SocleBits (j+1) m ≤ b) :
    HasLowCostSocleProfileWith (fun r => gWith (fun S => IsSimpleGroup S ∧ ¬ IsMulCommutative S) r) b D := by
  obtain ⟨F,hF,hR⟩ := hD
  have hd := order7920_socle_order_dvd F (fun i => (hF i).1) hR
  have h7920 : 7920 ∣ Nat.card D := (dvd_pow_self _ (by omega : j+1 ≠ 0)).trans hd
  have hlen := (Nat.primeFactorsList_sublist_of_dvd ((pow_dvd_pow_of_dvd (by decide : 2 ∣ 7920) (j+1)).trans hd) Nat.card_pos.ne').length_le
  rw [Nat.prime_two.primeFactorsList_pow,List.length_replicate] at hlen
  let s (_ : Fin (j+1)) : Fin (Nat.card D) := ⟨7919,by have := Nat.le_of_dvd Nat.card_pos h7920; omega⟩
  refine ⟨D,⟨MulEquiv.refl _⟩,Or.inr ⟨⟨j,by omega⟩,s,?_,F,hF,hR⟩⟩
  exact ((order7920_tuple_bits Nat.card_pos hm hd).trans (Nat.pow_le_pow_right (by decide) hb)).trans
    (Nat.le_mul_of_pos_right _ (chiefFactorWeight_pos _))

end Erdos1160
