module

public import Erdos1160.OddHolomorphQuotient
import Erdos1160.ChiefFactorLogBound
import Erdos1160.SolvableChiefFactorEnvelope
import Erdos1160.GeneratorTupleQuotientCover
import Erdos1160.GroupExtensionKernelCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.OddPrimeActionBudget
import all Erdos1160.FullIndexPrimeSylowCount
import OddOrder.FeitThompson

/-! # Counting quotients inside holomorphs of odd groups -/

@[expose] public section

open Finset

namespace Erdos1160

private theorem factors_le_log_bits {n : ℕ} (hn : 0 < n) :
    n.primeFactorsList.length ≤ n.log2 :=
  (Nat.le_log2 hn.ne').mpr ((two_pow_length_le_prod n.primeFactorsList
    (fun _ hp => (Nat.prime_of_mem_primeFactorsList hp).two_le)).trans_eq (Nat.prod_primeFactorsList hn.ne'))

private theorem odd_translation_count_le {v s : ℕ} (hv : Odd v) (hs : v < 2 ^ s) :
    g v ≤ 2 ^ (s ^ 3 + 2 * s ^ 2) := by
  have hcov : g v ≤ gWith (fun G => Group.IsSolvable G) v := by
    rw [show g v = gWith (fun _ => True) v by simp [g, gWith]]
    exact Higman.gWith_le_of_order_cover (fun G hG _ => OddOrder.feitThompson (G := G) (hG.symm ▸ hv))
  apply (hcov.trans (gWith_solvable_le_chiefFactorEnvelope v hv.pos)).trans
  have hl := chiefFactorEnvelope_log_le_of_lt_two_pow (a := 0) hv (by simpa using hs)
  simp only [pow_zero, one_mul, Nat.cast_zero, zero_pow (by decide : 3 ≠ 0), zero_div,
    zero_add, sub_zero, mul_zero, zero_mul, add_zero] at hl
  have hlog : Real.logb 2 (chiefFactorEnvelope v) ≤ ((s ^ 3 + 2 * s ^ 2 : ℕ) : ℝ) := by
    push_cast
    nlinarith only [hl, sq_nonneg (s : ℝ), show 0 ≤ (s : ℝ) ^ 3 by positivity]
  have hr := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
    (show (0 : ℝ) < chiefFactorEnvelope v by exact_mod_cast chiefFactorEnvelope_pos hv.pos)).mp hlog
  rw [Real.rpow_natCast] at hr
  exact_mod_cast hr

private theorem count_for_translation_le {q u : ℕ} (hq : Odd q) (V : FiniteGrp.{0}) (hV : Nat.card V ≤ q) :
    gWith (EmbedsInGroupHolomorph V) (2 ^ u * q) ≤
      2 ^ (((q.log2 + 1) * (q.log2 + 1 + 1)) * (u + (q.log2 + 1))) := by
  let s := q.log2 + 1
  let : Finite (MulAut V) := Finite.of_injective (fun e : MulAut V => (e : V → V)) DFunLike.coe_injective
  let : Finite (groupHolomorph V) := Finite.of_equiv (V × MulAut V) SemidirectProduct.equivProd.symm
  have hv : Nat.card V ≤ 2 ^ s := hV.trans (Nat.lt_log2_self (n := q)).le
  have hlog : (Nat.card V).log2 ≤ s := (Nat.le_log2 hq.pos.ne').mpr ((Nat.log2_self_le Nat.card_pos.ne').trans hV) |>.trans (Nat.le_succ _)
  have hr := ((rank_le_prime_factor_length V).trans (factors_le_log_bits Nat.card_pos)).trans hlog
  have ha : Nat.card (MulAut V) ≤ (2 ^ s) ^ s := (card_mulAut_le_card_pow_rank V).trans
    ((Nat.pow_le_pow_left hv _).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) hr))
  have hh : Nat.card (groupHolomorph V) ≤ 2 ^ (s * (s + 1)) := by
    rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, pow_mul, pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul ha hv
  have hd (D : FiniteGrp.{0}) (hD : Nat.card D = 2 ^ u * q) : Group.rank D ≤ u + s := by
    apply (rank_le_prime_factor_length D).trans
    rw [hD]
    have he := (Nat.perm_primeFactorsList_mul (Nat.two_pow_pos u).ne' hq.pos.ne').length_eq
    rw [Nat.prime_two.primeFactorsList_pow, List.length_append, List.length_replicate] at he
    rw [he]
    exact Nat.add_le_add_left ((factors_le_log_bits hq.pos).trans (Nat.le_succ _)) _
  apply (Higman.gWith_le_of_order_cover (fun D hD h => And.intro h (hd D hD))).trans
  apply (gWith_of_embeds_rank_le (groupHolomorph V) (2 ^ u * q) (u + s)).trans
  rw [pow_mul]
  exact Nat.pow_le_pow_left hh _

/-- All odd translation groups through order q have a census polynomial in the binary logarithm of q in the exponent. -/
theorem gWith_odd_holomorph_model_le {q u : ℕ} (hq : Odd q) :
    gWith (HasOddHolomorphModel q) (2 ^ u * q) ≤
      let s := q.log2 + 1
      2 ^ (s + (s ^ 3 + 2 * s ^ 2) + (s * (s + 1)) * (u + s)) := by
  classical
  let s := q.log2 + 1
  let I := (range (q+1)).filter Odd
  let P (i : I) (D : FiniteGrp.{0}) := ∃ V : FiniteGrp.{0}, Nat.card V = (i : ℕ) ∧ EmbedsInGroupHolomorph V D
  have hb := Nat.lt_log2_self (n := q)
  have hcover (D : FiniteGrp.{0}) (_ : Nat.card D = 2 ^ u * q) (h : HasOddHolomorphModel q D) : ∃ i, P i D := by
    obtain ⟨V, ho, hv, hf⟩ := h
    exact ⟨⟨Nat.card V, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hv), ho⟩⟩, V, rfl, hf⟩
  have hcount (i : I) : gWith (P i) (2 ^ u * q) ≤ 2 ^ (s ^ 3 + 2 * s ^ 2) * 2 ^ (s * (s + 1) * (u + s)) := by
    obtain ⟨hi, ho⟩ := mem_filter.mp i.2
    have hiq := Nat.le_of_lt_succ (mem_range.mp hi)
    apply (gWith_by_kernel_le EmbedsInGroupHolomorph i (2 ^ u * q) _
      (fun _ _ _ e h => embedsInGroupHolomorph_transport e h) (fun V hV => count_for_translation_le hq V (hV ▸ hiq))).trans
    exact Nat.mul_le_mul_right _ (odd_translation_count_le ho (hiq.trans_lt hb))
  have hi : Fintype.card I ≤ 2 ^ s := by
    rw [Fintype.card_coe]
    exact (card_filter_le ..).trans ((card_range _).le.trans hb)
  calc
    _ ≤ ∑ i, gWith (P i) (2 ^ u * q) := Higman.gWith_le_sum_of_order_cover P hcover
    _ ≤ ∑ _ : I, 2 ^ (s ^ 3 + 2 * s ^ 2) * 2 ^ (s * (s + 1) * (u + s)) := sum_le_sum (fun i _ => hcount i)
    _ ≤ 2 ^ s * (2 ^ (s ^ 3 + 2 * s ^ 2) * 2 ^ (s * (s + 1) * (u + s))) := by
      simpa using hi
    _ = _ := by simp only [pow_add, Nat.mul_assoc, s]

end Erdos1160

/-- info: 'Erdos1160.gWith_odd_holomorph_model_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_odd_holomorph_model_le
