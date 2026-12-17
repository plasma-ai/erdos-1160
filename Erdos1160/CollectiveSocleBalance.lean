module

public import Erdos1160.SimplePrimeGenerationRank
public import Erdos1160.BinaryPartProductSocle
import all Erdos1160.PiSimpleOuterAutomorphismOrder
import all Erdos1160.BinaryPartProductSocle
import Erdos1160.DihedralBinaryKernelCount

/-! # The binary part of a product socle from the ranks of its factors -/

@[expose] public section

open Finset

namespace Erdos1160

/-- A prime divisor gives a rank certificate using only the factor order. -/
theorem simple_rank_le_of_prime_pow_gt {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    {p r : ℕ} (hp : p.Prime) (hdiv : p ∣ Nat.card S) (h : Nat.card S < p ^ (r + 1)) :
    Group.rank S ≤ r := by
  have he := (prime_pow_rank_le_card_of_simple hp hdiv).trans_lt h
  have := (Nat.pow_lt_pow_iff_right hp.one_lt).mp he
  omega

/-- For a centerless factor the inner automorphisms pay for one generator. -/
theorem card_outer_le_pow_of_rank_succ {S : Type*} [Group S] [Finite S]
    (hc : Subgroup.center S = ⊥) {a : ℕ} (hr : Group.rank S ≤ a + 1) :
    Nat.card (OuterAutomorphismGroup S) ≤ Nat.card S ^ a := by
  apply Nat.le_of_mul_le_mul_right (c := Nat.card S) _ Nat.card_pos
  calc
    _ = Nat.card (MulAut S) := (card_mulAut_eq_card_outer_mul_card hc).symm
    _ ≤ Nat.card S ^ Group.rank S := card_mulAut_le_card_pow_rank S
    _ ≤ Nat.card S ^ (a + 1) := Nat.pow_le_pow_right Nat.card_pos hr
    _ = _ := pow_succ _ _

/-- The factorial two-part and all factor bounds are charged together. -/
theorem binaryPartAtMostOddSquare_of_collective_socle_ranks
    {k : ℕ} (S : Fin k → Type) [∀ i, Group (S i)] [∀ i, Finite (S i)] [∀ i, IsSimpleGroup (S i)]
    (hN : ∀ i, ¬ IsMulCommutative (S i)) (a : Fin k → ℕ) (hr : ∀ i, Group.rank (S i) ≤ a i + 1)
    (hb : (∏ i, ordProj[2] (Nat.card (S i))) *
      ((∏ i, Nat.card (S i) ^ a i) * ordProj[2] k.factorial) ≤
        (∏ i, oddPart (Nat.card (S i))) ^ 2)
    (G : FiniteGrp.{0}) (hG : HasRadicalFreeSocleType (∀ i, S i) G) :
    BinaryPartAtMostOddSquare (Nat.card G) := by
  classical
  let d := Nat.card (∀ i, S i)
  let b := ∏ i, Nat.card (OuterAutomorphismGroup (S i))
  obtain ⟨hrad, ⟨e⟩⟩ := hG
  obtain ⟨U, _, ⟨eU⟩⟩ := exists_outer_subgroup_model_of_socle hrad e
  have hcard : Nat.card G = d * Nat.card U := by
    rw [(socle G).card_eq_card_quotient_mul_card_subgroup, Nat.card_congr eU.toEquiv,
      Nat.card_congr e.toEquiv, mul_comm]
  have hout (i : Fin k) : ordProj[2] (Nat.card (OuterAutomorphismGroup (S i))) ≤
      Nat.card (S i) ^ a i :=
    (Nat.ordProj_le 2 Nat.card_pos.ne').trans (card_outer_le_pow_of_rank_succ
      ((IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center (S i))).resolve_right
        fun h => hN i (Subgroup.center_eq_top_iff.mp h)) (hr i))
  have hdiv := U.card_subgroup_dvd_card.trans (card_outer_pi_dvd_prod_mul_factorial S hN)
  rw [Nat.card_fin] at hdiv
  have hbp : 0 < b := prod_pos fun _ _ => Nat.card_pos
  have hU : ordProj[2] (Nat.card U) ≤ (∏ i, Nat.card (S i) ^ a i) * ordProj[2] k.factorial := by
    have hu : ordProj[2] (Nat.card U) ≤ ordProj[2] (b * k.factorial) :=
      Nat.le_of_dvd (Nat.two_pow_pos _) (Nat.ordProj_dvd_ordProj_of_dvd
        (mul_ne_zero hbp.ne' (Nat.factorial_ne_zero _)) hdiv 2)
    rw [Nat.ordProj_mul 2 hbp.ne' (Nat.factorial_ne_zero _)] at hu
    dsimp only [b] at hu
    rw [ordProj_two_finset_prod _ _ (fun _ _ => Nat.card_pos.ne')] at hu
    exact hu.trans (Nat.mul_le_mul_right _ (prod_le_prod fun i _ => hout i))
  have hOdd : oddPart d ≤ oddPart (Nat.card G) := by
    apply Nat.le_of_dvd (odd_oddPart Nat.card_pos.ne').pos
    exact ⟨oddPart (Nat.card U), by rw [hcard]; exact Nat.ordCompl_mul d (Nat.card U) 2⟩
  have hbal : ordProj[2] d * ((∏ i, Nat.card (S i) ^ a i) * ordProj[2] k.factorial) ≤
      oddPart d ^ 2 := by
    dsimp only [d]
    rw [Nat.card_pi, ordProj_two_finset_prod _ _ (fun _ _ => Nat.card_pos.ne'), oddPart_finset_prod]
    exact hb
  change ordProj[2] (Nat.card G) ≤ oddPart (Nat.card G) ^ 2
  calc
    _ = ordProj[2] d * ordProj[2] (Nat.card U) := by
      rw [hcard, Nat.ordProj_mul 2 Nat.card_pos.ne' Nat.card_pos.ne']
    _ ≤ _ := ((Nat.mul_le_mul_left _ hU).trans hbal).trans (Nat.pow_le_pow_left hOdd 2)

end Erdos1160
