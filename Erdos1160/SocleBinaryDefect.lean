module

public import Erdos1160.BinaryPartProductSocle
import all Erdos1160.BinaryPartProductSocle
import all Erdos1160.PiSimpleOuterAutomorphismOrder

/-! # The excess binary part of a radical-free group -/

@[expose] public section

open Finset

namespace Erdos1160

/-- The binary part of the terminal is bounded by the actual binary parts of its
socle factors, their outer groups, and the permutations of these factors. -/
theorem binaryPart_le_socle_outer_product {k : ℕ} (F : Fin k → FiniteGrp.{0})
    [∀ i, IsSimpleGroup (F i)] (hN : ∀ i, ¬ IsMulCommutative (F i))
    (D : FiniteGrp.{0}) (hD : HasRadicalFreeSocleType (∀ i, F i) D) :
    ordProj[2] (Nat.card D) ≤ (∏ i, ordProj[2] (Nat.card (F i)) *
      ordProj[2] (Nat.card (OuterAutomorphismGroup (F i)))) * ordProj[2] k.factorial := by
  classical
  let B := ∏ i, Nat.card (OuterAutomorphismGroup (F i))
  have hB : 0 < B := prod_pos fun _ _ => Nat.card_pos
  obtain ⟨hrad, ⟨e⟩⟩ := hD
  obtain ⟨U, _, ⟨eU⟩⟩ := exists_outer_subgroup_model_of_socle hrad e
  have hcard : Nat.card D = Nat.card (∀ i, F i) * Nat.card U := by
    rw [(socle D).card_eq_card_quotient_mul_card_subgroup, Nat.card_congr eU.toEquiv,
      Nat.card_congr e.toEquiv, mul_comm]
  have hdvd := U.card_subgroup_dvd_card.trans (card_outer_pi_dvd_prod_mul_factorial (fun i => (F i : Type)) hN)
  rw [Nat.card_fin] at hdvd
  have hU : ordProj[2] (Nat.card U) ≤ ordProj[2] (B * k.factorial) :=
    Nat.le_of_dvd (Nat.two_pow_pos _) (Nat.ordProj_dvd_ordProj_of_dvd
      (mul_ne_zero hB.ne' (Nat.factorial_ne_zero _)) hdvd 2)
  rw [Nat.ordProj_mul 2 hB.ne' (Nat.factorial_ne_zero _)] at hU
  dsimp only [B] at hU
  rw [ordProj_two_finset_prod _ _ (fun _ _ => Nat.card_pos.ne')] at hU
  rw [hcard, Nat.ordProj_mul 2 Nat.card_pos.ne' Nat.card_pos.ne', Nat.card_pi,
    ordProj_two_finset_prod _ _ (fun _ _ => Nat.card_pos.ne'), prod_mul_distrib, mul_assoc]
  exact Nat.mul_le_mul_left _ hU

/-- With at most z bits of excess per factor, a profile of length k costs at most k*z bits. -/
theorem binaryPart_le_of_factorwise_socle_allowance {k z : ℕ} (F : Fin k → FiniteGrp.{0})
    [∀ i, IsSimpleGroup (F i)] (hN : ∀ i, ¬ IsMulCommutative (F i))
    (D : FiniteGrp.{0}) (hD : HasRadicalFreeSocleType (∀ i, F i) D)
    (hF : ∀ i, 2 * ordProj[2] (Nat.card (F i)) * ordProj[2] (Nat.card (OuterAutomorphismGroup (F i))) ≤
      2 ^ z * oddPart (Nat.card (F i)) ^ 2) :
    ordProj[2] (Nat.card D) ≤ 2 ^ (k * z) * oddPart (Nat.card D) ^ 2 := by
  classical
  obtain ⟨e⟩ := hD.2
  have hodd (l n : ℕ) (hn : 0 < n) (h : l ∣ n) : oddPart l ≤ oddPart n := by
    obtain ⟨c, rfl⟩ := h
    exact Nat.le_of_dvd (odd_oddPart hn.ne').pos ⟨oddPart c, Nat.ordCompl_mul l c 2⟩
  have hsub : (∏ i, oddPart (Nat.card (F i))) ≤ oddPart (Nat.card D) := by
    rw [← oddPart_finset_prod, ← Nat.card_pi, ← Nat.card_congr e.toEquiv]
    exact hodd _ _ Nat.card_pos (socle D).card_subgroup_dvd_card
  calc
    _ ≤ _ := binaryPart_le_socle_outer_product F hN D hD
    _ ≤ (∏ i, ordProj[2] (Nat.card (F i)) * ordProj[2] (Nat.card (OuterAutomorphismGroup (F i)))) * 2 ^ k :=
      Nat.mul_le_mul_left _ (pow_factorial_factorization_le_two_pow Nat.prime_two k)
    _ = ∏ i, 2 * ordProj[2] (Nat.card (F i)) * ordProj[2] (Nat.card (OuterAutomorphismGroup (F i))) := by
      simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      ac_rfl
    _ ≤ ∏ i, 2 ^ z * oddPart (Nat.card (F i)) ^ 2 := prod_le_prod fun i _ => hF i
    _ = 2 ^ (k * z) * (∏ i, oddPart (Nat.card (F i))) ^ 2 := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm z k, prod_pow]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsub 2)

end Erdos1160
