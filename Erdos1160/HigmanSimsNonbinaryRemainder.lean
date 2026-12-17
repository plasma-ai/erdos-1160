module

public import Erdos1160.HigmanSimsLowRankRemainder
import all Erdos1160.HigmanSimsBinaryOrdinaryChain

/-!
# Intrinsic abelianization test for the remaining two-group count
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

/-- The first ordinary height is the base-two logarithm of the order
of the abelianization. -/
theorem Higman.SimsOuterProfile.Witness.card_abelianization {m d c : ℕ}
    {P : SimsOuterProfile m d c} {G : Type*} [Group G] [Finite G] (W : P.Witness G) :
    Nat.card (Abelianization G) = 2^P.height 1 := by
  have h := W.card_weight_step 0
  change Nat.card (⊤ : Subgroup G) = 2^(P.height 1)*Nat.card ((⊤ : Subgroup G).lowerCentralSeries 1) at h
  rw [Nat.card_congr (Subgroup.topEquiv (G := G)).toEquiv,Subgroup.top_lowerCentralSeries_one] at h
  have hq := (commutator G).card_eq_card_quotient_mul_card_subgroup
  exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := commutator G)) (hq.symm.trans h)

/-- Every middle-rank group left in the eventual remainder has an
abelianization of order strictly greater than two to its generating rank. -/
theorem LowRankMiddleRankRemainder.lt_card_abelianization {m : ℕ} {G : FiniteGrp.{0}}
    (h : LowRankMiddleRankRemainder m G) (hG : Nat.card G=2^m) (hm : 60000000000 ≤ m) :
    2^Group.rank G < Nat.card (Abelianization G) := by
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  obtain ⟨S,⟨C⟩⟩ := exists_simsPrescribedChart (IsPGroup.of_card hG)
  obtain ⟨P,W,_,_,he,_,_⟩ := C.exists_outerProfile hG rfl (C.weight_le_of_card hG)
  have hr := h.1.1.2.1
  have hz : 10000000000 ≤ m-Group.rank G := by omega
  have hn := h.not_binary W S he hG (by omega) le_rfl rfl hz
  obtain ⟨j,hj⟩ := not_forall.mp hn
  have hmin (k : Fin (P.layout.layerSize 1)) : 1 ≤ P.radixExponent 1 k := P.1.one_le_blocksFun _
  have hl := Finset.sum_lt_sum (s := Finset.univ) (f := fun _ : Fin (P.layout.layerSize 1) => (1 : ℕ))
    (g := P.radixExponent 1) (fun k _ => hmin k) ⟨j,Finset.mem_univ _,lt_of_le_of_ne (hmin j) (fun he => hj he.symm)⟩
  rw [W.card_abelianization]
  apply Nat.pow_lt_pow_right (by decide)
  change Group.rank G < ∑ k, P.radixExponent 1 k
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    P.2.1.property,Nat.cast_id] using hl

/-- A bound only for the surviving groups with non-elementary abelianization
suffices for the eventual two-group middle-rank bound. -/
theorem nonabelianMiddleRankPowerBound_of_nonbinary_remainder {M C : ℕ}
    (h : ∀ n, M ≤ n+1 → (gWith (fun G => LowRankMiddleRankRemainder n G ∧
        2^Group.rank G < Nat.card (Abelianization G)) (2^n) : ℝ) ≤ C*(2:ℝ)^(higmanExponent (n+1)-n)) :
    NonabelianMiddleRankPowerBound (max 60000000001 M) (C+2) := by
  have hmid : NonabelianMiddleRankAfterLowRankBound (max 60000000001 M) C := by
    intro n hn
    have hm : 60000000000 ≤ n := by omega
    refine le_trans ?_ (h n (by omega))
    apply (Nat.cast_le (α := ℝ)).mpr (gWith_le_of_order_cover ?_)
    exact fun G hG hR => ⟨hR,hR.lt_card_abelianization hG hm⟩
  have hbound := nonabelianMiddleRankPowerBound_of_lowRank_remainder hmid
  simpa only [show max 257 (max 60000000001 M) = max 60000000001 M by omega] using hbound

end Erdos1160

/--
info: 'Erdos1160.LowRankMiddleRankRemainder.lt_card_abelianization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.LowRankMiddleRankRemainder.lt_card_abelianization

/--
info: 'Erdos1160.nonabelianMiddleRankPowerBound_of_nonbinary_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.nonabelianMiddleRankPowerBound_of_nonbinary_remainder
