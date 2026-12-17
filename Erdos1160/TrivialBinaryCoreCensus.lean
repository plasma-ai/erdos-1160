module

public import Erdos1160.OddCenterOuterLifts
public import Erdos1160.OddHolomorphCoreCount

import Erdos1160.BinaryCoreRadicalReduction
import Erdos1160.ElementaryOddKernelQuotientCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.NormalNilpotentPrime
import Erdos1160.NormalPrimeCoreCharacteristic
import Erdos1160.RestrictedKernelCount
import Erdos1160.SolvableChiefFactorCubicBound
import Erdos1160.SolvableOddCoreQuotient

/-!
# Counting groups after removing the largest normal two-subgroup

In the quotient, the solvable radical has odd center and its order is at most
the cube of the odd part. Only the radical-free quotient needs a separate
census.
-/

@[expose] public section

open Finset

namespace Erdos1160

local instance trivialBinaryCoreCensusPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private def TrivialBinaryCore (E : FiniteGrp.{0}) : Prop :=
  ∀ N : Subgroup E, N.Normal → IsPGroup 2 N → N = ⊥

private def SolvableOddCenter (N : FiniteGrp.{0}) : Prop :=
  Group.IsSolvable N ∧ Odd (Nat.card (Subgroup.center N))

private theorem small_radical_of_trivial_binary_core (E : FiniteGrp.{0})
    (h : TrivialBinaryCore E) :
    let R := solvableRadical E
    SolvableOddCenter (FiniteGrp.of R) ∧ Nat.card R ≤ oddPart (Nat.card E) ^ 3 := by
  let R := solvableRadical E
  have hR (N : Subgroup R) (hN : N.Normal) (hp : IsPGroup 2 N) : N = ⊥ :=
    no_normal_p_subgroup_of_normal_subgroup R h N hp
  have hcore (T : Sylow 2 R) : T.normalCore = ⊥ :=
    hR T.normalCore inferInstance (T.isPGroup'.to_le T.normalCore_le)
  have hodd : Odd (Nat.card (Subgroup.center R)) := by
    have hd := not_dvd_card_normal_nilpotent_of_normal_pgroup_eq_bot (Subgroup.center R) hR
    exact Nat.not_even_iff_odd.mp (fun he => hd (even_iff_two_dvd.mp he))
  refine ⟨⟨show Group.IsSolvable R from inferInstance, hodd⟩, ?_⟩
  have hb := binaryPartAtMostOddSquare_of_solvable_coreFree hcore
  have hl : oddPart (Nat.card R) ≤ oddPart (Nat.card E) := by
    rw [R.card_eq_card_quotient_mul_card_subgroup, show ∀ a b, oddPart (a * b) =
      oddPart a * oddPart b from fun a b => Nat.ordCompl_mul a b 2]
    exact Nat.le_mul_of_pos_left _ (odd_oddPart Nat.card_pos.ne').pos
  calc
    Nat.card R = 2 ^ (Nat.card R).factorization 2 * oddPart (Nat.card R) :=
      (two_pow_mul_oddPart _).symm
    _ ≤ oddPart (Nat.card R) ^ 2 * oddPart (Nat.card R) := Nat.mul_le_mul_right _ hb
    _ ≤ _ := by rw [← pow_succ]; exact Nat.pow_le_pow_left hl _

private def RadicalExtension (n k : ℕ) (E : FiniteGrp.{0}) : Prop :=
  ∃ N : FiniteGrp.{0}, Nat.card N = k ∧ SolvableOddCenter N ∧
    ∃ D : FiniteGrp.{0}, Nat.card D = n / k ∧ solvableRadical D = ⊥ ∧
      Nonempty (GroupExtension N E D)

private theorem radical_extension_count {n k m t b : ℕ} (hn : 0 < n)
    (hm : n ≤ 2 ^ m) (ht : oddPart n ≤ 2 ^ t) (hk : k ∈ n.divisors) (hs : k ≤ 2 ^ (3 * t))
    (hD : ∀ d, d ∣ n → gWith (fun G => solvableRadical G = ⊥) d ≤ 2 ^ b) :
    gWith (RadicalExtension n k) n ≤
      2 ^ ((3 * t) ^ 3 + 2 * (3 * t) + b + ((3 * t) ^ 2 * m +
        (2 * m + t * (t + 1) ^ 2 + 1) * t)) := by
  let C := 2 ^ ((3 * t) ^ 2 * m + (2 * m + t * (t + 1) ^ 2 + 1) * t)
  have hd := Nat.dvd_of_mem_divisors hk
  have hr : gWith SolvableOddCenter k ≤ 2 ^ ((3 * t) ^ 3 + 2 * (3 * t)) :=
    (Higman.gWith_le_of_order_cover (fun _ _ h => h.1)).trans
      (gWith_solvable_le_binary_cubic_of_order_le (Nat.pos_of_dvd_of_pos hd hn) hs)
  rw [pow_add, pow_add _ (_ + 2 * (3 * t)), mul_assoc]
  refine le_trans ?_ (Nat.mul_le_mul hr (Nat.mul_le_mul_right C
    (hD (n / k) (Nat.div_dvd_of_dvd hd))))
  unfold RadicalExtension
  apply gWith_by_restricted_kernel_le SolvableOddCenter
  · rintro N N' E e ⟨D, hc, hD, ⟨S⟩⟩
    exact ⟨D, hc, hD, ⟨changeKernel e S⟩⟩
  · intro N hc hN
    apply gWith_fixedKernel_by_restricted_quotient_le
    intro D hcard _
    exact gWith_extension_le_of_odd_center N D hN.2 (hc.le.trans hs)
      (hcard.le.trans ((Nat.div_le_self _ _).trans hm)) hn hm ht

private theorem trivial_binary_core_count {n m t b : ℕ} (hn : 0 < n)
    (hm : n ≤ 2 ^ m) (ht : oddPart n ≤ 2 ^ t)
    (hD : ∀ d, d ∣ n → gWith (fun G => solvableRadical G = ⊥) d ≤ 2 ^ b) :
    gWith TrivialBinaryCore n ≤
      2 ^ (m + ((3 * t) ^ 3 + 2 * (3 * t) + b + ((3 * t) ^ 2 * m +
        (2 * m + t * (t + 1) ^ 2 + 1) * t))) := by
  let I := n.divisors.filter (· ≤ 2 ^ (3 * t))
  let P (k : I) := RadicalExtension n k.val
  have hcover (E : FiniteGrp.{0}) (hE : Nat.card E = n) (h : TrivialBinaryCore E) :
      ∃ k, P k E := by
    let R := solvableRadical E
    obtain ⟨ho, hs⟩ := small_radical_of_trivial_binary_core E h
    have hk : Nat.card R ∈ I := by
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hE ▸ R.card_subgroup_dvd_card, hn.ne'⟩, ?_⟩
      rw [hE] at hs
      rw [mul_comm 3, pow_mul]
      exact hs.trans (Nat.pow_le_pow_left ht _)
    have hcard : Nat.card (E ⧸ R) = n / Nat.card R := by
      rw [← R.index_eq_card, R.index_eq_card_div, hE]
    have hbot : solvableRadical (E ⧸ R) = ⊥ :=
      quotient_solvableRadical_no_solvable_normal_subgroup E _ inferInstance inferInstance
    exact ⟨⟨_, hk⟩, FiniteGrp.of R, rfl, ho, FiniteGrp.of (E ⧸ R), hcard, hbot,
      ⟨extensionOfQuotient R (MulEquiv.refl _)⟩⟩
  refine (Higman.gWith_le_sum_of_order_cover P hcover).trans
    ((sum_le_sum fun k _ => by
      obtain ⟨hk, hs⟩ := mem_filter.mp k.property
      exact radical_extension_count hn hm ht hk hs hD).trans ?_)
  rw [sum_const, card_univ, Fintype.card_coe, smul_eq_mul, pow_add _ m]
  exact Nat.mul_le_mul_right _ ((card_filter_le n.divisors (fun x => x ≤ 2 ^ (3 * t))).trans
    ((Nat.card_divisors_le_self n).trans hm))

/-- An exponent for the cost of lifting a bound of `2^b` on the radical-free
counts to a bound relative to the number of Sylow two types. -/
def relativeRadicalBits (m t b : ℕ) : ℕ :=
  m + (m + ((3 * t) ^ 3 + 2 * (3 * t) + b + ((3 * t) ^ 2 * m +
    (2 * m + t * (t + 1) ^ 2 + 1) * t))) + (m ^ 2 + (2 + t) * m)

/-- The relative count only needs a census at divisors of the given order. -/
theorem g_le_of_radical_free_divisor_count {a q m t b : ℕ} (hq : Odd q)
    (hm : 2 ^ a * q ≤ 2 ^ m) (ht : q ≤ 2 ^ t)
    (hD : ∀ d, d ∣ 2 ^ a * q → gWith (fun G => solvableRadical G = ⊥) d ≤ 2 ^ b) :
    g (2 ^ a * q) ≤ g (2 ^ a) * 2 ^ relativeRadicalBits m t b := by
  have hc (u : ℕ) (hu : u ≤ a) : gWith TrivialBinaryCore (2 ^ u * q) ≤
      2 ^ (m + ((3 * t) ^ 3 + 2 * (3 * t) + b + ((3 * t) ^ 2 * m +
        (2 * m + t * (t + 1) ^ 2 + 1) * t))) := by
    have hd : 2 ^ u * q ∣ 2 ^ a * q := mul_dvd_mul_right (pow_dvd_pow 2 hu) _
    have hn := Nat.mul_pos (Nat.two_pow_pos u) hq.pos
    have he : oddPart (2 ^ u * q) = q :=
      Nat.ordCompl_pow_mul_of_not_dvd u Nat.prime_two hq.not_two_dvd_nat
    exact trivial_binary_core_count hn
      ((Nat.le_of_dvd (Nat.mul_pos (Nat.two_pow_pos a) hq.pos) hd).trans hm)
      (he.trans_le ht) (fun d h => hD d (h.trans hd))
  have hcover : g (2 ^ a * q) ≤
      gWith (HasBinaryCoreTerminalIn TrivialBinaryCore) (2 ^ a * q) := by
    rw [show g (2 ^ a * q) = gWith (fun _ => True) (2 ^ a * q) by simp [g, gWith]]
    refine Higman.gWith_le_of_order_cover (fun E _ _ => ?_)
    let T : Sylow 2 E := default
    exact ⟨T, fun N hN hp => @normal_pgroup_eq_bot_sylowCore_quotient E _ 2 _ T N hN hp⟩
  refine (hcover.trans (gWith_binary_core_terminal_le_of_sized_census hq _ hc)).trans
    (Nat.mul_le_mul_left _ ?_)
  have ha : 2 ^ a ≤ 2 ^ m := (Nat.le_mul_of_pos_right _ hq.pos).trans hm
  have ham := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ha
  have hmin : min a q + 1 ≤ 2 ^ m :=
    (Nat.succ_le_succ (min_le_left _ _)).trans ((Nat.lt_two_pow_self).trans_le ha)
  have hq' : 3 * q ≤ 2 ^ (2 + t) := by
    rw [pow_add]
    exact Nat.mul_le_mul (by decide) ht
  unfold relativeRadicalBits
  conv_rhs => rw [pow_add, pow_add _ m, pow_add _ (m ^ 2), pow_mul _ (2 + t)]
  exact Nat.mul_le_mul (Nat.mul_le_mul hmin le_rfl)
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left ham _))
      ((Nat.pow_le_pow_left hq' _).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) ham)))

end Erdos1160

/-- info: 'Erdos1160.g_le_of_radical_free_divisor_count' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_le_of_radical_free_divisor_count
