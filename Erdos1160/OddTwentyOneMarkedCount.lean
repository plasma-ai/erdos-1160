module

public import Erdos1160.Order5376CoreQuotients
public import Erdos1160.SmallBinaryMarkedOuterActions

import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.External.Burnside.Burnside
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.MarkedOuterActionSylowDefectCount
import all Erdos1160.OddTwentyOnePrimitiveCore
import all Erdos1160.OrderOneHundredSixtyEight
import Erdos1160.OrderOneHundredSixtyEightSylow
import Erdos1160.RestrictedQuotientExtensionCount
import Erdos1160.SolvableOddCoreQuotient

/-!
# Nonsolvable groups with odd part twenty-one

After removing the binary core the quotient has order 168 or 336.
In either case a subgroup of order 21 and one additional element
generate the quotient. The outer action and the defects on a Sylow
two-subgroup then give the same extension bound for both cases.
-/

@[expose] public section

namespace Erdos1160.TwentyOne

private theorem models_le :
    gWith OddTwentyOneNonsolvableCoreModel 168 ≤ 240 := by
  refine (Higman.gWith_le_of_order_cover ?_).trans faithful_seven_classes_le
  intro G hG h
  have deny (N : Subgroup G) (hn : N.Normal) (hc : Nat.card N = 7 ∨ Nat.card N = 3) :
      False := by
    let : N.Normal := hn
    have hprod := N.card_mul_index
    rw [N.index_eq_card, hG] at hprod
    have hsolN : Group.IsSolvable N := by
      apply solvable_of_dvd_binary_mul_twenty_one_of_forbidden_prime (u := 3)
      · rw [show (2 : ℕ) ^ 3 * 21 = 168 by decide, ← hG]; exact N.card_subgroup_dvd_card
      · rcases hc with h | h <;> rw [h] <;> decide
    have hsolQ : Group.IsSolvable (G ⧸ N) := by
      apply solvable_of_dvd_binary_mul_twenty_one_of_forbidden_prime (u := 3)
      · rw [show (2 : ℕ) ^ 3 * 21 = 168 by decide, ← hG]; exact N.card_quotient_dvd_card
      · rcases hc with h | h <;> rw [h] at hprod <;> omega
    exact h.1 (Group.isSolvable_of_subgroup_quotient N)
  rcases order_one_hundred_sixty_eight_sylow_cases_with_transitive_action hG with
      ⟨N, hn, hc⟩ | ⟨N, hn, hc⟩ | hf
  · exact (deny N hn (Or.inl hc)).elim
  · exact (deny N hn (Or.inr hc)).elim
  exact hf

def weight (r b : ℕ) : ℕ :=
  let L := if r ≤ 5 then (if r ≤ 4 then 9 else 31) else 4 ^ r
  L ^ 2 * (2 ^ r) ^ r * (2 ^ r) ^ (b + 1).choose 2

private def family (a b : ℕ) (E : FiniteGrp.{0}) : Prop :=
  ∃ Q : FiniteGrp.{0}, Nat.card Q = 2 ^ b * 21 ∧ OddTwentyOneNonsolvableCoreModel Q ∧
    ExtensionOfKernelOrder (2 ^ (a - b)) Q E

private theorem fixed {r b : ℕ} (N Q : FiniteGrp.{0}) (hN : Nat.card N = 2 ^ r)
    (hQ : Nat.card Q = 2 ^ b * 21) (hM : OddTwentyOneNonsolvableCoreModel Q)
    (hb : b = 3 ∨ b = 4) :
    gWith (fun E => Nonempty (GroupExtension N E Q)) (2 ^ r * (2 ^ b * 21)) ≤ weight r b := by
  have hm : ∃ (H : Subgroup Q) (x : Fin 1 → Q), Nat.card H = 21 ∧
      H ⊔ Subgroup.closure (Set.range x) = ⊤ := by
    rcases hb with rfl | rfl
    · exact exists_one_marked_generator_of_order168 hQ hM.2.1
    · exact exists_one_marked_generator_of_order336 hQ hM
  obtain ⟨H, x, hH, hgen⟩ := hm
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Group.IsSolvable H := burnside_solvable (p := 3) (q := 7) (a := 1) (b := 1) hH
  let P : Sylow 2 Q := default
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P hQ (by decide : ¬ 2 ∣ 21)
  have hcop : (Nat.card N).Coprime P.toSubgroup.index := by
    rw [hN, hi]
    exact (by decide : Nat.Coprime 2 21).pow_left r
  have hAut := card_mulAut_le_of_card_two_pow N hN
  unfold weight
  by_cases hr : r ≤ 5
  · have hh := gWith_extension_small_binary_marked_le N Q hN hr H x hgen hH P.toSubgroup hP hcop
    rw [hN, hQ, pow_one] at hh
    rw [ite_eq_left hr]
    exact hh.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hAut))
  let O := MulAut N ⧸ (MulAut.conj : N →* MulAut N).range
  have ho : Nat.card O ≤ (2 ^ r) ^ r :=
    (Nat.card_le_card_of_surjective _
      (QuotientGroup.mk'_surjective (MulAut.conj : N →* MulAut N).range)).trans hAut
  have hh := gWith_extension_le_of_solvable_odd_subgroup_and_sylow_defects N Q hN H x hgen
    (hH ▸ (by decide : Odd 21)) P.toSubgroup hP hcop
  change gWith _ _ ≤ ((4 ^ r) ^ (Nat.card H).primeFactorsList.length * Nat.card O ^ 1) * _ at hh
  rw [hN, hQ, hH, show (21 : ℕ).primeFactorsList.length = 2 by decide +kernel, pow_one] at hh
  rw [ite_eq_right hr]
  exact hh.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ho))

private theorem family_le {a b C : ℕ} (ha : 4 ≤ a) (hb : b = 3 ∨ b = 4)
    (hc : gWith OddTwentyOneNonsolvableCoreModel (2 ^ b * 21) ≤ C) :
    gWith (family a b) (2 ^ a * 21) ≤ C * (g (2 ^ (a - b)) * weight (a - b) b) := by
  have he : 2 ^ (a - b) * (2 ^ b * 21) = 2 ^ a * 21 := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
  rw [← he]
  refine (gWith_extensionOfKernelOrder_by_restricted_quotient_le
    OddTwentyOneNonsolvableCoreModel _ _ _ ?_).trans (Nat.mul_le_mul_right _ hc)
  intro Q hQ hM
  apply gWith_by_kernel_le (fun N E => Nonempty (GroupExtension N E Q))
  · rintro N N' E e ⟨S⟩
    exact ⟨changeKernel e S⟩
  exact fun N hN => fixed N Q hN hQ hM hb

private theorem cover {a : ℕ} (E : FiniteGrp.{0}) (hE : Nat.card E = 2 ^ a * 21)
    (hns : ¬ Group.IsSolvable E) : family a 3 E ∨ family a 4 E := by
  obtain ⟨P, hnsQ, h8⟩ := has_eight_sylow_seven_core_quotient_of_nonsolvable_odd_twenty_one hE hns
  obtain ⟨b, hb, hQ, _⟩ := exists_card_sylow_core_quotient P hE (by decide : ¬ 2 ∣ 21)
  have hcore : ∀ N : Subgroup (E ⧸ P.normalCore), N.Normal → IsPGroup 2 N → N = ⊥ :=
    fun N hN hP => @normal_pgroup_eq_bot_sylowCore_quotient E _ 2 _ P N hN hP
  have hK : Nat.card P.normalCore = 2 ^ (a - b) := by
    have hprod := P.normalCore.card_mul_index
    rw [P.normalCore.index_eq_card, hQ, hE, ← mul_assoc] at hprod
    have hpow := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 21) hprod
    rw [← Nat.sub_add_cancel hb, pow_add] at hpow
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos b) hpow
  have hf : family a b E :=
    ⟨FiniteGrp.of (E ⧸ P.normalCore), hQ, ⟨hnsQ, h8, hcore⟩, hK ▸
      extensionOfKernelOrder_of_quotient P.normalCore (MulEquiv.refl _)⟩
  rcases binary_exponent_eq_three_or_four_of_nonsolvable_odd_twenty_one_core_free
    hQ hnsQ hcore with rfl | rfl
  · exact Or.inl hf
  · exact Or.inr hf

theorem nonsolvable_le {a u v : ℕ} (ha : 4 ≤ a)
    (hu : g (2 ^ (a - 3)) ≤ u) (hv : g (2 ^ (a - 4)) ≤ v) :
    gWith (fun G => ¬ Group.IsSolvable G) (2 ^ a * 21) ≤
      240 * (u * weight (a - 3) 3) + 120 * (v * weight (a - 4) 4) := by
  let F : Fin 2 → FiniteGrp.{0} → Prop := ![family a 3, family a 4]
  have h := Higman.gWith_le_sum_of_order_cover F (P := fun G => ¬ Group.IsSolvable G)
    (n := 2 ^ a * 21) (by
      intro E hE hs
      rcases cover E hE hs with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩)
  rw [Fin.sum_univ_two] at h
  refine h.trans (Nat.add_le_add ?_ ?_)
  · exact (family_le ha (Or.inl rfl) models_le).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hu))
  · exact (family_le ha (Or.inr rfl) gWith_order336_oddTwentyOneNonsolvableCoreModel_le).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hv))

end Erdos1160.TwentyOne

/-- info: 'Erdos1160.TwentyOne.nonsolvable_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.TwentyOne.nonsolvable_le
