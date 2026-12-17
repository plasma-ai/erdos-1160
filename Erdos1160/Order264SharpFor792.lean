module

public import Erdos1160.OrderTwoHundredSixtyFourSylow

import Erdos1160.OrderSixtyNormalFive
import Erdos1160.OrderTwentyFour
import Erdos1160.PrimeActionConjugacy
import Mathlib.Algebra.Group.Subgroup.Actions

/-!
# The group count at order 264 from normal Sylow eleven

An order-eleven automorphism of a group of order twenty-four fixes a
Sylow two subgroup pointwise. The subgroup fixed by the automorphism
therefore has order at least eight and is the whole group.
-/

@[expose] public section

open CategoryTheory MulAction
open scoped Pointwise

namespace Erdos1160

/-- The automorphism group of a group of order twenty-four has order prime to eleven. -/
theorem eleven_not_dvd_card_mulAut_order_twenty_four {N : Type*} [Group N] [Finite N]
    (hN : Nat.card N = 24) : ¬ 11 ∣ Nat.card (MulAut N) := by
  intro hd
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut N) :=
    Finite.of_injective (fun f : MulAut N => (f : N → N)) DFunLike.coe_injective
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := MulAut N) 11 hd
  let P := Subgroup.zpowers a
  have hP : IsPGroup 11 P := by
    apply IsPGroup.of_card (n := 1)
    rw [Nat.card_zpowers, ha, pow_one]
  let R : Sylow 2 N := Classical.choice inferInstance
  have hR : R.index = 3 :=
    (sylow_card_index_of_card_eq_prime_pow_mul R (a := 3) (k := 3) hN (by decide)).2
  have hnot : ¬ 11 ∣ Nat.card (Sylow 2 N) := by
    intro h
    exact (by decide : ¬ 11 ∣ 3) (h.trans (hR ▸ R.card_dvd_index))
  obtain ⟨Q, hQ⟩ := hP.nonempty_fixed_point_of_prime_not_dvd_card (Sylow 2 N) hnot
  have hQcard : Nat.card Q = 8 :=
    (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 3) (k := 3) hN (by decide)).1
  have hmem (b : P) (x : Q) : b • (x : N) ∈ (Q : Subgroup N) := by
    have hs : b • (Q : Subgroup N) = (Q : Subgroup N) :=
      congrArg Sylow.toSubgroup (hQ b)
    rw [← hs]
    exact Subgroup.smul_mem_pointwise_smul _ _ _ x.property
  let : SMul P Q := ⟨fun b x => ⟨b • (x : N), hmem b x⟩⟩
  let : MulDistribMulAction P Q :=
    Subtype.coe_injective.mulDistribMulAction (Q : Subgroup N).subtype (fun _ _ => rfl)
  let B := FixedPoints.subgroup P Q
  have hBle : Nat.card B ≤ Nat.card Q := Nat.card_le_card_of_injective B.subtype Subtype.val_injective
  have hBmod := hP.card_modEq_card_fixedPoints Q
  change Nat.card Q % 11 = Nat.card B % 11 at hBmod
  have hB : B = ⊤ := B.eq_top_of_card_eq (by omega)
  let F := FixedPoints.subgroup P N
  have hQF : (Q : Subgroup N) ≤ F := by
    intro x hx
    have hxB : (⟨x, hx⟩ : Q) ∈ B := by rw [hB]; exact Subgroup.mem_top _
    intro b
    exact congrArg (fun y : Q => (y : N)) (hxB b)
  have hFlo : 8 ≤ Nat.card F := hQcard ▸
    Nat.card_le_card_of_injective (Subgroup.inclusion hQF) (Subgroup.inclusion_injective hQF)
  have hFdiv : Nat.card F ∣ 24 := hN ▸ F.card_subgroup_dvd_card
  have hFhi := Nat.le_of_dvd (by decide : 0 < 24) hFdiv
  have hFmod := hP.card_modEq_card_fixedPoints N
  change Nat.card N % 11 = Nat.card F % 11 at hFmod
  have hn13 : Nat.card F ≠ 13 := fun h => (by decide : ¬ 13 ∣ 24) (h ▸ hFdiv)
  have hF : F = ⊤ := F.eq_top_of_card_eq (by omega)
  have ha' : a = 1 := by
    apply MulEquiv.ext
    intro x
    have hxF : x ∈ F := by rw [hF]; exact Subgroup.mem_top x
    exact hxF ⟨a, Subgroup.mem_zpowers a⟩
  exact (by decide : 1 ≠ 11) ((orderOf_eq_one_iff.mpr ha').symm.trans ha)

/-- Every group of order 264 has a normal subgroup of order eleven. -/
theorem order_two_hundred_sixty_four_has_normal_eleven (G : FiniteGrp.{0})
    (hG : Nat.card G = 264) : HasNormalPrime 11 G := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  rcases order_two_hundred_sixty_four_sylow_cases G hG with h | ⟨N, hN, φ, ⟨e⟩⟩
  · exact h
  · have hC : Nat.card (CyclicPrime 11) = 11 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hφ := prime_action_eq_one_of_not_dvd hC
      (eleven_not_dvd_card_mulAut_order_twenty_four hN) φ
    subst φ
    change G ≃* N ⋊[(1 : CyclicPrime 11 →* MulAut N)] (CyclicPrime 11) at e
    let e' := e.trans (SemidirectProduct.mulEquivProd (N := N) (G := CyclicPrime 11))
    let f := (MonoidHom.fst N (CyclicPrime 11)).comp e'.toMonoidHom
    have hf : Function.Surjective f := Prod.fst_surjective.comp e'.surjective
    have hprod := Subgroup.card_ker_mul_card_of_surjective hf
    rw [hN, hG] at hprod
    exact ⟨f.ker, inferInstance, by omega⟩

private theorem card_order_twenty_four_actions_on_eleven_le (P : FiniteGrp.{0})
    (hP : Nat.card P = 24) : Nat.card (P →* MulAut (CyclicPrime 11)) ≤ 8 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let Q : Sylow 3 P := default
  have hQ := sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 8) hP (by decide)
  have hc : (Nat.card Q).Coprime (11 - 1) := by rw [hQ.1]; decide
  exact (card_actions_on_prime_le_index_of_coprime 11 (Q : Subgroup P) hc).trans_eq hQ.2

/-- At most 264 isomorphism classes of groups have order 264. -/
theorem g_two_hundred_sixty_four_le_264 : g 264 ≤ 264 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have horders : {G : FiniteGrp.{0} | Nat.card G = 264} =
      {G : FiniteGrp.{0} | Nat.card G = 264 ∧ HasNormalPrime 11 G} := by
    ext G
    exact ⟨fun h => ⟨h, order_two_hundred_sixty_four_has_normal_eleven G h⟩, And.left⟩
  calc
    g 264 = gWith (HasNormalPrime 11) 264 := by unfold g gWith; rw [horders]
    _ ≤ 8 * g 24 :=
      normal_prime_classes_le_of_actions_le 11 24 8 (by decide) card_order_twenty_four_actions_on_eleven_le
    _ ≤ 264 := Nat.mul_le_mul_left 8 g_twenty_four_le_thirty_three

end Erdos1160

/-- info: 'Erdos1160.g_two_hundred_sixty_four_le_264' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_two_hundred_sixty_four_le_264
