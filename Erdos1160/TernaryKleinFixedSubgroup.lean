module

public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Erdos1160.SmallTernaryAlternatingAction
import Mathlib.Algebra.Group.Action.End
import Mathlib.GroupTheory.OrderOfElement

/-!
# Fixed elements of a Klein four action at order twenty-seven

The common fixed subgroup is stable under the alternating group. If it
is nontrivial, the quotient has order at most nine and the induced Klein
four action is trivial. Each involution then fixes both the subgroup and
the quotient, which forces it to fix the whole odd-order group.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

private abbrev A := alternatingGroup (Fin 4)
private abbrev V := alternatingGroup.kleinFour (Fin 4)

/-- The subgroup fixed by every element of the Klein four group. -/
def kleinFourFixedSubgroup {K : Type*} [Group K]
    (ρ : alternatingGroup (Fin 4) →* MulAut K) : Subgroup K where
  carrier := {x | ∀ a ∈ alternatingGroup.kleinFour (Fin 4), ρ a x = x}
  one_mem' := fun a _ => map_one (ρ a)
  mul_mem' hx hy a ha := by rw [map_mul, hx a ha, hy a ha]
  inv_mem' hx a ha := by rw [map_inv, hx a ha]

private theorem klein_four_square_eq_one (w : A) (hw : w ∈ V) : w ^ 2 = 1 := by
  let v : V := ⟨w, hw⟩
  have hv : v ^ 2 = 1 := by
    rw [← alternatingGroup.exponent_kleinFour_of_card_eq_four (Nat.card_fin 4)]
    exact Monoid.pow_exponent_eq_one v
  exact congrArg (fun x : V => (x : A)) hv

private theorem klein_four_fixed_subgroup_map_eq {K : Type*} [Group K]
    (ρ : A →* MulAut K) (a : A) :
    (kleinFourFixedSubgroup ρ).map (ρ a).toMonoidHom = kleinFourFixedSubgroup ρ := by
  let F := kleinFourFixedSubgroup ρ
  have hNormal : V.Normal := alternatingGroup.normal_kleinFour (Nat.card_fin 4)
  have hStable (b : A) {x : K} (hx : x ∈ F) : ρ b x ∈ F := by
    change ∀ t ∈ V, ρ t (ρ b x) = ρ b x
    change ∀ t ∈ V, ρ t x = x at hx
    intro t ht
    have ht' : b⁻¹ * t * b ∈ V := by simpa only [inv_inv] using hNormal.conj_mem t ht b⁻¹
    calc
      ρ t (ρ b x) = ρ (t * b) x := by rw [map_mul, MulAut.mul_apply]
      _ = ρ (b * (b⁻¹ * t * b)) x := by rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
      _ = ρ b x := by rw [map_mul, MulAut.mul_apply, hx _ ht']
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact hStable a hx
  · intro x hx
    refine Subgroup.mem_map.mpr ⟨ρ a⁻¹ x, hStable a⁻¹ hx, ?_⟩
    change ρ a (ρ a⁻¹ x) = x
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]

private theorem card_quotient_dvd_nine_of_nontrivial_subgroup {K : Type*} [Group K] [Finite K]
    (hK : Nat.card K = 27) (F : Subgroup K) [F.Normal] (hF : F ≠ ⊥) :
    Nat.card (K ⧸ F) ∣ 9 := by
  have hFdiv : Nat.card F ∣ 3 ^ 3 := by
    change Nat.card F ∣ 27
    rw [← hK]
    exact F.card_subgroup_dvd_card
  obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hFdiv
  have hrPos : 1 ≤ r := by
    by_contra! h
    have hr0 : r = 0 := by omega
    rw [hr0, pow_zero] at hr
    exact hF (F.eq_bot_of_card_eq hr)
  have hFbound : 3 ≤ Nat.card F := by
    rw [hr]
    exact Nat.pow_le_pow_right (by decide : 0 < 3) hrPos
  have hProd := F.card_mul_index
  rw [F.index_eq_card, hK] at hProd
  have hQbound : Nat.card (K ⧸ F) ≤ 9 := by
    have hBound := Nat.mul_le_mul_right (Nat.card (K ⧸ F)) hFbound
    rw [hProd] at hBound
    omega
  have hQdiv : Nat.card (K ⧸ F) ∣ 3 ^ 3 := by
    change Nat.card (K ⧸ F) ∣ 27
    rw [← hK]
    exact F.card_quotient_dvd_card
  obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hQdiv
  have hrBound : r ≤ 2 := by
    by_contra! h
    have hr' : 27 ≤ 3 ^ r := Nat.pow_le_pow_right (by decide : 0 < 3) h
    omega
  exact hr ▸ pow_dvd_pow 3 hrBound

/-- An alternating group action on a commutative group of order twenty-seven
kills the Klein four or has trivial common Klein four fixed subgroup. -/
theorem kleinFour_le_ker_or_fixedSubgroup_eq_bot_of_card_twenty_seven {K : Type*}
    [CommGroup K] [Finite K] (hK : Nat.card K = 27)
    (ρ : alternatingGroup (Fin 4) →* MulAut K) :
    alternatingGroup.kleinFour (Fin 4) ≤ ρ.ker ∨ kleinFourFixedSubgroup ρ = ⊥ := by
  classical
  let F := kleinFourFixedSubgroup ρ
  by_cases hF : F = ⊥
  · exact Or.inr hF
  refine Or.inl ?_
  let : F.Normal := inferInstance
  let ψ : A →* MulAut (K ⧸ F) := {
    toFun a := QuotientGroup.congr F F (ρ a) (klein_four_fixed_subgroup_map_eq ρ a)
    map_one' := by
      ext q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective F q
      change QuotientGroup.mk' F (ρ 1 x) = QuotientGroup.mk' F x
      rw [map_one, MulAut.one_apply]
    map_mul' a b := by
      ext q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective F q
      change QuotientGroup.mk' F (ρ (a * b) x) = QuotientGroup.mk' F (ρ a (ρ b x))
      rw [map_mul, MulAut.mul_apply] }
  have hKill := kleinFour_le_ker_order_small_ternary_action
    (card_quotient_dvd_nine_of_nontrivial_subgroup hK F hF) ψ
  intro w hw
  apply MonoidHom.mem_ker.mpr
  apply MulEquiv.ext
  intro x
  have hQ : (ρ w x : K ⧸ F) = (x : K ⧸ F) :=
    DFunLike.congr_fun (MonoidHom.mem_ker.mp (hKill hw)) (QuotientGroup.mk' F x)
  let z := ρ w x / x
  have hz : z ∈ F := QuotientGroup.eq_iff_div_mem.mp hQ
  have hzFix : ρ w z = z := (show ∀ a ∈ V, ρ a z = z from hz) w hw
  have hxEq : ρ w x = z * x := (div_mul_cancel _ _).symm
  have hww : (ρ w) ^ 2 = 1 := by rw [← map_pow, klein_four_square_eq_one w hw, map_one]
  have hxx : ρ w (ρ w x) = x := by
    simpa only [pow_two, MulAut.mul_apply, MulAut.one_apply] using
      congrArg (fun e : MulAut K => e x) hww
  have hzzx : z * z * x = x := calc
    _ = z * (z * x) := mul_assoc _ _ _
    _ = ρ w (z * x) := by rw [map_mul, hzFix, hxEq]
    _ = x := by rw [← hxEq, hxx]
  have hz2 : z ^ 2 = 1 := by
    rw [pow_two]
    exact mul_right_cancel (hzzx.trans (one_mul x).symm)
  have hz27 : z ^ 27 = 1 := hK ▸ pow_card_eq_one' (x := z)
  have hdvd : orderOf z ∣ 1 := Nat.dvd_gcd
    (orderOf_dvd_of_pow_eq_one hz2) (orderOf_dvd_of_pow_eq_one hz27)
  have hz1 : z = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd)
  simpa only [hz1, one_mul, MulAut.one_apply] using hxEq

end Erdos1160

/-- info: 'Erdos1160.kleinFour_le_ker_or_fixedSubgroup_eq_bot_of_card_twenty_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.kleinFour_le_ker_or_fixedSubgroup_eq_bot_of_card_twenty_seven
