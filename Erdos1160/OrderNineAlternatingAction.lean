module

public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Mathlib.Algebra.Group.Action.End
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Alternating group actions on groups of order nine

The three nonidentity elements of the Klein four subgroup are conjugate.
Burnside's lemma forces their common fixed subgroup order to be one or nine.
An involution of a group of order nine with just one fixed point is inversion.
The three nonidentity elements cannot all act by inversion.
-/

@[expose] public section

open scoped BigOperators

namespace Erdos1160

private abbrev A := alternatingGroup (Fin 4)
private abbrev V := alternatingGroup.kleinFour (Fin 4)

private theorem card_four_points : Nat.card (Fin 4) = 4 := Nat.card_fin 4

private theorem kleinFour_sq (v : V) : v ^ 2 = 1 := by
  rw [← alternatingGroup.exponent_kleinFour_of_card_eq_four card_four_points]
  exact Monoid.pow_exponent_eq_one v

private theorem conjugate_involutions : ∀ a b : A, a ≠ 1 → b ≠ 1 →
    a * a = 1 → b * b = 1 → ∃ c : A, c * a * c⁻¹ = b := by
  decide +kernel

private def fixedSubgroup {K : Type*} [Group K] (e : MulAut K) : Subgroup K :=
  e.toMonoidHom.eqLocus (MonoidHom.id K)

private theorem fixedSubgroup_card_eq_of_conj {K : Type*} [Group K]
    (a b c : MulAut K) (h : c * a * c⁻¹ = b) :
    Nat.card (fixedSubgroup a) = Nat.card (fixedSubgroup b) := by
  have hc : b * c = c * a := by rw [← h, inv_mul_cancel_right]
  apply Nat.card_congr (c.toEquiv.subtypeEquiv ?_)
  intro x
  change a x = x ↔ b (c x) = c x
  have hx := congrArg (fun e : MulAut K => e x) hc
  change b (c x) = c (a x) at hx
  rw [hx, c.injective.eq_iff]

/-- An action of the alternating group on a group of order nine kills its Klein four subgroup. -/
theorem kleinFour_le_ker_order_nine_action {K : Type*} [Group K] [Finite K]
    (hK : Nat.card K = 9) (ρ : alternatingGroup (Fin 4) →* MulAut K) :
    alternatingGroup.kleinFour (Fin 4) ≤ ρ.ker := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcomm := IsPGroup.isMulCommutative_of_card_eq_prime_sq
    (p := 3) (show Nat.card K = 3 ^ 2 from hK)
  let f := ρ.comp V.subtype
  let : MulAction V K := MulAction.compHom K f
  let : Fintype V := Fintype.ofFinite V
  let : ∀ v : V, Fintype (MulAction.fixedBy K v) := fun _ => Fintype.ofFinite _
  let : Fintype (Quotient (MulAction.orbitRel V K)) := Fintype.ofFinite _
  have hV : Fintype.card V = 4 := by
    rw [Fintype.card_eq_nat_card, alternatingGroup.kleinFour_card_of_card_eq_four card_four_points]
  let : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [Nat.card_eq_fintype_card, hV]
    decide)
  obtain ⟨v, hv⟩ := exists_ne (1 : V)
  let d := Nat.card (fixedSubgroup (f v))
  have hdvd : d ∣ 9 := hK ▸ (fixedSubgroup (f v)).card_subgroup_dvd_card
  have hcard (w : V) (hw : w ≠ 1) : Nat.card (fixedSubgroup (f w)) = d := by
    have hw₁ : (w : A) ≠ 1 := fun hw₁ => hw (Subtype.ext hw₁)
    have hv₁ : (v : A) ≠ 1 := fun hv₁ => hv (Subtype.ext hv₁)
    have hw₂ : (w : A) * (w : A) = 1 := by
      simpa only [pow_two, Subgroup.coe_mul, Subgroup.coe_one] using
        congrArg (fun x : V => (x : A)) (kleinFour_sq w)
    have hv₂ : (v : A) * (v : A) = 1 := by
      simpa only [pow_two, Subgroup.coe_mul, Subgroup.coe_one] using
        congrArg (fun x : V => (x : A)) (kleinFour_sq v)
    obtain ⟨c, hc⟩ := conjugate_involutions w v hw₁ hv₁ hw₂ hv₂
    apply fixedSubgroup_card_eq_of_conj _ _ (ρ c)
    change ρ c * ρ w * (ρ c)⁻¹ = ρ v
    rw [← map_inv, ← map_mul, ← map_mul, hc]
  have hfixed (w : V) (hw : w ≠ 1) : Fintype.card (MulAction.fixedBy K w) = d := by
    rw [Fintype.card_eq_nat_card]
    exact hcard w hw
  have hone : Fintype.card (MulAction.fixedBy K (1 : V)) = 9 := by
    have h : MulAction.fixedBy K (1 : V) = Set.univ := by
      ext x
      simp [MulAction.mem_fixedBy]
    rw [Fintype.card_eq_nat_card, h, Nat.card_coe_set_eq, Set.ncard_univ, hK]
  have hsum := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (G := V) (X := K)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : V)), hone, hV] at hsum
  have hs : ∑ w ∈ (Finset.univ : Finset V).erase 1, Fintype.card (MulAction.fixedBy K w) =
      3 * d := by
    rw [Finset.sum_congr rfl (fun w hw => hfixed w (Finset.mem_erase.mp hw).1),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (1 : V)),
      Finset.card_univ, hV, nsmul_eq_mul]
    norm_num
  rw [hs] at hsum
  have hd : d = 1 ∨ d = 9 := by
    have hdle := Nat.le_of_dvd (by decide : 0 < 9) hdvd
    interval_cases d <;> norm_num at *
    omega
  rcases hd with hd | hd
  · exfalso
    have hinv (w : V) (hw : w ≠ 1) (x : K) : f w x = x⁻¹ := by
      have hsq : (f w) ^ 2 = 1 := by rw [← map_pow, kleinFour_sq, map_one]
      have hα : f w (f w x) = x := by
        simpa only [pow_two, MulAut.mul_apply, MulAut.one_apply] using
          congrArg (fun a : MulAut K => a x) hsq
      have hh : f w (f w x * x) = f w x * x := by
        rw [map_mul, hα]
        exact hcomm.is_comm.comm _ _
      have hbot : fixedSubgroup (f w) = ⊥ := (fixedSubgroup (f w)).eq_bot_of_card_eq
        ((hcard w hw).trans hd)
      have hb : f w x * x ∈ fixedSubgroup (f w) := hh
      rw [hbot, Subgroup.mem_bot] at hb
      exact eq_inv_of_mul_eq_one_left hb
    let T := ((Finset.univ : Finset V).erase 1).erase v
    have hT : T.card = 2 := by
      rw [Finset.card_erase_of_mem (by simp [hv]), Finset.card_erase_of_mem (Finset.mem_univ (1 : V)),
        Finset.card_univ, hV]
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [hT]; decide)
    have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
    have hw1 : w ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
    have hvw : v * w ≠ 1 := by
      intro h
      apply hwv
      exact (eq_inv_of_mul_eq_one_right h).trans
        (eq_inv_of_mul_eq_one_right (by simpa only [pow_two] using kleinFour_sq v)).symm
    obtain ⟨x, hx⟩ : ∃ x : K, x ≠ 1 := by
      let : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp (by rw [hK]; decide)
      exact exists_ne 1
    have h := hinv (v * w) hvw x
    rw [map_mul, MulAut.mul_apply, hinv w hw1, hinv v hv, inv_inv] at h
    have hx2 : x ^ 2 = 1 := by
      calc
        x ^ 2 = x * x := pow_two _
        _ = x * x⁻¹ := congrArg (x * ·) h
        _ = 1 := mul_inv_cancel x
    have hx9 : orderOf x ∣ 9 := hK ▸ orderOf_dvd_natCard x
    have hx1 := Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hx2) hx9
    exact hx (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hx1))
  · intro a ha
    let w : V := ⟨a, ha⟩
    by_cases hw : w = 1
    · change f w = 1
      rw [hw, map_one]
    · have htop := (fixedSubgroup (f w)).eq_top_of_card_eq ((hcard w hw).trans (hd.trans hK.symm))
      apply MonoidHom.mem_ker.mpr
      change f w = 1
      ext x
      have hx : x ∈ fixedSubgroup (f w) := by rw [htop]; exact Subgroup.mem_top x
      exact hx

/-- info: 'Erdos1160.kleinFour_le_ker_order_nine_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kleinFour_le_ker_order_nine_action

end Erdos1160
