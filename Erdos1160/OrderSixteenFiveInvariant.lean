module

public import Mathlib.GroupTheory.PGroup

import Mathlib.Algebra.GroupWithZero.Action.End
import Mathlib.Algebra.Group.Subgroup.Actions
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Invariant kernels for a five action on a group of order sixteen
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Subgroup MulAction

private theorem divisor_sixteen_mod_five {d : ℕ} (hd : d ∣ 16) (hm : d % 5 = 1) :
    d = 1 ∨ d = 16 := by
  have hle := Nat.le_of_dvd (by decide : 0 < 16) hd
  have h6 : d ≠ 6 := fun h => (by decide : ¬ 6 ∣ 16) (h ▸ hd)
  have h11 : d ≠ 11 := fun h => (by decide : ¬ 11 ∣ 16) (h ▸ hd)
  omega

/-- A homomorphism from an ambient group restricts either faithfully or
trivially to a normal subgroup of order sixteen on which an order-five
subgroup acts faithfully. -/
theorem injective_or_trivial_of_sixteen_five_action {Q A : Type*} [Group Q] [Finite Q]
    [Group A] {T R : Subgroup Q} [T.Normal]
    (hT : Nat.card T = 16) (hR : Nat.card R = 5)
    (hfaith : ∀ r ∈ R, (∀ t ∈ T, Commute r t) → r = 1) (f : Q →* A) :
    Function.Injective (f.comp T.subtype) ∨ ∀ t ∈ T, f t = 1 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hRp : IsPGroup 5 R := IsPGroup.of_card (n := 1) hR
  let α : R →* MulAut T := MulAut.conjNormal.comp R.subtype
  let : MulDistribMulAction R T := MulDistribMulAction.compHom T α
  let F : Subgroup T :=
    { carrier := fixedPoints R T
      one_mem' := fun r => smul_one r
      mul_mem' := fun {x y} hx hy r => by rw [smul_mul', hx r, hy r]
      inv_mem' := fun {x} hx r => by rw [smul_inv', hx r] }
  have hF : F = ⊥ := by
    have h := hRp.card_modEq_card_fixedPoints T
    change Nat.card T % 5 = Nat.card F % 5 at h
    rw [hT] at h
    have hf := F.card_subgroup_dvd_card
    rw [hT] at hf
    rcases divisor_sixteen_mod_five hf h.symm with hf | hf
    · exact F.eq_bot_of_card_eq hf
    · have hFt : F = ⊤ := F.eq_top_of_card_eq (hf.trans hT.symm)
      let : Nontrivial R := Finite.one_lt_card_iff_nontrivial.mp (hR.symm ▸ (by decide : 1 < 5))
      obtain ⟨r, hr⟩ := exists_ne (1 : R)
      apply (hr (Subtype.ext (hfaith (r : Q) r.2 ?_))).elim
      intro t ht
      let t' : T := ⟨t, ht⟩
      have htF : t' ∈ F := hFt ▸ mem_top t'
      have he := congrArg Subtype.val (htF r)
      change (r : Q) * t * (r : Q)⁻¹ = t at he
      exact (mul_inv_eq_iff_eq_mul.mp he : (r : Q) * t = t * (r : Q))
  let D := (f.comp T.subtype).ker
  have hstable (r : R) (d : T) (hd : d ∈ D) : r • d ∈ D := by
    apply MonoidHom.mem_ker.mpr
    change f ((r : Q) * (d : Q) * (r : Q)⁻¹) = 1
    have hd' : f (d : Q) = 1 := MonoidHom.mem_ker.mp hd
    rw [map_mul, map_mul, map_inv, hd', mul_one, mul_inv_cancel]
  let : MulAction R D :=
    { smul := fun r d => ⟨r • (d : T), hstable r d d.2⟩
      one_smul := fun d => Subtype.ext (one_smul R (d : T))
      mul_smul := fun r s d => Subtype.ext (mul_smul r s (d : T)) }
  let d₀ : fixedPoints R D := ⟨1, fun r => Subtype.ext (smul_one r)⟩
  let : Unique (fixedPoints R D) :=
    { default := d₀
      uniq := fun d => by
        apply Subtype.ext
        apply Subtype.ext
        have h : ((d : D) : T) ∈ F := fun r => congrArg Subtype.val (d.2 r)
        exact mem_bot.mp (hF ▸ h) }
  have hDcard := hRp.card_modEq_card_fixedPoints D
  have he : Nat.card (fixedPoints R D) = 1 := Nat.card_unique
  have hDmod : Nat.card D % 5 = 1 := by
    change Nat.card D % 5 = Nat.card (fixedPoints R D) % 5 at hDcard
    rw [he] at hDcard
    exact hDcard
  have hDdvd := D.card_subgroup_dvd_card
  rw [hT] at hDdvd
  rcases divisor_sixteen_mod_five hDdvd hDmod with hd | hd
  · exact Or.inl ((MonoidHom.ker_eq_bot_iff _).mp (D.eq_bot_of_card_eq hd))
  · have h : D = ⊤ := D.eq_top_of_card_eq (hd.trans hT.symm)
    exact Or.inr fun t ht => MonoidHom.mem_ker.mp (show (⟨t, ht⟩ : T) ∈ D from h ▸ mem_top _)

end Erdos1160

/-- info: 'Erdos1160.injective_or_trivial_of_sixteen_five_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.injective_or_trivial_of_sixteen_five_action
