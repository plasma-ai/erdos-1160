module

public import Erdos1160.SylowCore

import Mathlib.Algebra.Group.Subgroup.Actions

/-!
# The self-normalizing Sylow eleven case at order 1584
-/

@[expose] public section

open scoped Pointwise

namespace Erdos1160

/-- A Sylow eleven subgroup of order eleven cannot be self-normalizing
in the presence of a normal subgroup of order 144. -/
theorem order1584_not_self_normalizing_of_normal_order144
    {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 11)]
    (P : Sylow 11 G) (K : Subgroup G) [K.Normal]
    (hP : Nat.card P = 11) (hK : Nat.card K = 144) :
    Subgroup.normalizer (P : Set G) ≠ (P : Subgroup G) := by
  classical
  intro he
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let act : P →* MulAut K := MulAut.conjNormal.comp (P : Subgroup G).subtype
  let : MulDistribMulAction P K := MulDistribMulAction.compHom K act
  have hsmul (p : P) (k : K) : ((p • k : K) : G) = (p : G) * k * (p : G)⁻¹ :=
    MulAut.conjNormal_apply (p : G) k
  have hinfo (S : Sylow 3 K) : Nat.card S = 9 ∧ S.index = 16 :=
    sylow_card_index_of_card_eq_prime_pow_mul (a := 2) (k := 16) S hK (by decide)
  let R : Sylow 3 K := default
  have hnd : ¬ 11 ∣ Nat.card (Sylow 3 K) :=
    fun h => (by decide : ¬ 11 ∣ 16) (h.trans ((hinfo R).2 ▸ R.card_dvd_index))
  obtain ⟨S, hS⟩ := P.isPGroup'.nonempty_fixed_point_of_prime_not_dvd_card (Sylow 3 K) hnd
  have hstable (p : P) (x : S) : p • (x : K) ∈ (S : Subgroup K) := by
    have hs : p • (S : Subgroup K) = S :=
      congrArg Sylow.toSubgroup (MulAction.mem_fixedPoints.mp hS p)
    have hx := Subgroup.smul_mem_pointwise_smul (x : K) p (S : Subgroup K) x.property
    rwa [hs] at hx
  let : SMul P S := ⟨fun p x => ⟨p • (x : K), hstable p x⟩⟩
  let : MulDistribMulAction P S :=
    Subtype.coe_injective.mulDistribMulAction (S : Subgroup K).subtype (fun _ _ => rfl)
  let B := FixedPoints.subgroup P S
  have hBbound : Nat.card B ≤ Nat.card S :=
    Nat.card_le_card_of_injective B.subtype Subtype.val_injective
  have hBmod := P.isPGroup'.card_modEq_card_fixedPoints S
  change Nat.card S % 11 = Nat.card B % 11 at hBmod
  have hcardS := (hinfo S).1
  have hBtop : B = ⊤ := B.eq_top_of_card_eq (by omega)
  have hSF : (S : Subgroup K) ≤ (Subgroup.centralizer (P : Set G)).comap K.subtype := by
    intro x hx
    have hxB : (⟨x, hx⟩ : S) ∈ B := hBtop.symm ▸ Subgroup.mem_top _
    change (x : G) ∈ Subgroup.centralizer (P : Set G)
    apply Subgroup.mem_centralizer_iff.mpr
    intro p hp
    have h := congrArg (fun t : S => ((t : K) : G)) (hxB ⟨p, hp⟩)
    exact mul_inv_eq_iff_eq_mul.mp ((hsmul ⟨p, hp⟩ x).symm.trans h)
  have hSP : (S : Subgroup K).map K.subtype ≤ (P : Subgroup G) := by
    rw [← he]
    exact (Subgroup.map_le_iff_le_comap.mpr hSF).trans (Subgroup.centralizer_le_normalizer _)
  have hmap : Nat.card ((S : Subgroup K).map K.subtype) = 9 :=
    (Subgroup.card_map_of_injective K.subtype_injective).trans hcardS
  have hd := Subgroup.card_dvd_of_le hSP
  rw [hmap, hP] at hd
  exact (by decide : ¬ 9 ∣ 11) hd

end Erdos1160

/-- info: 'Erdos1160.order1584_not_self_normalizing_of_normal_order144' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1584_not_self_normalizing_of_normal_order144
