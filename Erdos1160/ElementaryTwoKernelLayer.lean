module

public import Erdos1160.BinaryCoordinates
public import Erdos1160.CentralPrimeSubgroup
public import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Invariant elementary layers of a normal 2-group
-/

@[expose] public section

namespace Erdos1160

/-- The central elements of a group whose order divides two. -/
def centralTwoTorsion (K : Type*) [Group K] : Subgroup K where
  carrier := {x | x ∈ Subgroup.center K ∧ x ^ 2 = 1}
  one_mem' := ⟨(Subgroup.center K).one_mem, one_pow 2⟩
  mul_mem' {x y} hx hy := by
    have hc : Commute x y := Subgroup.mem_center_iff.mp hy.1 x
    exact ⟨(Subgroup.center K).mul_mem hx.1 hy.1, by rw [hc.mul_pow, hx.2, hy.2, one_mul]⟩
  inv_mem' {x} hx := ⟨(Subgroup.center K).inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩

instance centralTwoTorsion_characteristic (K : Type*) [Group K] :
    (centralTwoTorsion K).Characteristic := by
  refine Subgroup.characteristic_iff_le_comap.mpr fun φ x hx => ?_
  refine ⟨Subgroup.characteristic_iff_le_comap.mp
    (inferInstance : (Subgroup.center K).Characteristic) φ hx.1, ?_⟩
  change φ x ^ 2 = 1
  rw [← map_pow, hx.2, map_one]

private theorem one_lt_card_centralTwoTorsion {K : Type*} [Group K] [Finite K]
    (hK : IsPGroup 2 K) (hne : 1 < Nat.card K) : 1 < Nat.card (centralTwoTorsion K) := by
  obtain ⟨s, hs⟩ := hK.exists_card_eq
  have hs0 : s ≠ 0 := by rintro rfl; simp_all
  have hdiv : 2 ∣ Nat.card (⊤ : Subgroup K) := by
    rw [Subgroup.card_top, hs]
    exact dvd_pow_self 2 hs0
  obtain ⟨Z, hcard, hZ, -⟩ := exists_central_prime_le_normal hK (⊤ : Subgroup K) hdiv
  have hle : Z ≤ centralTwoTorsion K := by
    intro z hz
    exact ⟨hZ hz, congrArg Subtype.val (hcard ▸ (pow_card_eq_one' (x := (⟨z, hz⟩ : Z))))⟩
  exact (show 1 < Nat.card Z by omega).trans_le (Subgroup.card_le_of_le hle)

/-- Quotienting by a characteristic elementary layer in a nontrivial normal 2-kernel
strictly decreases the remaining kernel order. The two kernel orders multiply exactly. -/
theorem exists_elementary_two_kernel_layer {A B : Type*} [Group A] [Finite A] [Group B]
    (f : A →* B) (hK : IsPGroup 2 f.ker) (hne : 1 < Nat.card f.ker) :
    ∃ (L : Subgroup A) (_ : L.Normal) (hle : L ≤ f.ker), (1 < Nat.card L) ∧
      (∃ e, Nonempty (L ≃* Multiplicative (Fin e → ZMod 2))) ∧
      IsPGroup 2 (QuotientGroup.lift L f hle).ker ∧
      Nat.card (QuotientGroup.lift L f hle).ker < Nat.card f.ker ∧
      Nat.card (QuotientGroup.lift L f hle).ker * Nat.card L = Nat.card f.ker := by
  let K := f.ker
  let T := centralTwoTorsion K
  let L := T.map K.subtype
  let hle : L ≤ K := Subgroup.map_subtype_le T
  let π := QuotientGroup.mk' L
  have he := T.equivMapOfInjective K.subtype K.subtype_injective
  have hcard : 1 < Nat.card L := (Nat.card_congr he.toEquiv) ▸ one_lt_card_centralTwoTorsion hK hne
  obtain ⟨e, ⟨b⟩⟩ := Higman.finite_mulEquiv_binary_of_sq_eq_one
    (show ∀ x : T, x ^ 2 = 1 from fun x => Subtype.ext x.property.2)
  refine ⟨L, inferInstance, hle, hcard, ⟨e, ⟨he.symm.trans b⟩⟩, ?_, ?_⟩
  · rw [QuotientGroup.ker_lift]
    exact hK.map π
  · rw [QuotientGroup.ker_lift]
    have hindex : L.relIndex K = Nat.card (K.map π) := by
      simpa only [π, QuotientGroup.ker_mk'] using K.relIndex_ker π
    have hp := L.relIndex_mul_card K
    rw [hindex, inf_eq_left.mpr hle] at hp
    refine ⟨?_, hp⟩
    change Nat.card (K.map π) < Nat.card K
    rw [← hp]
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hcard (Nat.card_pos (α := K.map π))

end Erdos1160

/-- info: 'Erdos1160.exists_elementary_two_kernel_layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_elementary_two_kernel_layer
