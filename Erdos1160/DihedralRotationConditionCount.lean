module

public import Erdos1160.MixedDihedralRotationCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.MixedDihedralRotationCount

/-!
# Restricting the rotations counted in a dihedral extension

A property preserved by conjugation and inversion passes to the rotation
representative used in the class count.
-/

@[expose] public section

open CategoryTheory GroupExtension

namespace Erdos1160

/-- A dihedral extension with normalized lifts whose rotation satisfies a specified condition. -/
def HasDihedralRotationCondition (N : Type) [Group N] (R : MulAut N → Prop)
    (E : FiniteGrp.{0}) : Prop :=
  ∃ S : GroupExtension N E (DihedralGroup 3), ∃ d : S.DihedralLifts, R (S.conjAct d.rotation)

/-- Sum the bounds for the admissible rotation representatives. -/
theorem gWith_dihedral_rotation_condition_le_of_fiber_bound (N : Type) [Group N] [Finite N]
    {n B C : ℕ} (hN : Nat.card N = 2 ^ n) [Fact (Nat.Prime 3)]
    (P : Sylow 3 (frattiniQuotientMulAut N).range)
    (hP : (Nat.card P - 1) / 2 ≤ C) (R : MulAut N → Prop) (hRone : ¬ R 1)
    (hRconj : ∀ e a : MulAut N, R (MulAut.conj e a) ↔ R a)
    (hRinv : ∀ a : MulAut N, R a⁻¹ ↔ R a)
    (hB : ∀ a : MulAut N, orderOf a = 3 → R a →
      gWith (fun E => ∃ S : GroupExtension N E (DihedralGroup 3), ∃ d : S.DihedralLifts,
        S.conjAct d.rotation = a) (Nat.card N * 6) ≤ B) :
    gWith (HasDihedralRotationCondition N R) (Nat.card N * 6) ≤ C * B := by
  classical
  let : Finite (MulAut (N ⧸ frattini N)) := Finite.of_injective
    (fun e : MulAut (N ⧸ frattini N) => (e : N ⧸ frattini N → N ⧸ frattini N))
      DFunLike.coe_injective
  obtain ⟨I, rep, hrep⟩ := exists_frattini_rotation_representatives (IsPGroup.of_card hN) P
  let J := {i : I // R (rep i).val}
  let Q (i : J) (E : FiniteGrp.{0}) :=
    ∃ S : GroupExtension N E (DihedralGroup 3), ∃ d : S.DihedralLifts,
      S.conjAct d.rotation = (rep i.val).val
  let : Fintype J := Fintype.ofFinite _
  have hcover : gWith (HasDihedralRotationCondition N R) (Nat.card N * 6) ≤
      ∑ i : J, gWith (Q i) (Nat.card N * 6) := by
    apply Higman.gWith_le_sum_of_order_cover Q
    rintro E _ ⟨S, d, hR⟩
    let a := S.conjAct d.rotation
    have ha : orderOf a = 3 := orderOf_eq_prime (by
      change S.conjAct d.rotation ^ 3 = 1
      rw [← map_pow, d.rotation_cube, map_one]) (fun h => hRone (h ▸ hR))
    obtain ⟨i, e, he⟩ := hrep a ha
    have hi : R (rep i).val := by
      have h := (hRconj e a).mpr hR
      rcases he with he | he
      · exact he ▸ h
      · exact (hRinv _).mp (he ▸ h)
    obtain ⟨T, d', hd'⟩ := normalize_rotation d e (rep i).val he
    exact ⟨⟨i, hi⟩, T, d', hd'⟩
  have hJ : Nat.card J ≤ C := by
    have hle : Nat.card J ≤ Nat.card {H : Subgroup P // Nat.card H = 3} :=
      Nat.card_le_card_of_injective (fun j : J => j.val.val)
        (Subtype.val_injective.comp Subtype.val_injective)
    have h := three_subgroups_card_bound (G := P)
    omega
  calc
    _ ≤ ∑ i : J, gWith (Q i) (Nat.card N * 6) := hcover
    _ ≤ ∑ _ : J, B := Finset.sum_le_sum fun j _ => hB (rep j.val).val (rep j.val).property j.property
    _ = Nat.card J * B := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card]
      rfl
    _ ≤ C * B := Nat.mul_le_mul_right _ hJ

end Erdos1160

/-- info: 'Erdos1160.gWith_dihedral_rotation_condition_le_of_fiber_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_dihedral_rotation_condition_le_of_fiber_bound
