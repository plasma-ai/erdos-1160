module

public import Erdos1160.DihedralTwoFixedRotationCount
import all Erdos1160.DihedralBoundedFixedRotationCount
import all Erdos1160.DihedralTwoFixedRotationCount
import all Erdos1160.MixedDihedralRotationCount

/-!
# Counting dihedral lifts with a prescribed number of fixed elements

Normalize the rotation up to conjugation and inversion, then count the
possible reflection actions and squares in each resulting family.
-/

@[expose] public section

open CategoryTheory GroupExtension

namespace Erdos1160

/-- A normalized dihedral lift whose rotation fixes exactly `F` elements of the kernel. -/
def HasExactFixedDihedralRotation (N : Type) [Group N] (F : ℕ) (E : FiniteGrp.{0}) : Prop :=
  ∃ S : GroupExtension N E (DihedralGroup 3), ∃ d : S.DihedralLifts,
    Nat.card {x : N // S.conjAct d.rotation x = x} = F

/-- The number of rotation fixed points is invariant under reidentification of the kernel. -/
theorem hasExactFixedDihedralRotation_changeKernel (N N' E : FiniteGrp.{0}) {F : ℕ}
    (e : N' ≃* N) (h : HasExactFixedDihedralRotation N F E) :
    HasExactFixedDihedralRotation N' F E := by
  obtain ⟨S, d, hd⟩ := h
  refine ⟨changeKernel e S, DihedralLifts.withKernel d e, ?_⟩
  change Nat.card {x : N' // (changeKernel e S).conjAct d.rotation x = x} = F
  rw [changeKernel_conjAct]
  refine (Nat.card_congr (e.toEquiv.subtypeEquiv ?_)).trans hd
  intro x
  change e.symm (S.conjAct d.rotation (e x)) = x ↔ S.conjAct d.rotation (e x) = e x
  exact MulEquiv.symm_apply_eq e

/-- Count the selected rotation representatives with any bound on each
fixed-rotation fibre of classes. -/
theorem gWith_exactFixed_dihedral_rotation_le_of_fiber_bound
    (N : Type) [Group N] [Finite N] {n B C F : ℕ}
    (hN : Nat.card N = 2 ^ n) (hF : F < 2 ^ n) [Fact (Nat.Prime 3)]
    (P : Sylow 3 (frattiniQuotientMulAut N).range)
    (hP : (Nat.card P - 1) / 2 ≤ C)
    (hB : ∀ a : MulAut N, orderOf a = 3 → Nat.card {x : N // a x = x} = F →
      gWith (fun E => ∃ S : GroupExtension N E (DihedralGroup 3), ∃ d : S.DihedralLifts,
        S.conjAct d.rotation = a) (Nat.card N * 6) ≤ B) :
    gWith (HasExactFixedDihedralRotation N F) (Nat.card N * 6) ≤ C * B := by
  classical
  let hpg := IsPGroup.of_card hN
  let : Finite (MulAut (N ⧸ frattini N)) := Finite.of_injective
    (fun e : MulAut (N ⧸ frattini N) => (e : N ⧸ frattini N → N ⧸ frattini N)) DFunLike.coe_injective
  obtain ⟨I, rep, hrep⟩ := exists_frattini_rotation_representatives hpg P
  let J := {i : I // Nat.card {x : N // (rep i).val x = x} = F}
  let X := classesWith (HasExactFixedDihedralRotation N F) (Nat.card N * 6)
  let Q (i : J) (E : FiniteGrp.{0}) :=
    ∃ S : GroupExtension N E (DihedralGroup 3), ∃ d : S.DihedralLifts,
      S.conjAct d.rotation = (rep i.val).val
  let Y (i : J) := classesWith (Q i) (Nat.card N * 6)
  have hcover (x : X) : ∃ i : J, x.val ∈ Y i := by
    obtain ⟨E, ⟨hE, S, d, hfix⟩, hcls⟩ := x.property
    let a := S.conjAct d.rotation
    have hne : a ≠ 1 := by
      intro he
      change Nat.card {x : N // a x = x} = F at hfix
      simp [he, hN] at hfix
      exact (Nat.ne_of_gt hF) hfix
    have ha : orderOf a = 3 := orderOf_eq_prime (by
      change S.conjAct d.rotation ^ 3 = 1
      rw [← map_pow, d.rotation_cube, map_one]) hne
    obtain ⟨i, e, he⟩ := hrep a ha
    have hi : Nat.card {x : N // (rep i).val x = x} = F := by
      rcases he with h | h
      · rw [← h, card_fixed_conj]
        exact hfix
      · rw [← card_fixed_inv (rep i).val, ← h, card_fixed_conj]
        exact hfix
    obtain ⟨T, d', hd'⟩ := normalize_rotation d e (rep i).val he
    exact ⟨⟨i, hi⟩, E, ⟨hE, T, d', hd'⟩, hcls⟩
  let encode (x : X) : Σ j : J, Y j := ⟨(hcover x).choose, x.val, (hcover x).choose_spec⟩
  have hinj : Function.Injective encode := by
    intro x y hxy
    exact Subtype.ext (congrArg (fun z : Σ j : J, Y j => z.2.val) hxy)
  let : Fintype J := Fintype.ofFinite _
  let : ∀ j : J, Finite (Y j) := fun j => classesWith_finite (Q j) _
  have hJ : Nat.card J ≤ C := by
    have hle : Nat.card J ≤ Nat.card {H : Subgroup P // Nat.card H = 3} :=
      Nat.card_le_card_of_injective (fun j : J => j.val.val)
        (Subtype.val_injective.comp Subtype.val_injective)
    have h := three_subgroups_card_bound (G := P)
    omega
  have hY (j : J) : Nat.card (Y j) ≤ B :=
    hB (rep j.val).val (rep j.val).property j.property
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card (Σ j : J, Y j) := Nat.card_le_card_of_injective encode hinj
    _ = ∑ j : J, Nat.card (Y j) := Nat.card_sigma
    _ ≤ ∑ _ : J, B := Finset.sum_le_sum fun j _ => hY j
    _ = Nat.card J * B := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card]
      rfl
    _ ≤ _ := Nat.mul_le_mul_right _ hJ

/-- The Frattini reflection bound counts normalized dihedral extensions with
exactly a prescribed number of rotation-fixed elements. -/
theorem gWith_exactFixed_dihedral_rotation_le (N : Type) [Group N] [Finite N]
    {n B C F : ℕ} (hN : Nat.card N = 2 ^ n) (hF : F < 2 ^ n) [Fact (Nat.Prime 3)]
    (P : Sylow 3 (frattiniQuotientMulAut N).range)
    (hP : (Nat.card P - 1) / 2 ≤ C)
    (hB : ∀ a : MulAut N, orderOf a = 3 → Nat.card {x : N // a x = x} = F →
      Nat.card {b : MulAut N // (frattiniQuotientMulAut N b) ^ 2 = 1 ∧ b * a = a⁻¹ * b} ≤ B) :
    gWith (HasExactFixedDihedralRotation N F) (Nat.card N * 6) ≤ C * (B * F) := by
  apply gWith_exactFixed_dihedral_rotation_le_of_fiber_bound N hN hF P hP
  intro a ha hf
  exact (gWith_dihedral_fixed_rotation_frattini_le N (IsPGroup.of_card hN) a).trans
    (Nat.mul_le_mul (hB a ha hf) hf.le)

/--
info: 'Erdos1160.gWith_exactFixed_dihedral_rotation_le_of_fiber_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gWith_exactFixed_dihedral_rotation_le_of_fiber_bound

/--
info: 'Erdos1160.gWith_exactFixed_dihedral_rotation_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gWith_exactFixed_dihedral_rotation_le

end Erdos1160
