module

public import Erdos1160.DihedralRotatingReflectionCount
public import Erdos1160.MixedDihedralRotationCount
import all Erdos1160.MixedDihedralRotationCount

/-!
# Counting dihedral lifts with a bound on rotation-fixed elements

Normalize the rotation up to conjugation and inversion, then count the
possible reflection actions and squares in each resulting family.
-/

@[expose] public section

open CategoryTheory GroupExtension

namespace Erdos1160

/-- A normalized dihedral lift whose rotation fixes at most `F` elements of the kernel. -/
def HasAtMostFixedDihedralRotation (N : Type) [Group N] (F : ℕ) (E : FiniteGrp.{0}) : Prop :=
  ∃ S : GroupExtension N E (DihedralGroup 3), ∃ d : S.DihedralLifts,
    Nat.card {x : N // S.conjAct d.rotation x = x} ≤ F

/-- A bound on rotation fixed points is invariant under reidentification of the kernel. -/
theorem hasAtMostFixedDihedralRotation_changeKernel (N N' E : FiniteGrp.{0}) {F : ℕ}
    (e : N' ≃* N) (h : HasAtMostFixedDihedralRotation N F E) :
    HasAtMostFixedDihedralRotation N' F E := by
  obtain ⟨S, d, hd⟩ := h
  refine ⟨changeKernel e S, DihedralLifts.withKernel d e, ?_⟩
  change Nat.card {x : N' // (changeKernel e S).conjAct d.rotation x = x} ≤ F
  rw [changeKernel_conjAct]
  refine (Nat.card_congr (e.toEquiv.subtypeEquiv ?_)).trans_le hd
  intro x
  change e.symm (S.conjAct d.rotation (e x)) = x ↔ S.conjAct d.rotation (e x) = e x
  exact MulEquiv.symm_apply_eq e

private theorem card_fixed_conj {N : Type*} [Group N] (e a : MulAut N) :
    Nat.card {x : N // MulAut.conj e a x = x} = Nat.card {x : N // a x = x} := by
  symm
  apply Nat.card_congr (e.toEquiv.subtypeEquiv ?_)
  intro x
  change a x = x ↔ MulAut.conj e a (e x) = e x
  simp only [MulAut.conj_apply, MulAut.mul_apply, MulAut.inv_apply, e.symm_apply_apply,
    e.injective.eq_iff]

private theorem card_fixed_inv {N : Type*} [Group N] (a : MulAut N) :
    Nat.card {x : N // a⁻¹ x = x} = Nat.card {x : N // a x = x} := by
  apply Nat.card_congr (Equiv.subtypeEquivRight ?_)
  intro x
  change a.symm x = x ↔ a x = x
  rw [MulEquiv.symm_apply_eq]
  exact eq_comm

private theorem mul_gWith_dihedral_rotation_le_of_fixed_count (N : Type) [Group N] [Finite N]
    {n L B C F : ℕ} (hN : Nat.card N = 2 ^ n) (hF : F < 2 ^ n) {R : ℕ → Prop}
    (hR : ∀ t, R t → t ≤ F) [Fact (Nat.Prime 3)]
    (P : Sylow 3 (frattiniQuotientMulAut N).range)
    (hP : (Nat.card P - 1) / 2 ≤ C)
    (hB : ∀ a : MulAut N, orderOf a = 3 → R (Nat.card {x : N // a x = x}) →
      L * gWith (fun E => ∃ S : GroupExtension N E (DihedralGroup 3),
        ∃ d : S.DihedralLifts, S.conjAct d.rotation = a) (Nat.card N * 6) ≤ B) :
    L * gWith (fun E => ∃ S : GroupExtension N E (DihedralGroup 3), ∃ d : S.DihedralLifts,
      R (Nat.card {x : N // S.conjAct d.rotation x = x})) (Nat.card N * 6) ≤ C * B := by
  classical
  let hpg := IsPGroup.of_card hN
  let : Finite (MulAut (N ⧸ frattini N)) := Finite.of_injective
    (fun e : MulAut (N ⧸ frattini N) => (e : N ⧸ frattini N → N ⧸ frattini N)) DFunLike.coe_injective
  obtain ⟨I, rep, hrep⟩ := exists_frattini_rotation_representatives hpg P
  let J := {i : I // R (Nat.card {x : N // (rep i).val x = x})}
  let X := classesWith (fun E =>
    ∃ S : GroupExtension N E (DihedralGroup 3), ∃ d : S.DihedralLifts,
      R (Nat.card {x : N // S.conjAct d.rotation x = x})) (Nat.card N * 6)
  let Q (i : J) (E : FiniteGrp.{0}) :=
    ∃ S : GroupExtension N E (DihedralGroup 3), ∃ d : S.DihedralLifts,
      S.conjAct d.rotation = (rep i.val).val
  let Y (i : J) := classesWith (Q i) (Nat.card N * 6)
  have hcover (x : X) : ∃ i : J, x.val ∈ Y i := by
    obtain ⟨E, ⟨hE, S, d, hfix⟩, hcls⟩ := x.property
    let a := S.conjAct d.rotation
    have hne : a ≠ 1 := by
      intro he
      have hle := hR _ hfix
      change Nat.card {x : N // a x = x} ≤ F at hle
      simp [he, hN] at hle
      exact (not_le_of_gt hF) hle
    have ha : orderOf a = 3 := orderOf_eq_prime (by
      change S.conjAct d.rotation ^ 3 = 1
      rw [← map_pow, d.rotation_cube, map_one]) hne
    obtain ⟨i, e, he⟩ := hrep a ha
    have hi : R (Nat.card {x : N // (rep i).val x = x}) := by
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
  have hY (j : J) : L * Nat.card (Y j) ≤ B :=
    hB (rep j.val).val (rep j.val).property j.property
  calc
    _ = L * Nat.card X := rfl
    _ ≤ L * Nat.card (Σ j : J, Y j) := Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective encode hinj)
    _ = L * ∑ j : J, Nat.card (Y j) := by rw [Nat.card_sigma]
    _ = ∑ j : J, L * Nat.card (Y j) := by rw [Finset.mul_sum]
    _ ≤ ∑ _ : J, B := Finset.sum_le_sum fun j _ => hY j
    _ = Nat.card J * B := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card]
      rfl
    _ ≤ _ := Nat.mul_le_mul_right _ hJ

/-- Count dihedral extensions whose rotation fixed-point count satisfies `R`. -/
theorem gWith_dihedral_rotation_le_of_fixed_count (N : Type) [Group N] [Finite N]
    {n B C F : ℕ} (hN : Nat.card N = 2 ^ n) (hF : F < 2 ^ n) {R : ℕ → Prop}
    (hR : ∀ t, R t → t ≤ F) [Fact (Nat.Prime 3)]
    (P : Sylow 3 (frattiniQuotientMulAut N).range)
    (hP : (Nat.card P - 1) / 2 ≤ C)
    (hB : ∀ a : MulAut N, orderOf a = 3 → R (Nat.card {x : N // a x = x}) →
      Nat.card {b : MulAut N // (frattiniQuotientMulAut N b) ^ 2 = 1 ∧ b * a = a⁻¹ * b} ≤ B) :
    gWith (fun E => ∃ S : GroupExtension N E (DihedralGroup 3), ∃ d : S.DihedralLifts,
      R (Nat.card {x : N // S.conjAct d.rotation x = x})) (Nat.card N * 6) ≤ C * (B * F) := by
  have hp := IsPGroup.of_card hN
  have h := mul_gWith_dihedral_rotation_le_of_fixed_count (L := 1) (B := B * F) N hN hF hR P hP
    (fun a ha hr => by
      rw [one_mul]
      exact (gWith_dihedral_fixed_rotation_frattini_le N hp a).trans
        (Nat.mul_le_mul (hB a ha hr) (hR _ hr)))
  simpa only [one_mul] using h

/-- The selected rotation representatives and the Frattini reflection bound
count normalized dihedral extensions with at most `F` rotation-fixed points. -/
theorem gWith_atMostFixed_dihedral_rotation_le (N : Type) [Group N] [Finite N]
    {n B C F : ℕ} (hN : Nat.card N = 2 ^ n) (hF : F < 2 ^ n) [Fact (Nat.Prime 3)]
    (P : Sylow 3 (frattiniQuotientMulAut N).range)
    (hP : (Nat.card P - 1) / 2 ≤ C)
    (hB : ∀ a : MulAut N, orderOf a = 3 → Nat.card {x : N // a x = x} ≤ F →
      Nat.card {b : MulAut N // (frattiniQuotientMulAut N b) ^ 2 = 1 ∧ b * a = a⁻¹ * b} ≤ B) :
    gWith (HasAtMostFixedDihedralRotation N F) (Nat.card N * 6) ≤ C * (B * F) :=
  gWith_dihedral_rotation_le_of_fixed_count N hN hF (R := (· ≤ F)) (fun _ h => h) P hP hB

/-- Three distinct reflected generators allow the joint count of
inverters and fixed kernel elements to be divided by three. -/
theorem three_mul_gWith_atMostFixed_dihedral_rotation_le (N : Type) [Group N] [Finite N]
    {n B C F : ℕ} (hN : Nat.card N = 2 ^ n) (hF : F < 2 ^ n) [Fact (Nat.Prime 3)]
    (P : Sylow 3 (frattiniQuotientMulAut N).range)
    (hP : (Nat.card P - 1) / 2 ≤ C)
    (hB : ∀ a : MulAut N, orderOf a = 3 → Nat.card {x : N // a x = x} ≤ F →
      Nat.card {b : MulAut N // (frattiniQuotientMulAut N b) ^ 2 = 1 ∧ b * a = a⁻¹ * b} *
        Nat.card {x : N // a x = x} ≤ B) :
    3 * gWith (HasAtMostFixedDihedralRotation N F) (Nat.card N * 6) ≤ C * B :=
  mul_gWith_dihedral_rotation_le_of_fixed_count N hN hF (R := (· ≤ F)) (fun _ h => h) P hP
    (fun a ha h => (three_mul_gWith_dihedral_fixed_rotation_frattini_le N (IsPGroup.of_card hN) a ha).trans
      (hB a ha h))

/-- info: 'Erdos1160.three_mul_gWith_atMostFixed_dihedral_rotation_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms three_mul_gWith_atMostFixed_dihedral_rotation_le

/--
info: 'Erdos1160.gWith_atMostFixed_dihedral_rotation_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gWith_atMostFixed_dihedral_rotation_le

end Erdos1160
