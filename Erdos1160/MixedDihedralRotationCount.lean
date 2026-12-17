module

public import Erdos1160.FrattiniRotationRepresentatives
public import Erdos1160.MixedDihedralLiftChange
public import Erdos1160.DihedralRotationFiber
public import Erdos1160.PrimeSubgroupCount

@[expose] public section

open CategoryTheory GroupExtension

namespace Erdos1160

/-- A dihedral extension admitting normalized lifts with a nontrivial rotation action. -/
def HasNontrivialDihedralRotation
    (N : Type) [Group N] (E : FiniteGrp.{0}) : Prop :=
  ∃ S : GroupExtension N E (DihedralGroup 3), ∃ d : S.DihedralLifts, S.conjAct d.rotation ≠ 1

private theorem withKernel_rotation {N E : Type} [Group N] [Group E]
    {S : GroupExtension N E (DihedralGroup 3)} (d : S.DihedralLifts) (e : MulAut N) :
    (changeKernel e.symm S).conjAct (DihedralLifts.withKernel d e.symm).rotation =
      MulAut.conj e (S.conjAct d.rotation) := by
  change (changeKernel e.symm S).conjAct d.rotation = _
  rw [changeKernel_conjAct, MulEquiv.symm_symm]
  ext x
  rfl

/-- Up to a change of kernel coordinates and reversal of the quotient rotation,
a nontrivial rotation action can equal a fixed representative. -/
private theorem normalize_rotation {N E : Type} [Group N] [Group E]
    {S : GroupExtension N E (DihedralGroup 3)} (d : S.DihedralLifts) (e τ : MulAut N)
    (h : MulAut.conj e (S.conjAct d.rotation) = τ ∨
      MulAut.conj e (S.conjAct d.rotation) = τ⁻¹) :
    ∃ T : GroupExtension N E (DihedralGroup 3), ∃ d' : T.DihedralLifts,
      T.conjAct d'.rotation = τ := by
  let T := changeKernel e.symm S
  let d' := DihedralLifts.withKernel d e.symm
  rcases h with h | h
  · exact ⟨T, d', (withKernel_rotation d e).trans h⟩
  · refine ⟨DihedralLifts.reverseRotationExtension T, DihedralLifts.reverseRotation T d', ?_⟩
    rw [DihedralLifts.reverseRotation_conjAct, withKernel_rotation, h, inv_inv]

/-- Sum a uniform fiber bound over the rotation-subgroup representatives. -/
theorem gWith_nontrivial_dihedral_rotation_le_of_fiber_bound (N : Type) [Group N] [Finite N]
    {n B : ℕ} (hN : Nat.card N = 2 ^ n) [Fact (Nat.Prime 3)]
    (P : Sylow 3 (frattiniQuotientMulAut N).range)
    (hB : ∀ σ : MulAut N, orderOf σ = 3 →
      gWith (fun E => ∃ S : GroupExtension N E (DihedralGroup 3),
        ∃ d : S.DihedralLifts, S.conjAct d.rotation = σ) (Nat.card N * 6) ≤ B) :
    gWith (HasNontrivialDihedralRotation N) (Nat.card N * 6) ≤
      ((Nat.card P - 1) / 2) * B := by
  classical
  let : Finite (MulAut (N ⧸ frattini N)) := Finite.of_injective
    (fun e : MulAut (N ⧸ frattini N) => (e : N ⧸ frattini N → N ⧸ frattini N))
    DFunLike.coe_injective
  obtain ⟨I, rep, hrep⟩ := exists_frattini_rotation_representatives (IsPGroup.of_card hN) P
  let X := classesWith (HasNontrivialDihedralRotation N) (Nat.card N * 6)
  let Q (i : I) (E : FiniteGrp.{0}) :=
    ∃ S : GroupExtension N E (DihedralGroup 3), ∃ d : S.DihedralLifts,
      S.conjAct d.rotation = (rep i).val
  let Y (i : I) := classesWith (Q i) (Nat.card N * 6)
  have hcover (x : X) : ∃ i : I, x.val ∈ Y i := by
    obtain ⟨E, ⟨hE, S, d, hne⟩, hcls⟩ := x.property
    have horder : orderOf (S.conjAct d.rotation) = 3 :=
      orderOf_eq_prime (by rw [← map_pow, d.rotation_cube, map_one]) hne
    obtain ⟨i, e, he⟩ := hrep (S.conjAct d.rotation) horder
    obtain ⟨T, d', hd'⟩ := normalize_rotation d e (rep i).val he
    exact ⟨i, E, ⟨hE, T, d', hd'⟩, hcls⟩
  let encode (x : X) : Σ i : I, Y i := ⟨(hcover x).choose, x.val, (hcover x).choose_spec⟩
  have hinj : Function.Injective encode := by
    intro x y hxy
    exact Subtype.ext (congrArg (fun z : Σ i : I, Y i => z.2.val) hxy)
  let : Fintype I := Fintype.ofFinite _
  let : ∀ i : I, Finite (Y i) := fun i => classesWith_finite (Q i) _
  have hI : Nat.card I ≤ (Nat.card P - 1) / 2 := by
    have hle : Nat.card I ≤ Nat.card {H : Subgroup P // Nat.card H = 3} :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have h := three_subgroups_card_bound (G := P)
    omega
  have hY (i : I) : Nat.card (Y i) ≤ B := hB (rep i).val (rep i).property
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card (Σ i : I, Y i) := Nat.card_le_card_of_injective encode hinj
    _ = ∑ i : I, Nat.card (Y i) := Nat.card_sigma
    _ ≤ ∑ _ : I, B := Finset.sum_le_sum fun i _ => hY i
    _ = Nat.card I * B := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card]
      rfl
    _ ≤ _ := Nat.mul_le_mul_right _ hI

/-- The mixed dihedral branch for a fixed binary kernel is bounded by the
number of rotation-subgroup representatives times the per-rotation budget. -/
theorem gWith_nontrivial_dihedral_rotation_le (N : Type) [Group N] [Finite N]
    {n C : ℕ} (hN : Nat.card N = 2 ^ n) [Fact (Nat.Prime 3)]
    (P : Sylow 3 (frattiniQuotientMulAut N).range)
    (hC : ∀ σ : MulAut N, orderOf σ = 3 →
      Nat.card (Subgroup.centralizer ({σ} : Set (MulAut N))) ≤ C) :
    gWith (HasNontrivialDihedralRotation N) (Nat.card N * 6) ≤
      ((Nat.card P - 1) / 2) * (C * 2 ^ (n - 2)) := by
  apply gWith_nontrivial_dihedral_rotation_le_of_fiber_bound N hN P
  intro σ horder
  have hcube : σ ^ 3 = 1 := horder ▸ pow_orderOf_eq_one σ
  have hne : σ ≠ 1 := by
    intro e
    rw [e, orderOf_one] at horder
    omega
  exact (gWith_dihedralLifts_fixed_rotation_two_pow_le N hN σ hcube hne).trans
    (Nat.mul_le_mul_right _ (hC σ horder))

end Erdos1160

/-- info: 'Erdos1160.gWith_nontrivial_dihedral_rotation_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_nontrivial_dihedral_rotation_le
