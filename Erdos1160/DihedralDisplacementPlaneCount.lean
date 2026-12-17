module

public import Erdos1160.DihedralDisplacementGluing
public import Erdos1160.DihedralRotationNormalizerCount
public import Erdos1160.TernaryDisplacementMoving
public import Erdos1160.TernaryDisplacementPlaneCount

import Erdos1160.DihedralPlaneActionConjugacy
import Erdos1160.TernaryDisplacementFixedIndex
import Erdos1160.TernaryDisplacementPlane

/-!
# Counting dihedral extensions with one moving plane

The marked rotation normalizer, the displacement group, its dihedral
action, and the gluing map determine the isomorphism class.
-/

@[expose] public section

open CategoryTheory Finset GroupExtension Subgroup

namespace Erdos1160

/-- A dihedral extension of a binary group whose rotation fixes the Frattini
subgroup pointwise and moves one plane in the Frattini quotient. -/
def HasDihedralDisplacementPlane (n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ n ∧
    ∃ S : GroupExtension N G (DihedralGroup 3), ∃ d : S.DihedralLifts,
      (∀ x ∈ frattini N, S.conjAct d.rotation x = x) ∧
      Group.rank (displacementSubgroup (S.conjAct d.rotation)) = 2

/-- A rotation moving one plane in binary Frattini coordinates gives a
witness for the one-plane family. -/
theorem HasDihedralDisplacementPlane.of_moving_finrank {n : ℕ} {N G : FiniteGrp.{0}} {V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (hN : Nat.card N = 2 ^ n) {S : GroupExtension N G (DihedralGroup 3)} (d : S.DihedralLifts)
    (hfix : ∀ x ∈ frattini N, S.conjAct d.rotation x = x)
    (e : N ⧸ frattini N ≃* Multiplicative V)
    (hm : Module.finrank (ZMod 2) (ternaryMoving (binaryMulAutLinearEquiv V
      (MulAut.congr e (frattiniQuotientMulAut N (S.conjAct d.rotation))))) = 2) :
    HasDihedralDisplacementPlane n G := by
  have ha3 : S.conjAct d.rotation ^ 3 = 1 := by
    rw [← map_pow, d.rotation_cube, map_one]
  exact ⟨N, hN, S, d, hfix,
    (displacementSubgroup_rank_card (IsPGroup.of_card hN) _ ha3 hfix e).1.trans hm⟩

private theorem card_fixed_of_displacement_rank_two {N : Type} [Group N] [Finite N] {h : ℕ}
    (hN : Nat.card N = 2 ^ (h + 2)) (a : MulAut N) (ha3 : a ^ 3 = 1)
    (hfix : ∀ x ∈ frattini N, a x = x) (hr : Group.rank (displacementSubgroup a) = 2) :
    Nat.card (a.toMonoidHom.eqLocus (MonoidHom.id N)) = 2 ^ h := by
  have hc := card_fixed_mul_two_pow_displacement_rank (IsPGroup.of_card hN) a ha3 hfix
  rw [hr, hN, pow_add] at hc
  exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos 2) hc

private def displacementPlaneModel : Bool → FiniteGrp.{0}
  | false => FiniteGrp.of (Multiplicative (Fin 2 → ZMod 2))
  | true => FiniteGrp.of (QuaternionGroup 2)

/-- Faithful-rotation actions on each displacement group are conjugate.
At each marked normalizer, it suffices to count the gluing maps for one
representative action per displacement group. -/
theorem gWith_dihedral_displacement_plane_le_of_action_conjugacy (h : ℕ) :
    gWith (HasDihedralDisplacementPlane (h + 2)) (2 ^ (h + 2) * 6) ≤
      (1 + 2 ^ h) * (2 ^ (h + 1) - 1) * g (2 ^ (h + 1)) := by
  classical
  obtain ⟨c, hc, P, χ, hP, hcover⟩ := DihedralLifts.exists_rotationNormalizer_marked_cover h
  let T (j : Fin c) := dihedralRotations ⋊[dihedralNormalizerAction (χ j)] (P j)
  let _ (j : Fin c) : Finite (T j) :=
    Finite.of_equiv (dihedralRotations × P j) SemidirectProduct.equivProd.symm
  let p (j : Fin c) : T j →* DihedralGroup 3 := dihedralNormalizerQuotient (χ j)
  have hT (j : Fin c) : Nat.card (T j) = 6 * 2 ^ h := by
    rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, (hP j).1,
      Nat.card_zpowers, DihedralGroup.orderOf_r_one, pow_succ]
    omega
  have hker (j : Fin c) : Nat.card (p j).ker = 2 ^ h := by
    have hrot (i : ZMod 3) : DihedralGroup.r i ∈ (p j).range := by
      have hi : DihedralGroup.r i ∈ dihedralRotations := by
        simpa only [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val] using
          dihedralRotations.pow_mem (mem_zpowers (DihedralGroup.r 1)) i.val
      refine ⟨⟨⟨_, hi⟩, 1⟩, ?_⟩
      change DihedralGroup.r i * (χ j 1 : DihedralGroup 3) = _
      rw [map_one, Subgroup.coe_one, mul_one]
    obtain ⟨y, hy⟩ := (hP j).2 ⟨DihedralGroup.sr 0, mem_zpowers _⟩
    have href : DihedralGroup.sr 0 ∈ (p j).range := by
      refine ⟨⟨1, y⟩, ?_⟩
      change (1 : DihedralGroup 3) * (χ j y : DihedralGroup 3) = _
      rw [hy, one_mul]
    have hsurj : Function.Surjective (p j) := MonoidHom.range_eq_top.mp (eq_top_iff.mpr (by
      rintro (i | i) _
      · exact hrot i
      · simpa only [DihedralGroup.sr_mul_r, zero_add] using (p j).range.mul_mem href (hrot i)))
    exact card_dihedral_quotient_ker (p j) hsurj (hT j)
  let A (j : Fin c) (i : Bool) := frattini (displacementPlaneModel i) →* (p j).ker
  let _ (j : Fin c) (i : Bool) : Finite (A j i) :=
    Finite.of_injective (fun f : A j i => (f : frattini (displacementPlaneModel i) → (p j).ker))
      DFunLike.coe_injective
  let faithful (i : Bool) :=
    ∃ φ : DihedralGroup 3 →* MulAut (displacementPlaneModel i),
      orderOf (φ (DihedralGroup.r 1)) = 3
  let action (i : Bool) : DihedralGroup 3 →* MulAut (displacementPlaneModel i) :=
    if hf : faithful i then hf.choose else 1
  have haction (i : Bool) (φ : DihedralGroup 3 →* MulAut (displacementPlaneModel i))
      (hφ : orderOf (φ (DihedralGroup.r 1)) = 3) :
      ∃ e : MulAut (displacementPlaneModel i), ∀ g x, e (φ g x) = action i g (e x) := by
    have hf : faithful i := ⟨φ, hφ⟩
    have horder : orderOf (action i (DihedralGroup.r 1)) = 3 := by
      rw [show action i = hf.choose by simp only [action, dite_eq_left hf]]
      exact hf.choose_spec
    cases i
    · exact dihedral_plane_actions_conjugate_binary φ (action false) hφ horder
    · exact dihedral_plane_actions_conjugate_quaternion φ (action true) hφ horder
  let I := Σ j : Fin c, Σ i : Bool, A j i
  let model (k : I) :=
    let _ : Finite (displacementPlaneModel k.2.1 ⋊[(action k.2.1).comp (p k.1)] T k.1) :=
      Finite.of_equiv (displacementPlaneModel k.2.1 × T k.1) SemidirectProduct.equivProd.symm
    cls (FiniteGrp.of (dihedralDisplacementGluing (action k.2.1) (p k.1)
      ((p k.1).ker.subtype.comp k.2.2)))
  have hmodels : classesWith (HasDihedralDisplacementPlane (h + 2)) (2 ^ (h + 2) * 6) ⊆
      Set.range model := by
    rintro _ ⟨G, ⟨_, N, hN, S, d, hfix, hr⟩, rfl⟩
    let a := S.conjAct d.rotation
    have ha3 : a ^ 3 = 1 := by
      change S.conjAct d.rotation ^ 3 = 1
      rw [← map_pow, d.rotation_cube, map_one]
    have hpgroup : IsPGroup 2 N := IsPGroup.of_card hN
    obtain ⟨j, eT, hp⟩ := hcover d (card_fixed_of_displacement_rank_two hN a ha3 hfix hr)
    have hM : ∃ i, Nonempty (d.rotationDisplacementImage ≃* displacementPlaneModel i) := by
      rcases (displacementSubgroup_rank_two_models hpgroup a ha3 hfix hr).2 with hM | hM
      · obtain ⟨e⟩ := hM
        exact ⟨false, ⟨d.displacementSubgroupEquivImage.symm.trans e⟩⟩
      · obtain ⟨e⟩ := hM
        exact ⟨true, ⟨d.displacementSubgroupEquivImage.symm.trans e⟩⟩
    obtain ⟨i, ⟨eM⟩⟩ := hM
    obtain ⟨φ, glue, hφ, ⟨v⟩⟩ :=
      d.exists_dihedralDisplacementGluing_ker_faithful hpgroup hfix eM eT (p j) hp
    have horder := (displacementSubgroup_rank_two_square hpgroup a ha3 hfix hr).1
    obtain ⟨e, hconj⟩ := haction i φ (hφ.trans horder)
    obtain ⟨glue', ⟨u⟩⟩ := exists_dihedralDisplacementGluing_equiv_of_action_conjugate (p j) glue hconj
    exact ⟨⟨j, i, glue'⟩, ((cls_eq_iff G _).2 ⟨v.trans u⟩).symm⟩
  have hA (j : Fin c) (i : Bool) : Nat.card (A j i) ≤ (if i then 2 ^ h else 1) := by
    cases i
    · have hrank : Group.rank (frattini (displacementPlaneModel false)) = 0 :=
        Nat.le_zero.mp (rank_le_of_card_two_pow _ (show
          Nat.card (frattini (displacementPlaneModel false)) = 2 ^ 0 from
            card_frattini_binary_two_coordinates))
      change Nat.card (frattini (displacementPlaneModel false) →* (p j).ker) ≤ 1
      have hglue := card_monoidHom_le_card_pow_rank (frattini (displacementPlaneModel false)) (p j).ker
      simpa only [hrank, pow_zero] using hglue
    · exact (card_frattini_gluing_homs_le (T := (p j).ker) card_frattini_quaternion_two_le).trans_eq
        (hker j)
  have hrow (j : Fin c) : Nat.card (Σ i : Bool, A j i) ≤ 1 + 2 ^ h := by
    rw [Nat.card_sigma]
    calc
      _ ≤ ∑ i : Bool, (if i then 2 ^ h else 1) := sum_le_sum fun i _ => hA j i
      _ = _ := by rw [Fintype.sum_bool]; simp [add_comm]
  have hI : Nat.card I ≤ c * (1 + 2 ^ h) := by
    rw [Nat.card_sigma]
    calc
      _ ≤ ∑ _ : Fin c, (1 + 2 ^ h) := sum_le_sum fun j _ => hrow j
      _ = _ := by simp
  calc
    _ ≤ Nat.card I := (Set.ncard_le_ncard hmodels (Set.finite_range model)).trans
      (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective)
    _ ≤ ((2 ^ (h + 1) - 1) * g (2 ^ (h + 1))) * (1 + 2 ^ h) :=
      hI.trans (Nat.mul_le_mul_right _ hc)
    _ = _ := by ac_rfl

/-- The single-action count in terms of the binary exponent of the kernel. -/
theorem gWith_dihedral_displacement_plane_le_of_action_conjugacy_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    gWith (HasDihedralDisplacementPlane n) (2 ^ n * 6) ≤
      (1 + 2 ^ (n - 2)) * (2 ^ (n - 1) - 1) * g (2 ^ (n - 1)) := by
  have h := gWith_dihedral_displacement_plane_le_of_action_conjugacy (n - 2)
  rwa [Nat.sub_add_cancel hn, show n - 2 + 1 = n - 1 by omega] at h

/-- The kernel gluing bound obtained by allowing up to 4096 actions. -/
theorem gWith_dihedral_displacement_plane_le_of_kernel_gluing (h : ℕ) :
    gWith (HasDihedralDisplacementPlane (h + 2)) (2 ^ (h + 2) * 6) ≤
      ((2 ^ (h + 1) - 1) * g (2 ^ (h + 1))) * (4096 * (1 + 2 ^ h)) := by
  calc
    _ ≤ (1 + 2 ^ h) * (2 ^ (h + 1) - 1) * g (2 ^ (h + 1)) :=
      gWith_dihedral_displacement_plane_le_of_action_conjugacy h
    _ = ((2 ^ (h + 1) - 1) * g (2 ^ (h + 1))) * (1 + 2 ^ h) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide))

/-- The kernel gluing bound in terms of the binary exponent of the kernel. -/
theorem gWith_dihedral_displacement_plane_le_of_kernel_gluing_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    gWith (HasDihedralDisplacementPlane n) (2 ^ n * 6) ≤
      ((2 ^ (n - 1) - 1) * g (2 ^ (n - 1))) * (4096 * (1 + 2 ^ (n - 2))) := by
  have h := gWith_dihedral_displacement_plane_le_of_kernel_gluing (n - 2)
  rwa [Nat.sub_add_cancel hn, show n - 2 + 1 = n - 1 by omega] at h

/-- At binary kernel order `2 ^ (h + 2)`, all one-moving-plane dihedral
extensions fit the marked-normalizer count times the action and gluing bounds. -/
theorem gWith_dihedral_displacement_plane_le (h : ℕ) :
    gWith (HasDihedralDisplacementPlane (h + 2)) (2 ^ (h + 2) * 6) ≤
      ((2 ^ (h + 1) - 1) * g (2 ^ (h + 1))) * (2 * (4096 * (2 ^ h * 6))) := by
  refine (gWith_dihedral_displacement_plane_le_of_kernel_gluing h).trans
    (Nat.mul_le_mul_left _ ?_)
  have hpos := Nat.two_pow_pos h
  omega

/-- The same bound in terms of the binary exponent of the kernel. -/
theorem gWith_dihedral_displacement_plane_le_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    gWith (HasDihedralDisplacementPlane n) (2 ^ n * 6) ≤
      ((2 ^ (n - 1) - 1) * g (2 ^ (n - 1))) * (2 * (4096 * (2 ^ (n - 2) * 6))) := by
  have h := gWith_dihedral_displacement_plane_le (n - 2)
  rwa [Nat.sub_add_cancel hn, show n - 2 + 1 = n - 1 by omega] at h

end Erdos1160

/-- info: 'Erdos1160.gWith_dihedral_displacement_plane_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_dihedral_displacement_plane_le

/-- info: 'Erdos1160.gWith_dihedral_displacement_plane_le_of_two_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_dihedral_displacement_plane_le_of_two_le

/-- info: 'Erdos1160.gWith_dihedral_displacement_plane_le_of_kernel_gluing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_dihedral_displacement_plane_le_of_kernel_gluing

/-- info: 'Erdos1160.gWith_dihedral_displacement_plane_le_of_kernel_gluing_of_two_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_dihedral_displacement_plane_le_of_kernel_gluing_of_two_le

/-- info: 'Erdos1160.gWith_dihedral_displacement_plane_le_of_action_conjugacy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_dihedral_displacement_plane_le_of_action_conjugacy

/-- info: 'Erdos1160.gWith_dihedral_displacement_plane_le_of_action_conjugacy_of_two_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_dihedral_displacement_plane_le_of_action_conjugacy_of_two_le
