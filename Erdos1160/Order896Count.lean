module

public import Erdos1160.Order640And896NormalSylow

import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.Order1792DihedralCount
import Erdos1160.OrderOneHundredNinetyTwoRankBudget
import all Erdos1160.PrimeDihedralExtensionCount

/-!
# The group count at order 896

Both nonnormal Sylow subgroups give a dihedral quotient of order
fourteen. Its kernel has order 64 and rank six. The normalized
rotation action and the images of three orbit generators count
the lifts of a reflection.
-/

@[expose] public section

namespace Erdos1160

open CategoryTheory GroupExtension

local instance order896CountPrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- The kernel of a mixed extension of order 896 has order 64 and a
nontrivial Frattini rotation action inverted by the reflection action. -/
private theorem order896_dihedral_frattini_action {N E : Type} [Group N] [Finite N]
    [Group E] [Finite E] (S : GroupExtension N E (DihedralGroup 7))
    (d : S.DihedralPrimeLifts) (hne : S.conjAct d.rotation ≠ 1) (hN : Nat.card N = 64) :
    orderOf (frattiniQuotientMulAut N (S.conjAct d.rotation)) = 7 ∧
      MulAut.conj (frattiniQuotientMulAut N (S.conjAct d.reflection))
        (frattiniQuotientMulAut N (S.conjAct d.rotation)) =
          (frattiniQuotientMulAut N (S.conjAct d.rotation))⁻¹ := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let f := (frattiniQuotientMulAut N).comp S.conjAct
  have hrot : orderOf (S.conjAct d.rotation) = 7 := orderOf_eq_prime
    (by rw [← map_pow, d.rotation_power, map_one]) hne
  have hfne : f d.rotation ≠ 1 := by
    intro he
    let R := (frattiniQuotientMulAut N).ker
    let r : R := ⟨S.conjAct d.rotation, he⟩
    have hr : orderOf r = 7 := (Subgroup.orderOf_coe r).symm.trans hrot
    obtain ⟨a, ha⟩ := (isPGroup_ker_frattiniQuotientMulAut N
      (IsPGroup.of_card (p := 2) (n := 6) hN)).exists_card_eq
    have hdiv : 7 ∣ 2 ^ a := hr ▸ ha ▸ orderOf_dvd_natCard r
    exact (by decide : ¬ 7 ∣ 2) (Nat.prime_seven.dvd_of_dvd_pow hdiv)
  change orderOf (f d.rotation) = 7 ∧ MulAut.conj (f d.reflection) (f d.rotation) = (f d.rotation)⁻¹
  refine ⟨orderOf_eq_prime (by rw [← map_pow, d.rotation_power, map_one]) hfne, ?_⟩
  rw [MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul, d.conjugation, map_inv]

/-- Inverting the rotation in a nontrivial dihedral action at order 896
requires a kernel with generator rank at least six. -/
private theorem order896_dihedral_kernel_rank_ge_six {N E : Type} [Group N] [Finite N]
    [Group E] [Finite E] (S : GroupExtension N E (DihedralGroup 7))
    (d : S.DihedralPrimeLifts) (hne : S.conjAct d.rotation ≠ 1) (hN : Nat.card N = 64) :
    6 ≤ Group.rank N := by
  obtain ⟨hrot, hinv⟩ := order896_dihedral_frattini_action S d hne hN
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let hpg := IsPGroup.of_card (p := 2) (n := 6) hN
  obtain ⟨c⟩ := frattini_binary_coordinates hpg
  let V := N ⧸ frattini N
  let : IsMulCommutative V := ⟨⟨fun x y => c.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
  by_contra! hr
  have hdiv : Nat.card V ∣ 32 := by
    change Nat.card (N ⧸ frattini N) ∣ 2 ^ 5
    rw [card_frattini_quotient_two_pow_rank hpg]
    exact pow_dvd_pow 2 (by omega)
  exact no_seven_inversion_on_small_two_of_dvd_thirty_two hdiv hrot hinv

/-- When neither Sylow subgroup is normal, an order-896 group has a
dihedral quotient with a kernel of order 64 and generator rank at least six. -/
private theorem order896_mixed_dihedral_extension (E : FiniteGrp.{0})
    (hE : Nat.card E = 896) (h2 : ¬ HasNormalSylowTwo E) (h7 : ¬ HasNormalPrime 7 E) :
    ∃ N : FiniteGrp.{0}, Nat.card N = 64 ∧ 6 ≤ Group.rank N ∧
      Nonempty (GroupExtension N E (DihedralGroup 7)) := by
  obtain ⟨N, hN, ⟨S⟩⟩ := extensionOfKernelOrder_dihedral_of_prime_three_mod_four_of_nonnormal_two
    (p := 7) (a := 7) E hE (by decide) h2
  obtain ⟨r, s, hr, hs, hp, hc⟩ := prime_dihedral_lifts (p := 7) (a := 7) (by decide)
    S.rightHom S.rightHom_surjective hE
  let d : S.DihedralPrimeLifts := ⟨r, s, hr, hs, hp, hc⟩
  have hrank := order896_dihedral_kernel_rank_ge_six S d (order1792_rotation_action_ne_one S d h7) hN
  exact ⟨N, hN, hrank, ⟨S⟩⟩


private theorem gWith_order896_dihedral_fixed_kernel_le
    (N : FiniteGrp.{0}) (hN : Nat.card N = 64) :
    gWith (fun E => ¬ HasNormalPrime 7 E ∧ Nonempty (GroupExtension N E (DihedralGroup 7))) 896
      ≤ 49 * 64 ^ 3 * 64 := by
  classical
  let : Finite (MulAut N) :=
    Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let R : Sylow 7 (MulAut N) := default
  let X := classesWith
    (fun E => ¬ HasNormalPrime 7 E ∧ Nonempty (GroupExtension N E (DihedralGroup 7))) 896
  let U (f : MulAut N) (u : Fin 3 → N) : Prop :=
    Subgroup.closure (Set.range (fun i : Fin 7 × Fin 3 =>
      (f ^ (i.1 : ℕ)) (u i.2))) = ⊤
  let A := {f : R // ∃ u : Fin 3 → N, U (f : MulAut N) u}
  have hrep (x : X) : ∃ (E : FiniteGrp.{0}) (S : GroupExtension N E (DihedralGroup 7))
      (d : S.DihedralPrimeLifts) (a : A), (a.val : MulAut N) = S.conjAct d.rotation ∧
        cls E = x.val := by
    obtain ⟨E, ⟨_, h7, ⟨S⟩⟩, hE⟩ := x.property
    obtain ⟨T, d, hd⟩ := exists_prime_dihedral_lifts_in_sylow (p := 7) (r := 6)
      (by decide) hN S R
    let f := T.conjAct d.rotation
    let s := T.conjAct d.reflection
    obtain ⟨hτ, hστ⟩ := order896_dihedral_frattini_action T d
      (order1792_rotation_action_ne_one T d h7) hN
    let hpg := IsPGroup.of_card (p := 2) (n := 6) hN
    obtain ⟨c⟩ := frattini_binary_coordinates hpg
    let V := N ⧸ frattini N
    let : IsMulCommutative V := ⟨⟨fun z v => c.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
    have hsq (x : V) : x ^ 2 = 1 := by
      apply c.injective
      rw [map_pow, map_one]
      apply Multiplicative.toAdd.injective
      funext i
      change ((2 : ℕ) • Multiplicative.toAdd (c x)) i = 0
      rw [two_nsmul]
      exact CharTwo.add_self_eq_zero _
    obtain ⟨_, w, hw⟩ := seven_orbit_generators_of_inversion
      ((show Nat.card V ∣ 64 from hN ▸ (frattini N).card_quotient_dvd_card).trans
        (by decide : 64 ∣ 128)) hsq hτ hστ
    exact ⟨E, T, d, ⟨⟨f, hd⟩, exists_orbit_generating_lifts f w hw⟩, rfl, hE⟩
  choose E S d a ha using hrep
  let u (v : A) := v.property.choose
  let code (x : X) : A × (Fin 3 → N) × N :=
    (a x, fun i => (S x).conjAct (d x).reflection (u (a x) i), (d x).square)
  have hinj : Function.Injective code := by
    intro x y he
    have ha' : a x = a y := congrArg Prod.fst he
    have hr : (S x).conjAct (d x).rotation = (S y).conjAct (d y).rotation := by
      rw [← (ha x).1, ← (ha y).1, ha']
    have hs (z : X) :
        MulAut.conj ((S z).conjAct (d z).reflection) ((S z).conjAct (d z).rotation) =
          ((S z).conjAct (d z).rotation)⁻¹ := by
      rw [MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul, (d z).conjugation, map_inv]
    have hσ : (S x).conjAct (d x).reflection = (S y).conjAct (d y).reflection := by
      have hgen : U ((a x).val : MulAut N) (u (a x)) := (a x).property.choose_spec
      have hxy := congrArg (fun v : A × (Fin 3 → N) × N => v.2.1) he
      change (fun i => (S x).conjAct (d x).reflection (u (a x) i)) =
        (fun i => (S y).conjAct (d y).reflection (u (a y) i)) at hxy
      rw [← ha'] at hxy
      apply inverters_eq_of_orbit_generators (hs x) (hr.symm ▸ hs y) (u (a x))
      · rwa [← (ha x).1]
      · exact congrFun hxy
    have h := (d x).mulEquiv_of_same_data (d y) hr hσ (congrArg (fun v => v.2.2) he)
    exact Subtype.ext ((ha x).2.symm.trans (((cls_eq_iff _ _).2 h).trans (ha y).2))
  have hA : Nat.card A ≤ 49 := (Nat.card_le_card_of_injective Subtype.val
    Subtype.val_injective).trans (card_sylow_seven_mulAut_le_forty_nine (a := 6) hN (by decide) R)
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card (A × (Fin 3 → N) × N) := Nat.card_le_card_of_injective code hinj
    _ = Nat.card A * (64 ^ 3 * 64) := by
      rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fin, hN]
    _ ≤ 49 * 64 ^ 3 * 64 := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hA

/-- The mixed Sylow family at order 896 has at most 822,083,584 classes. -/
theorem gWith_order896_mixed_le :
    gWith (fun E => ¬ HasNormalSylowTwo E ∧ ¬ HasNormalPrime 7 E) 896 ≤ 822083584 := by
  let Q (N : FiniteGrp.{0}) := Group.rank N = 6
  let P (N E : FiniteGrp.{0}) := ¬ HasNormalPrime 7 E ∧ Nonempty (GroupExtension N E (DihedralGroup 7))
  have hcov := Higman.gWith_le_of_order_cover
    (P := fun E => ¬ HasNormalSylowTwo E ∧ ¬ HasNormalPrime 7 E)
    (Q := fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 64 ∧ Q N ∧ P N E)
    (n := 896) (by
      rintro E hE ⟨h2, h7⟩
      obtain ⟨N, hN, hr, hS⟩ := order896_mixed_dihedral_extension E hE h2 h7
      exact ⟨N, hN, le_antisymm (rank_le_of_card_two_pow N (a := 6) hN) hr, h7, hS⟩)
  calc
    _ ≤ _ := hcov
    _ ≤ gWith Q 64 * (49 * 64 ^ 3 * 64) := by
      apply gWith_by_restricted_kernel_le Q P
      · rintro N N' E e ⟨h7, ⟨S⟩⟩
        exact ⟨h7, ⟨changeKernel e S⟩⟩
      · intro N hN _
        exact gWith_order896_dihedral_fixed_kernel_le N hN
    _ ≤ _ := (Nat.mul_le_mul_right _ order_sixty_four_rank_six_le_one).trans_eq (by decide)

/-- There are at most 826,518,130 isomorphism classes of groups of order 896. -/
theorem order896_le : g 896 ≤ 826518130 := by
  let Q (i : Fin 3) (E : FiniteGrp.{0}) :=
    (![HasNormalPrime 7 E, HasNormalSylowTwo E,
      ¬ HasNormalSylowTwo E ∧ ¬ HasNormalPrime 7 E] : Fin 3 → Prop) i
  have h := Higman.gWith_le_sum_of_order_cover (P := fun _ => True) Q
    (n := 896) (fun E _ _ => by
      by_cases h7 : HasNormalPrime 7 E
      · exact ⟨0, h7⟩
      by_cases h2 : HasNormalSylowTwo E
      · exact ⟨1, h2⟩
      exact ⟨2, h2, h7⟩)
  rw [Fin.sum_univ_three] at h
  have hsum := Nat.add_le_add gWith_order896_normal_seven_le
    (Nat.add_le_add gWith_order896_normal_two_le gWith_order896_mixed_le)
  change gWith (fun _ => True) 896 ≤ gWith (HasNormalPrime 7) 896 + gWith HasNormalSylowTwo 896 +
      gWith (fun E => ¬ HasNormalSylowTwo E ∧ ¬ HasNormalPrime 7 E) 896 at h
  have hcover : g 896 ≤ gWith (HasNormalPrime 7) 896 + gWith HasNormalSylowTwo 896 +
      gWith (fun E => ¬ HasNormalSylowTwo E ∧ ¬ HasNormalPrime 7 E) 896 := by
    simpa only [g, gWith, and_true] using h
  exact hcover.trans (by omega)

end Erdos1160

/-- info: 'Erdos1160.order896_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order896_le
