module

public import Erdos1160.Order1280And1792NormalSylow
public import Erdos1160.Order1792DihedralStructure
public import Erdos1160.OrderOneHundredTwentyEightHighRank
public import Erdos1160.RestrictedKernelCount
public import Erdos1160.SevenOrbitGenerators
import all Erdos1160.PrimeDihedralExtensionCount

/-!
# Counting mixed Sylow groups at order 1792

The rotation action can be moved to a fixed Sylow subgroup of the
kernel automorphism group. Three generators whose rotation orbits
generate the Frattini quotient then determine every inverting action.
-/

@[expose] public section

namespace Erdos1160

open CategoryTheory GroupExtension

local instance order1792CountPrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

private theorem exists_orbit_generating_lifts {N : Type} [Group N] [Finite N]
    (f : MulAut N) (w : Fin 3 → N ⧸ frattini N)
    (hw : Subgroup.closure (Set.range (fun i : Fin 7 × Fin 3 =>
      (frattiniQuotientMulAut N f ^ (i.1 : ℕ)) (w i.2))) = ⊤) :
    ∃ u : Fin 3 → N, Subgroup.closure (Set.range (fun i : Fin 7 × Fin 3 =>
      (f ^ (i.1 : ℕ)) (u i.2))) = ⊤ := by
  classical
  let q := QuotientGroup.mk' (frattini N)
  choose u hu using fun i => QuotientGroup.mk'_surjective (frattini N) (w i)
  let v (i : Fin 7 × Fin 3) := (f ^ (i.1 : ℕ)) (u i.2)
  have hq : q ∘ v = fun i : Fin 7 × Fin 3 =>
      (frattiniQuotientMulAut N f ^ (i.1 : ℕ)) (w i.2) := by
    funext i
    change QuotientGroup.mk ((f ^ (i.1 : ℕ)) (u i.2)) = _
    rw [← frattiniQuotientMulAut_apply_mk, map_pow]
    exact congrArg (frattiniQuotientMulAut N f ^ (i.1 : ℕ)) (hu i.2)
  refine ⟨u, frattini_nongenerating ?_⟩
  change Subgroup.closure (Set.range v) ⊔ frattini N = ⊤
  rw [sup_comm, ← QuotientGroup.comap_map_mk' (frattini N), MonoidHom.map_closure,
    ← Set.range_comp, hq, hw, Subgroup.comap_top]

private theorem inverters_eq_of_orbit_generators {N : Type} [Group N] {f s t : MulAut N}
    (hs : MulAut.conj s f = f⁻¹) (ht : MulAut.conj t f = f⁻¹) (u : Fin 3 → N)
    (hu : Subgroup.closure (Set.range (fun i : Fin 7 × Fin 3 =>
      (f ^ (i.1 : ℕ)) (u i.2))) = ⊤) (h : ∀ i, s (u i) = t (u i)) : s = t := by
  have hconj (e : MulAut N) (he : MulAut.conj e f = f⁻¹) (n : ℕ) (x : N) :
      e ((f ^ n) x) = (f⁻¹ ^ n) (e x) := by
    have heq : e * f ^ n = (f⁻¹) ^ n * e := by
      rw [← mul_inv_eq_iff_eq_mul, ← MulAut.conj_apply, map_pow, he]
    exact DFunLike.congr_fun heq x
  let L := s.toMonoidHom.eqLocus t.toMonoidHom
  have hL : Subgroup.closure (Set.range (fun i : Fin 7 × Fin 3 =>
      (f ^ (i.1 : ℕ)) (u i.2))) ≤ L := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    change s ((f ^ (i.1 : ℕ)) (u i.2)) = t ((f ^ (i.1 : ℕ)) (u i.2))
    rw [hconj s hs, hconj t ht, h i.2]
  apply MulEquiv.ext
  intro x
  change x ∈ L
  exact hL (hu.symm ▸ Subgroup.mem_top x)

private theorem gWith_order1792_dihedral_fixed_kernel_le
    (N : FiniteGrp.{0}) (hN : Nat.card N = 128) :
    gWith (fun E => ¬ HasNormalPrime 7 E ∧ Nonempty (GroupExtension N E (DihedralGroup 7))) 1792
      ≤ 49 * 128 ^ 3 * 128 := by
  classical
  let : Finite (MulAut N) :=
    Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let R : Sylow 7 (MulAut N) := default
  let X := classesWith
    (fun E => ¬ HasNormalPrime 7 E ∧ Nonempty (GroupExtension N E (DihedralGroup 7))) 1792
  let U (f : MulAut N) (u : Fin 3 → N) : Prop :=
    Subgroup.closure (Set.range (fun i : Fin 7 × Fin 3 =>
      (f ^ (i.1 : ℕ)) (u i.2))) = ⊤
  let A := {f : R // ∃ u : Fin 3 → N, U (f : MulAut N) u}
  have hrep (x : X) : ∃ (E : FiniteGrp.{0}) (S : GroupExtension N E (DihedralGroup 7))
      (d : S.DihedralPrimeLifts) (a : A), (a.val : MulAut N) = S.conjAct d.rotation ∧
        cls E = x.val := by
    obtain ⟨E, ⟨_, h7, ⟨S⟩⟩, hE⟩ := x.property
    obtain ⟨T, d, hd⟩ := exists_prime_dihedral_lifts_in_sylow (p := 7) (r := 7)
      (by decide) hN S R
    let f := T.conjAct d.rotation
    let s := T.conjAct d.reflection
    obtain ⟨hτ, hστ⟩ := order1792_dihedral_frattini_action T d
      (order1792_rotation_action_ne_one T d h7) hN
    let hpg := IsPGroup.of_card (p := 2) (n := 7) hN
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
      (hN ▸ (frattini N).card_quotient_dvd_card) hsq hτ hστ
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
    Subtype.val_injective).trans (card_sylow_seven_mulAut_le_forty_nine (a := 7) hN (by decide) R)
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card (A × (Fin 3 → N) × N) := Nat.card_le_card_of_injective code hinj
    _ = Nat.card A * (128 ^ 3 * 128) := by
      rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fin, hN]
    _ ≤ 49 * 128 ^ 3 * 128 := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hA

private theorem gWith_order128_rank_at_least_six_le :
    gWith (fun N : FiniteGrp.{0} => 6 ≤ Group.rank N) 128 ≤ 257 := by
  let A := classesWith (fun N : FiniteGrp.{0} => Group.rank N = 6) 128
  let B := classesWith (fun N : FiniteGrp.{0} => Group.rank N = 7) 128
  have hcov : classesWith (fun N : FiniteGrp.{0} => 6 ≤ Group.rank N) 128 ⊆ A ∪ B := by
    rintro _ ⟨N, ⟨hN, hr⟩, rfl⟩
    have hr' := rank_le_of_card_two_pow N (a := 7) hN
    have hc : Group.rank N = 6 ∨ Group.rank N = 7 := by omega
    rcases hc with h | h
    · exact Or.inl ⟨N, ⟨hN, h⟩, rfl⟩
    · exact Or.inr ⟨N, ⟨hN, h⟩, rfl⟩
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcov
      ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le A B
    _ ≤ _ := Nat.add_le_add g_one_hundred_twenty_eight_rank_six_le
      g_one_hundred_twenty_eight_rank_seven_le_one

/-- The isomorphism classes at order 1792 for which neither Sylow subgroup
is normal are bounded using the order-128 kernels of ranks six and seven. -/
theorem gWith_order1792_mixed_le :
    gWith (fun E => ¬ HasNormalSylowTwo E ∧ ¬ HasNormalPrime 7 E) 1792 ≤ 3380407697408 := by
  let P (N E : FiniteGrp.{0}) := ¬ HasNormalPrime 7 E ∧
    Nonempty (GroupExtension N E (DihedralGroup 7))
  let Q (N : FiniteGrp.{0}) := 6 ≤ Group.rank N
  have hcov : classesWith (fun E => ¬ HasNormalSylowTwo E ∧ ¬ HasNormalPrime 7 E) 1792 ⊆
      classesWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 128 ∧ Q N ∧ P N E) 1792 := by
    rintro _ ⟨E, ⟨hE, h2, h7⟩, rfl⟩
    obtain ⟨N, hN, hr, hS⟩ := order1792_mixed_dihedral_extension E hE h2 h7
    exact ⟨E, ⟨hE, N, hN, hr, h7, hS⟩, rfl⟩
  calc
    _ ≤ _ := Set.ncard_le_ncard hcov (classesWith_finite _ _)
    _ ≤ gWith Q 128 * (49 * 128 ^ 3 * 128) := by
      apply gWith_by_restricted_kernel_le Q P
      · rintro N N' E e ⟨h7, ⟨S⟩⟩
        exact ⟨h7, ⟨changeKernel e S⟩⟩
      · intro N hN _
        exact gWith_order1792_dihedral_fixed_kernel_le N hN
    _ ≤ _ := Nat.mul_le_mul_right _ gWith_order128_rank_at_least_six_le

/-- The order-1792 count is bounded by the order-256 contribution from
the two normal Sylow cases and a constant for the mixed case. -/
theorem order1792_le :
    g 1792 ≤ 265 * g 256 + 3380407697408 := by
  let A := classesWith (HasNormalPrime 7) 1792
  let B := classesWith HasNormalSylowTwo 1792
  let C := classesWith (fun E => ¬ HasNormalSylowTwo E ∧ ¬ HasNormalPrime 7 E) 1792
  have hcover : cls '' {E : FiniteGrp.{0} | Nat.card E = 1792} ⊆ A ∪ (B ∪ C) := by
    rintro _ ⟨E, hE, rfl⟩
    by_cases h7 : HasNormalPrime 7 E
    · exact Or.inl ⟨E, ⟨hE, h7⟩, rfl⟩
    by_cases h2 : HasNormalSylowTwo E
    · exact Or.inr (Or.inl ⟨E, ⟨hE, h2⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨E, ⟨hE, h2, h7⟩, rfl⟩)
  have hA : A.ncard ≤ 256 * g 256 := normal_prime_classes_le 7 256 (by decide)
  have hB : B.ncard ≤ 9 * g 256 := normal_sylow_two_1792_le
  have hC : C.ncard ≤ 3380407697408 := gWith_order1792_mixed_le
  calc
    _ ≤ (A ∪ (B ∪ C)).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite _ _).union ((classesWith_finite _ _).union (classesWith_finite _ _)))
    _ ≤ A.ncard + (B.ncard + C.ncard) := (Set.ncard_union_le _ _).trans
      (Nat.add_le_add_left (Set.ncard_union_le _ _) _)
    _ ≤ 256 * g 256 + (9 * g 256 + 3380407697408) := Nat.add_le_add hA (Nat.add_le_add hB hC)
    _ = _ := by omega

/-- The group count at order 1792 is at most two to the power forty-five
if the group count at order 256 is at most two to the power thirty-six. -/
theorem order1792_le_two_pow45_of_order256_le
    (h256 : g 256 ≤ 2 ^ 36) : g 1792 ≤ 2 ^ 45 := by
  calc
    _ ≤ 265 * g 256 + 3380407697408 := order1792_le
    _ ≤ 265 * 2 ^ 36 + 3380407697408 := Nat.add_le_add_right (Nat.mul_le_mul_left _ h256) _
    _ ≤ _ := by decide

end Erdos1160

/-- info: 'Erdos1160.gWith_order1792_mixed_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1792_mixed_le

/-- info: 'Erdos1160.order1792_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1792_le

/-- info: 'Erdos1160.order1792_le_two_pow45_of_order256_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1792_le_two_pow45_of_order256_le
