module

public import Erdos1160.Classes
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Sylow
import all Erdos1160.OrderFourHundredThirtyTwoNineActions
import Erdos1160.TernaryPlaneSylowTwo
import Mathlib.GroupTheory.IndexNormal
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Binary actions on the ternary plane at order 864

A cyclic subgroup of index at most two in the target makes each action
determined by a character on a subgroup and at most one extra image.
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

local instance order864PlaneFiniteMonoidHom {G H : Type*} [Group G] [Group H]
    [Finite G] [Finite H] : Finite (G →* H) :=
  Finite.of_injective (fun f : G →* H => (f : G → H)) DFunLike.coe_injective

private theorem order_of_three_unit_seventeen :
    orderOf (ZMod.unitOfCoprime (n := 17) 3 (by decide)) = 16 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let x := ZMod.unitOfCoprime (n := 17) 3 (by decide)
  change orderOf x = 16
  refine orderOf_eq_prime_pow (p := 2) (n := 3) ?_ ?_
  · intro hx
    have h : (3 : ZMod 17) ^ 8 = 1 := congrArg Units.val hx
    exact (by decide : (3 : ZMod 17) ^ 8 ≠ 1) h
  · exact Units.ext (by decide : (3 : ZMod 17) ^ 16 = 1)

private theorem card_hom_into_cyclic_dvd_sixteen {G A : Type*}
    [Group G] [Finite G] [Group A] [Finite A] [IsCyclic A]
    (hA : Nat.card A ∣ 16) : Nat.card (G →* A) ≤ Nat.card G := by
  classical
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let u := ZMod.unitOfCoprime (n := 17) 3 (by decide)
  have hu : orderOf u = 16 := order_of_three_unit_seventeen
  let C := Subgroup.zpowers (u ^ (orderOf u / Nat.card A))
  have hC : Nat.card C = Nat.card A := by
    rw [show C = Subgroup.zpowers (u ^ (orderOf u / Nat.card A)) from rfl, Nat.card_zpowers]
    exact orderOf_pow_orderOf_div (by rw [hu]; decide) (hu.symm ▸ hA)
  let e : A ≃* C := mulEquivOfCyclicCardEq hC.symm
  let v : A →* ZMod 17 := (Units.coeHom (ZMod 17)).comp (C.subtype.comp e.toMonoidHom)
  have hv : Function.Injective v := Units.val_injective.comp (C.subtype_injective.comp e.injective)
  let encode (f : G →* A) : G →* ZMod 17 := v.comp f
  have hi : Function.Injective encode := fun _ _ h =>
    MonoidHom.ext fun x => hv (DFunLike.congr_fun h x)
  let : Finite (G →* A) := Finite.of_injective
    (fun f : G →* A => (encode f : G → ZMod 17)) (DFunLike.coe_injective.comp hi)
  let : Fintype (G →* A) := Fintype.ofFinite _
  let : Fintype G := Fintype.ofFinite _
  have hli := (linearIndependent_monoidHom G (ZMod 17)).comp encode hi
  simpa only [Nat.card_eq_fintype_card, Module.finrank_fintype_fun_eq_card] using
    LinearIndependent.fintype_card_le_finrank hli

private theorem card_hom_le_of_cyclic_index_le_two {P T : Type*}
    [Group P] [Finite P] [Group T] [Finite T] (hP : Nat.card P = 32)
    (hT : Nat.card T = 16) (A : Subgroup T) [IsCyclic A] (hI : A.index ≤ 2) :
    Nat.card (P →* T) ≤ 4096 := by
  classical
  by_cases htop : A = ⊤
  · let e : T ≃* A := (Subgroup.topEquiv : (⊤ : Subgroup T) ≃* T).symm.trans
      (MulEquiv.subgroupCongr htop).symm
    let : IsCyclic T := e.isCyclic.mpr inferInstance
    exact (card_hom_into_cyclic_dvd_sixteen (A := T) (hT ▸ dvd_rfl)).trans
      (by rw [hP]; decide)
  have hIndex : A.index = 2 := by
    have h₀ := A.index_ne_zero_of_finite
    have h₁ := mt Subgroup.index_eq_one.mp htop
    omega
  let : A.Normal := A.normal_of_index_eq_two hIndex
  have hA : Nat.card A = 8 := by
    have h := A.index_mul_card
    rw [hIndex, hT] at h
    omega
  let π := QuotientGroup.mk' A
  have hQ : Nat.card (T ⧸ A) = 2 := A.index_eq_card.symm.trans hIndex
  let : IsCyclic (T ⧸ A) := isCyclic_of_prime_card (p := 2) hQ
  let : Fact (Nat.Prime (Nat.card (T ⧸ A))) := ⟨hQ.symm ▸ Nat.prime_two⟩
  let project (f : P →* T) : P →* T ⧸ A := π.comp f
  let Fiber (χ : P →* T ⧸ A) := {f // project f = χ}
  have hFiber (χ : P →* T ⧸ A) : Nat.card (Fiber χ) ≤ 128 := by
    have hmaps (f : Fiber χ) (x : P) : π (f.val x) = χ x :=
      DFunLike.congr_fun f.property x
    have hmem (f : Fiber χ) (x : χ.ker) : f.val x ∈ A :=
      (QuotientGroup.eq_one_iff _).mp ((hmaps f x).trans x.property)
    let restrict (f : Fiber χ) : χ.ker →* A :=
      (f.val.comp χ.ker.subtype).codRestrict A (hmem f)
    by_cases hχ : χ = 1
    · let encode (f : Fiber χ) : P →* A :=
        f.val.codRestrict A fun x => (QuotientGroup.eq_one_iff _).mp
          ((hmaps f x).trans (DFunLike.congr_fun hχ x))
      have hi : Function.Injective encode := fun f g h =>
        Subtype.ext (MonoidHom.ext fun x => congrArg Subtype.val (DFunLike.congr_fun h x))
      exact ((Nat.card_le_card_of_injective encode hi).trans
        (card_hom_into_cyclic_dvd_sixteen (G := P) (hA ▸ (by decide : 8 ∣ 16)))).trans
        (by rw [hP]; decide)
    have hrange := χ.range.eq_bot_or_eq_top_of_prime_card.resolve_left
      (fun h => hχ (MonoidHom.range_eq_bot_iff.mp h))
    have hsurj := MonoidHom.range_eq_top.mp hrange
    have hiχ : χ.ker.index = 2 := by
      rw [Subgroup.index_ker, hrange, Subgroup.card_top, hQ]
    have hK : Nat.card χ.ker = 16 := by
      have h := Subgroup.card_ker_mul_card_of_surjective hsurj
      rw [hQ, hP] at h
      omega
    obtain ⟨x, hx⟩ := χ.ker.index_dvd_two_iff.mp (hiχ ▸ dvd_rfl)
    let D := {y : T // π y = χ x}
    let encode (f : Fiber χ) : (χ.ker →* A) × D :=
      (restrict f, ⟨f.val x, hmaps f x⟩)
    have hi : Function.Injective encode := by
      intro f g h
      apply Subtype.ext
      apply MonoidHom.ext
      intro p
      have hxEq : f.val x = g.val x := congrArg (fun t => t.2.val) h
      have hOn (t : P) (ht : t ∈ χ.ker) : f.val t = g.val t :=
        congrArg Subtype.val (DFunLike.congr_fun (congrArg Prod.fst h) (⟨t, ht⟩ : χ.ker))
      rcases hx p with hpx | hp
      · calc
          f.val p = f.val (p * x) * (f.val x)⁻¹ := by rw [map_mul, mul_inv_cancel_right]
          _ = g.val p := by rw [hOn (p * x) hpx, hxEq, map_mul, mul_inv_cancel_right]
      · exact hOn p hp
    obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective A (χ x)
    have hD : Nat.card D = 8 := by
      change Nat.card {z : T // π z = χ x} = 8
      rw [← hy]
      change Nat.card (π ⁻¹' {π y} : Set T) = 8
      rw [Nat.card_congr (MonoidHom.fiberEquivKer π y), QuotientGroup.ker_mk', hA]
    have hChar := card_hom_into_cyclic_dvd_sixteen (G := χ.ker) (hA ▸ (by decide : 8 ∣ 16))
    rw [hK] at hChar
    calc
      _ ≤ Nat.card ((χ.ker →* A) × D) := Nat.card_le_card_of_injective encode hi
      _ = Nat.card (χ.ker →* A) * Nat.card D := Nat.card_prod _ _
      _ ≤ 128 := by rw [hD]; exact Nat.mul_le_mul_right _ hChar
  let (χ : P →* T ⧸ A) : Finite (Fiber χ) :=
    inferInstanceAs (Finite {f : P →* T // project f = χ})
  let : Fintype (P →* T ⧸ A) := Fintype.ofFinite _
  have hChar := card_hom_into_cyclic_dvd_sixteen (G := P) (hQ ▸ (by decide : 2 ∣ 16))
  rw [hP] at hChar
  calc
    Nat.card (P →* T) = Nat.card (Σ χ, Fiber χ) :=
      (Nat.card_congr (Equiv.sigmaFiberEquiv project)).symm
    _ = ∑ χ : P →* T ⧸ A, Nat.card (Fiber χ) := Nat.card_sigma
    _ ≤ ∑ _ : P →* T ⧸ A, 128 := Finset.sum_le_sum fun χ _ => hFiber χ
    _ = Nat.card (P →* T ⧸ A) * 128 := by
      rw [Finset.sum_const, Nat.nsmul_eq_mul, card_univ, Fintype.card_eq_nat_card]
    _ ≤ 4096 := Nat.mul_le_mul_right _ hChar

/-- A fixed Sylow two subgroup of the ternary plane admits at most 4,096
actions by a group of order thirty-two. -/
theorem card_order_thirty_two_ternary_plane_actions_le {P : Type} [Group P] [Finite P]
    (hP : Nat.card P = 32)
    (S : Sylow 2 (MulAut (FiniteGrp.of (Multiplicative (ZMod 3 × ZMod 3))))) :
    Nat.card (P →* S) ≤ 4096 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨T, hT, _⟩ := exists_plane_sylow_two
  have hS : Nat.card S = 16 := (Nat.card_congr (S.equiv T).toEquiv).trans hT
  let U := S.toSubgroup.map planeAutEquivGL.toMonoidHom
  let e : S ≃* U := S.toSubgroup.equivMapOfInjective
    planeAutEquivGL.toMonoidHom planeAutEquivGL.injective
  obtain ⟨B, hB, hIndex⟩ := exists_cyclic_index_le_two_of_ternaryPlaneGeneralLinearGroup U
    (S.isPGroup'.map planeAutEquivGL.toMonoidHom)
  let A := B.comap e.toMonoidHom
  let : IsCyclic B := hB
  let : IsCyclic A := isCyclic_of_injective (e.toMonoidHom.subgroupComap B)
    (e.toMonoidHom.subgroupComap_injective B e.injective)
  have hi : A.index ≤ 2 := (B.index_comap_of_surjective e.surjective).trans_le hIndex
  exact card_hom_le_of_cyclic_index_le_two hP hS A hi

end Erdos1160

/--
info: 'Erdos1160.card_order_thirty_two_ternary_plane_actions_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_order_thirty_two_ternary_plane_actions_le
