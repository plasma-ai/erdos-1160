module

public import Erdos1160.NormalPrime

import Erdos1160.NormalPrimeCoreCharacteristic
import Erdos1160.OrderOneHundredFortyFourSylow
import Mathlib.GroupTheory.Transfer

/-!
# The centralizing Sylow seven normalizer at order 1008

Transfer gives a normal complement of order 144. Conjugation by the
Sylow seven subgroup has four fixed points in that complement. A
normal Sylow two subgroup would contain them, contradicting the
fixed-point congruence for its sixteen elements.
-/

@[expose] public section

namespace Erdos1160

/-- A centralizing Sylow seven normalizer with index thirty-six forces
a normal subgroup of order three or nine. -/
theorem normal_three_or_nine_of_order_one_thousand_eight_centralizing_normalizer
    (G : FiniteGrp.{0}) (hG : Nat.card G = 1008) (P : Sylow 7 G)
    (hc : Nat.card (Sylow 7 G) = 36)
    (hcentral : Subgroup.normalizer (P : Set G) ≤ Subgroup.centralizer (P : Set G)) :
    HasNormalThree G ∨ ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9 := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let π := MonoidHom.transferSylow P hcentral
  let L := π.ker
  let C := Subgroup.centralizer (P : Set G)
  have hP : Nat.card P = 7 ∧ P.index = 144 :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 144) hG (by decide)
  have hL : Nat.card L = 144 :=
    (MonoidHom.ker_transferSylow_isComplement' P hcentral).index_eq_card.symm.trans hP.2
  have hN : Nat.card (Subgroup.normalizer (P : Set G)) = 28 := by
    have h := (Subgroup.normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer, hc, hG] at h
    omega
  have hC : Nat.card C = 28 :=
    (congrArg (fun N : Subgroup G => Nat.card N)
      (le_antisymm hcentral (Subgroup.centralizer_le_normalizer _))).symm.trans hN
  have hPC : (P : Subgroup G) ≤ C := Subgroup.le_normalizer.trans hcentral
  have hPsurj : Function.Surjective (π.domRestrict (P : Subgroup G)) :=
    (MonoidHom.transferSylow_domRestrict_eq_pow P hcentral).symm ▸
      (P.isPGroup'.powEquiv' P.not_dvd_index).surjective
  have hCsurj : Function.Surjective (π.comp C.subtype) := by
    intro y
    obtain ⟨x, hx⟩ := hPsurj y
    exact ⟨⟨x, hPC x.property⟩, hx⟩
  let F := C.subgroupOf L
  let e : L.subgroupOf C ≃ F :=
    { toFun := fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      invFun := fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hF : Nat.card F = 4 := by
    have h := Subgroup.card_ker_mul_card_of_surjective hCsurj
    change Nat.card (L.subgroupOf C) * Nat.card P = Nat.card C at h
    rw [Nat.card_congr e, hP.1, hC] at h
    omega
  let Lg := FiniteGrp.of L
  have hlift :
      HasNormalThree Lg ∨ (∃ N : Subgroup Lg, N.Normal ∧ Nat.card N = 9) := by
    rcases order_one_hundred_forty_four_normal_sylow_or_three Lg hL with hS | h
    · obtain ⟨U, hn⟩ := hS
      let S : Sylow 2 L := U
      change S.toSubgroup.Normal at hn
      have hS : Nat.card S = 16 :=
        (sylow_card_index_of_card_eq_prime_pow_mul S (a := 4) (k := 9) hL (by decide)).1
      let : (S : Subgroup L).Characteristic := S.characteristic_of_normal hn
      have hFp : IsPGroup 2 F := IsPGroup.of_card (n := 2) hF
      obtain ⟨T, hFT⟩ := hFp.exists_le_sylow
      let : Unique (Sylow 2 L) := S.unique_of_normal hn
      have hFS : F ≤ S := (Subsingleton.elim T S) ▸ hFT
      let a := (MulAut.characteristic (S : Subgroup L)).comp
        ((MulAut.conjNormal (H := L)).comp (P : Subgroup G).subtype)
      let : MulDistribMulAction P S := MulDistribMulAction.compHom S a
      let B := FixedPoints.subgroup P S
      have hm (x : S) : x ∈ B ↔ (x : L) ∈ F := by
        constructor
        · intro hx
          change ((x : L) : G) ∈ C
          apply Subgroup.mem_centralizer_iff.mpr
          intro y hy
          have he := congrArg (fun z : S => ((z : L) : G))
            ((FixedPoints.mem_subgroup P S x).mp hx ⟨y, hy⟩)
          change y * ((x : L) : G) * y⁻¹ = ((x : L) : G) at he
          exact mul_inv_eq_iff_eq_mul.mp he
        · intro hx
          change ((x : L) : G) ∈ C at hx
          apply (FixedPoints.mem_subgroup P S x).mpr
          intro y
          apply Subtype.ext
          apply Subtype.ext
          change (y : G) * ((x : L) : G) * (y : G)⁻¹ = ((x : L) : G)
          exact mul_inv_eq_iff_eq_mul.mpr
            (Subgroup.mem_centralizer_iff.mp hx y y.property)
      let b : B ≃ F :=
        { toFun := fun x => ⟨x.val, (hm x.val).mp x.property⟩
          invFun := fun x => ⟨⟨x.val, hFS x.property⟩, (hm _).mpr x.property⟩
          left_inv := fun x => Subtype.ext (Subtype.ext rfl)
          right_inv := fun x => Subtype.ext rfl }
      have hB := (Nat.card_congr b).trans hF
      have hmod := P.isPGroup'.card_modEq_card_fixedPoints S
      change Nat.card S % 7 = Nat.card B % 7 at hmod
      rw [hS, hB] at hmod
      exact ((by decide : ¬ 16 % 7 = 4 % 7) hmod).elim
    · exact h
  have hsmall : ∃ N : Subgroup L, N.Normal ∧ (Nat.card N = 3 ∨ Nat.card N = 9) := by
    rcases hlift with ⟨N, hn, hN⟩ | ⟨N, hn, hN⟩
    · exact ⟨N, hn, Or.inl hN⟩
    · exact ⟨N, hn, Or.inr hN⟩
  obtain ⟨N, hn, hN⟩ := hsmall
  let : N.Normal := hn
  let Q : Sylow 3 L := default
  let R := Q.normalCore
  have hQ : Nat.card Q = 9 :=
    (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 2) (k := 16) hL (by decide)).1
  have hNd : IsPGroup 3 N := by
    rcases hN with hN | hN
    · exact IsPGroup.of_card (n := 1) hN
    · exact IsPGroup.of_card (n := 2) hN
  have hNR : N ≤ R := Subgroup.normal_le_normalCore.mpr (hNd.le_sylow_of_normal Q)
  have hRlo : 3 ≤ Nat.card R :=
    (show 3 ≤ Nat.card N by rcases hN with hN | hN <;> omega).trans (Subgroup.card_le_of_le hNR)
  have hRd : Nat.card R ∣ 9 := hQ ▸ Subgroup.card_dvd_of_le Q.normalCore_le
  have hRcases : Nat.card R = 3 ∨ Nat.card R = 9 := by
    have h : ∀ d : Fin 10, (d : ℕ) ∣ 9 → 3 ≤ (d : ℕ) →
        (d : ℕ) = 3 ∨ (d : ℕ) = 9 := by decide +kernel
    exact h ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hRd)⟩ hRd hRlo
  let : R.Characteristic := sylow_normalCore_characteristic Q
  have hmap : Nat.card (R.map L.subtype) = Nat.card R :=
    Subgroup.card_map_of_injective L.subtype_injective
  exact hRcases.imp (fun h => ⟨R.map L.subtype, inferInstance, hmap.trans h⟩)
    (fun h => ⟨R.map L.subtype, inferInstance, hmap.trans h⟩)

end Erdos1160

/--
info: 'Erdos1160.normal_three_or_nine_of_order_one_thousand_eight_centralizing_normalizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_three_or_nine_of_order_one_thousand_eight_centralizing_normalizer
