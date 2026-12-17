module

public import Erdos1160.BinaryCoreCentralizerAction
public import Erdos1160.CharacteristicSocle
import Erdos1160.NormalOddCore
import Erdos1160.NormalPrimeCoreCharacteristic
import Erdos1160.OddCoreFaithfulConjugation
import Erdos1160.SolvableOddCoreQuotient

/-! # The odd radical in the kernel of the action on the normal odd subgroup -/

@[expose] public section

namespace Erdos1160

/-- In a finite group without a normal binary subgroup, a characteristic odd subgroup
contains the solvable radical of its centralizer, viewed inside the ambient group. -/
theorem exists_characteristic_odd_subgroup_of_centralizer_radical
    {Q : Type*} [Group Q] [Finite Q]
    (hcore : ∀ D : Subgroup Q, D.Normal → IsPGroup 2 D → D = ⊥) :
    ∃ H : Subgroup Q, H.Characteristic ∧ H ≤ solvableRadical Q ∧ Odd (Nat.card H) ∧
      let C := Subgroup.centralizer (H : Set Q)
      (solvableRadical C).map C.subtype ≤ H ∧ Nat.card (solvableRadical C) ∣ Nat.card H := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let R := solvableRadical Q
  obtain ⟨A, hA, ho, hmax⟩ := exists_largest_normal_odd_subgroup (Q := R)
  let : A.Normal := hA
  let : A.Characteristic := by
    apply Subgroup.characteristic_iff_map_le.mpr
    intro e
    apply hmax _ (hA.map _ e.surjective)
    rwa [Subgroup.card_map_of_injective e.injective]
  let H := A.map R.subtype
  let : H.Characteristic := inferInstanceAs (A.map R.subtype).Characteristic
  have hHA : Nat.card H = Nat.card A := Subgroup.card_subtype R A
  have hH : H ≤ R := by
    rintro _ ⟨a, _, rfl⟩
    exact a.property
  let C := Subgroup.centralizer (H : Set Q)
  let D := (solvableRadical C).map C.subtype
  let : C.Normal := inferInstanceAs (Subgroup.centralizer (H : Set Q)).Normal
  let : D.Normal := inferInstanceAs ((solvableRadical C).map C.subtype).Normal
  let : Group.IsSolvable D := Group.isSolvable_of_surjective (C.subtype.subgroupMap_surjective _)
  have hDR : D ≤ R := le_solvableRadical D
  have hDC : D ≤ C := by
    rintro _ ⟨c, _, rfl⟩
    exact c.property
  have hRcore (B : Subgroup R) (hB : B.Normal) (hBp : IsPGroup 2 B) : B = ⊥ := by
    let : B.Normal := hB
    exact no_normal_p_subgroup_of_normal_subgroup R hcore B hBp
  have hcentral := centralizer_le_largest_normal_odd_subgroup A hmax hRcore
  have hDH : D ≤ H := by
    intro x hx
    let y : R := ⟨x, hDR hx⟩
    have hy : y ∈ Subgroup.centralizer (A : Set R) := by
      apply Subgroup.mem_centralizer_iff.mpr
      intro a ha
      apply Subtype.ext
      exact Subgroup.mem_centralizer_iff.mp (hDC hx) a ⟨a, ha, rfl⟩
    exact ⟨y, hcentral hy, rfl⟩
  have hdvd := Subgroup.card_dvd_of_le hDH
  rw [show Nat.card D = Nat.card (solvableRadical C) from Subgroup.card_subtype C _] at hdvd
  exact ⟨H, inferInstance, hH, hHA.symm ▸ ho, hDH, hdvd⟩

/-- The canonical centralizer image has an intrinsic odd subgroup. The radical of the
kernel of conjugation on it has order dividing that odd subgroup order. -/
theorem exists_binaryCoreCentralizer_odd_radical_kernel {G : Type} [Group G] [Finite G]
    (P : Sylow 2 G) :
    let W := binaryCoreCentralizerImage P
    ∃ H : Subgroup W, H.Characteristic ∧ H ≤ solvableRadical W ∧ Odd (Nat.card H) ∧
      let C := Subgroup.centralizer (H : Set W)
      (solvableRadical C).map C.subtype ≤ H ∧ Nat.card (solvableRadical C) ∣ Nat.card H := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let W := binaryCoreCentralizerImage P
  apply exists_characteristic_odd_subgroup_of_centralizer_radical
  intro D hD hDp
  let : D.Normal := hD
  apply no_normal_p_subgroup_of_normal_subgroup W _ D hDp
  intro N hN hp
  let : N.Normal := hN
  exact normal_pgroup_eq_bot_sylowCore_quotient P N hp

end Erdos1160

/-- info: 'Erdos1160.exists_binaryCoreCentralizer_odd_radical_kernel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_binaryCoreCentralizer_odd_radical_kernel
