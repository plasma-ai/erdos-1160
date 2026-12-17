module

public import Erdos1160.SixteenTwoTwoShearBinaryLines
public import Erdos1160.SixteenTwoTwoShearSubspaceCount
public import Mathlib.Algebra.Group.Subgroup.Basic

import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.Choose

/-!
# Shear outer profiles for binary actions

The two lines give rank-three subspace profiles. A subspace in the common
hyperplane is recorded with the first line.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

local notation "L" => SixteenTwoTwoShearOuterLabel
local notation "V₃" => (Fin 3 → ZMod 2)
local notation "V₅" => (Fin 5 → ZMod 2)
local notation "Q" => Multiplicative V₃

private def lastZero : Submodule (ZMod 2) V₅ :=
  LinearMap.ker (LinearMap.proj (4 : Fin 5))

private abbrev Small := {W : Submodule (ZMod 2) V₅ // Module.finrank (ZMod 2) W ≤ 3}

private abbrev Outside :=
  {W : Submodule (ZMod 2) V₅ // Module.finrank (ZMod 2) W ≤ 3 ∧ ¬ W ≤ lastZero}

private abbrev ProfileIndex := Small ⊕ Outside

private def labelProfile : ProfileIndex → Set L
  | .inl W => sixteenTwoTwoShearLineValue false '' (W.val : Set V₅)
  | .inr W => sixteenTwoTwoShearLineValue true '' (W.val : Set V₅)

private theorem binary_mul_self : ∀ q : Q, q * q = 1 := by
  decide +kernel

private theorem range_matches_profile {G : Type*} [Group G]
    (label : G → L) (hinj : Function.Injective label)
    (hone : label 1 = sixteenTwoTwoShearOuterOne)
    (hmul : ∀ a b, label (a * b) = sixteenTwoTwoShearOuterMul (label a) (label b))
    (φ : Q →* G) :
    ∃ i : ProfileIndex, ∀ g : G, g ∈ φ.range ↔ label g ∈ labelProfile i := by
  let x (q : V₃) := label (φ (Multiplicative.ofAdd q))
  have hsq (q : V₃) :
      sixteenTwoTwoShearOuterMul (x q) (x q) = sixteenTwoTwoShearOuterOne := by
    simpa only [x, map_mul, hmul, map_one, hone] using
      congrArg (fun y : Q => label (φ y)) (binary_mul_self (Multiplicative.ofAdd q))
  have hcomm (q r : V₃) : sixteenTwoTwoShearOuterMul (x q) (x r) =
      sixteenTwoTwoShearOuterMul (x r) (x q) := by
    simpa only [x, map_mul, hmul] using congrArg (fun y : Q => label (φ y))
      (mul_comm (Multiplicative.ofAdd q) (Multiplicative.ofAdd r))
  obtain ⟨b, hb⟩ := exists_sixteenTwoTwoShear_line x hsq hcomm
  choose v hv using fun q : V₃ => exists_sixteenTwoTwoShearLineValue b (x q) (hsq q) (hb q)
  let A : V₃ →+ V₅ :=
    { toFun := v
      map_zero' := by
        apply sixteenTwoTwoShearLineValue_injective b
        rw [hv 0, sixteenTwoTwoShearLineValue_zero]
        change label (φ 1) = sixteenTwoTwoShearOuterOne
        exact (congrArg label (map_one φ)).trans hone
      map_add' q r := by
        apply sixteenTwoTwoShearLineValue_injective b
        rw [hv (q + r), sixteenTwoTwoShearLineValue_add, hv q, hv r]
        change label (φ (Multiplicative.ofAdd q * Multiplicative.ofAdd r)) =
          sixteenTwoTwoShearOuterMul (label (φ (Multiplicative.ofAdd q)))
            (label (φ (Multiplicative.ofAdd r)))
        rw [map_mul, hmul] }
  let T := A.toZModLinearMap 2
  have hdim : Module.finrank (ZMod 2) T.range ≤ 3 := calc
    _ ≤ Module.finrank (ZMod 2) V₃ := LinearMap.finrank_range_le T
    _ = 3 := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hprofile (b' : Bool) (hval : ∀ q : V₃, sixteenTwoTwoShearLineValue b' (T q) = x q) :
      ∀ g : G, g ∈ φ.range ↔
        label g ∈ sixteenTwoTwoShearLineValue b' '' (T.range : Set V₅) := by
    intro g
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨T q.toAdd, ⟨q.toAdd, rfl⟩, hval q.toAdd⟩
    · rintro ⟨z, hz, hlabel⟩
      obtain ⟨q, rfl⟩ := hz
      exact ⟨Multiplicative.ofAdd q, hinj ((hval q).symm.trans hlabel)⟩
  by_cases hfalse : b = false
  · refine ⟨.inl ⟨T.range, hdim⟩, hprofile false fun q => ?_⟩
    change sixteenTwoTwoShearLineValue false (v q) = x q
    simpa only [hfalse] using hv q
  · have htrue : b = true := by
      cases b
      · exact (hfalse rfl).elim
      · rfl
    have hval (q : V₃) : sixteenTwoTwoShearLineValue true (T q) = x q := by
      change sixteenTwoTwoShearLineValue true (v q) = x q
      simpa only [htrue] using hv q
    by_cases hzero : T.range ≤ lastZero
    · refine ⟨.inl ⟨T.range, hdim⟩, hprofile false fun q => ?_⟩
      have hqMem : T q ∈ lastZero := hzero (show T q ∈ T.range from ⟨q, rfl⟩)
      have hq : (T q) 4 = 0 := LinearMap.mem_ker.mp hqMem
      exact (sixteenTwoTwoShearLineValue_common (T q) hq).symm.trans (hval q)
    · exact ⟨.inr ⟨T.range, hdim, hzero⟩, hprofile true hval⟩

/-- The square-one shear labels give at most 618 ranges of binary actions. -/
theorem exists_sixteenTwoTwo_shear_outer_profile_ranges {G : Type*} [Group G]
    (label : G → SixteenTwoTwoShearOuterLabel) (hinj : Function.Injective label)
    (hone : label 1 = sixteenTwoTwoShearOuterOne)
    (hmul : ∀ a b, label (a * b) = sixteenTwoTwoShearOuterMul (label a) (label b)) :
    ∃ F : Fin 618 → Subgroup G,
      ∀ φ : Multiplicative (Fin 3 → ZMod 2) →* G, ∃ i, φ.range = F i := by
  classical
  let : Finite (Submodule (ZMod 2) V₅) := Finite.of_injective
    (fun W : Submodule (ZMod 2) V₅ => (W : Set V₅)) SetLike.coe_injective
  have hcard : Nat.card ProfileIndex ≤ 618 := by
    change Nat.card (Small ⊕ Outside) ≤ 618
    rw [Nat.card_sum, sixteenTwoTwo_rankThreeBinarySubspaceCard_five]
    exact Nat.add_le_add_left sixteenTwoTwo_rankThreeBinarySubspaceOutsideLastZero_le 342
  let e := Finite.equivFin ProfileIndex
  let Realizes (i : ProfileIndex) (H : Subgroup G) : Prop :=
    ∀ g : G, g ∈ H ↔ label g ∈ labelProfile i
  let R (i : ProfileIndex) : Subgroup G :=
    if h : ∃ H : Subgroup G, Realizes i H then Classical.choose h else ⊥
  let F (j : Fin 618) : Subgroup G :=
    if h : j.val < Nat.card ProfileIndex then R (e.symm ⟨j.val, h⟩) else ⊥
  refine ⟨F, fun φ => ?_⟩
  obtain ⟨i, hi⟩ := range_matches_profile label hinj hone hmul φ
  have hr : ∃ H : Subgroup G, Realizes i H := ⟨φ.range, hi⟩
  have hR : Realizes i (R i) := by
    simpa only [R, dite_eq_left hr] using Classical.choose_spec hr
  let j := Fin.castLE hcard (e i)
  have hj : j.val < Nat.card ProfileIndex := (e i).isLt
  have hF : F j = R i := by
    change (if h : j.val < Nat.card ProfileIndex then R (e.symm ⟨j.val, h⟩) else ⊥) = R i
    rw [dite_eq_left hj]
    change R (e.symm (e i)) = R i
    rw [e.symm_apply_apply]
  refine ⟨j, ?_⟩
  rw [hF]
  exact Subgroup.ext fun g => (hi g).trans (hR g).symm

end Erdos1160
