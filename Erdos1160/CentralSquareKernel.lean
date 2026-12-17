module

public import Erdos1160.ExponentTwoGanea

@[expose] public section

open Subgroup
open scoped commutatorElement

namespace Erdos1160

variable {G : Type*} [Group G] {R : Subgroup G}

/-- Squaring on a central subgroup is a homomorphism into the ambient group. -/
def centralSubgroupSquare (hR : R ≤ center G) : R →* G where
  toFun x := (x : G) ^ 2
  map_one' := one_pow 2
  map_mul' x y := by
    have hc : Commute (x : G) (y : G) := mem_center_iff.mp (hR y.property) x
    exact hc.mul_pow 2

/-- The exponent-two layer of a central subgroup consists of its squares. -/
theorem centralSubgroupSquare_range (hR : R ≤ center G) :
    (centralSubgroupSquare hR).range = exponentTwoLayer R := by
  let f := centralSubgroupSquare hR
  have hfR : f.range ≤ R := by
    rintro _ ⟨x, rfl⟩
    exact R.pow_mem x.property 2
  let : f.range.Normal := normal_of_le_center (hfR.trans hR)
  change f.range = exponentTwoLayer R
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨x, rfl⟩
    exact square_mem_exponentTwoLayer x.property
  · apply commutator_le.mpr
    intro x hx y _
    have hc : Commute x y := (mem_center_iff.mp (hR hx) y).symm
    rw [hc.commutator_eq]
    exact f.range.one_mem
  · apply normalClosure_le_normal
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

/-- The kernel of squaring and the next layer give complementary factors
in the order of a finite central subgroup. -/
theorem centralSubgroup_squareKernel_card [Finite G] (hR : R ≤ center G) {t s : ℕ}
    (hcard : Nat.card R = 2 ^ t) (hlayer : Nat.card (exponentTwoLayer R) = 2 ^ s) :
    s ≤ t ∧ Nat.card {x : R // x ^ 2 = 1} = 2 ^ (t - s) := by
  let f := centralSubgroupSquare hR
  let : R.Normal := normal_of_le_center hR
  have hle := card_le_of_le (exponentTwoLayer_le R)
  rw [hcard, hlayer] at hle
  have hst := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hle
  have hmul := f.ker.card_mul_index
  rw [index_ker, show f.range = _ from centralSubgroupSquare_range hR, hlayer, hcard] at hmul
  have heq : Nat.card f.ker = 2 ^ (t - s) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos s)
    rw [hmul, ← pow_add, Nat.sub_add_cancel hst]
  let e : f.ker ≃ {x : R // x ^ 2 = 1} :=
    { toFun := fun x => ⟨x.1, Subtype.ext x.2⟩
      invFun := fun x => ⟨x.1, congrArg Subtype.val x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨hst, (Nat.card_congr e).symm.trans heq⟩

/-- If the first exponent-two layer is central, commutators have order at most two. -/
theorem commutator_sq_eq_one_of_central_exponentTwoLayer
    (hR : exponentTwoLayer (⊤ : Subgroup G) ≤ center G) (a b : G) :
    ⁅a, b⁆ ^ 2 = 1 := by
  let f := centralCommutatorLeft hR
    (le_sup_left : ⁅(⊤ : Subgroup G), ⊤⁆ ≤ exponentTwoLayer (⊤ : Subgroup G)) b
  have h := map_pow f (⟨a, mem_top a⟩ : (⊤ : Subgroup G)) 2
  change ⁅a ^ 2, b⁆ = ⁅a, b⁆ ^ 2 at h
  have hc : Commute (a ^ 2) b :=
    (mem_center_iff.mp (hR (square_mem_exponentTwoLayer (mem_top a))) b).symm
  exact h.symm.trans hc.commutator_eq

end Erdos1160

/-- info: 'Erdos1160.centralSubgroup_squareKernel_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.centralSubgroup_squareKernel_card
/-- info: 'Erdos1160.commutator_sq_eq_one_of_central_exponentTwoLayer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.commutator_sq_eq_one_of_central_exponentTwoLayer
