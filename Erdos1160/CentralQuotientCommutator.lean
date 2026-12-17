module

public import Erdos1160.ExponentTwoGanea

/-!
# The commutator pairing of a central subgroup with abelian quotient
-/

@[expose] public section

open Subgroup
open scoped commutatorElement

namespace Erdos1160

variable {G H : Type*} [Group G] [CommMonoid H]
variable {N : Subgroup G} [N.Normal]

/-- Map the commutator of two lifts to a commutative target. Centrality makes
the pairing independent of the lifts, and it is a homomorphism in both arguments. -/
def centralQuotientCommutator (hcent : N ≤ center G)
    (hcomm : ⁅(⊤ : Subgroup G), ⊤⁆ ≤ N) (f : N →* H) :
    (G ⧸ N) →* ((G ⧸ N) →* H) := by
  have hmem (a b : G) : ⁅a, b⁆ ∈ N :=
    hcomm (commutator_mem_commutator (mem_top a) (mem_top b))
  let right (a : G) : G ⧸ N →* H :=
    let c : G →* N := (centralCommutatorRight hcent hcomm ⟨a, mem_top a⟩).codRestrict N
      (hmem a)
    QuotientGroup.lift N (f.comp c) (by
      intro b hb
      change f ⟨⁅a, b⁆, hmem a b⟩ = 1
      have h : (⟨⁅a, b⁆, hmem a b⟩ : N) = 1 :=
        Subtype.ext ((commutatorElement_eq_one_iff_mul_comm).mpr
          (mem_center_iff.mp (hcent hb) a))
      rw [h, map_one])
  have hright (a b : G) : right a (QuotientGroup.mk' N b) = f ⟨⁅a, b⁆, hmem a b⟩ := rfl
  let left : G →* ((G ⧸ N) →* H) := {
    toFun := right
    map_one' := by
      apply MonoidHom.ext
      intro q
      obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective N q
      rw [hright, MonoidHom.one_apply]
      exact ((congrArg f) (Subtype.ext (commutatorElement_one_left b))).trans (map_one f)
    map_mul' a b := by
      apply MonoidHom.ext
      intro q
      obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective N q
      rw [MonoidHom.mul_apply]
      simp only [hright, ← map_mul]
      apply congrArg f
      apply Subtype.ext
      exact map_mul (centralCommutatorLeft hcent hcomm c) ⟨a, mem_top a⟩ ⟨b, mem_top b⟩ }
  refine QuotientGroup.lift N left ?_
  intro a ha
  apply MonoidHom.ext
  intro q
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective N q
  change f ⟨⁅a, b⁆, hmem a b⟩ = 1
  have h : (⟨⁅a, b⁆, hmem a b⟩ : N) = 1 :=
    Subtype.ext ((commutatorElement_eq_one_iff_mul_comm).mpr
      (mem_center_iff.mp (hcent ha) b).symm)
  rw [h, map_one]

@[simp]
theorem centralQuotientCommutator_mk (hcent : N ≤ center G)
    (hcomm : ⁅(⊤ : Subgroup G), ⊤⁆ ≤ N) (f : N →* H) (a b : G) :
    centralQuotientCommutator hcent hcomm f (QuotientGroup.mk' N a) (QuotientGroup.mk' N b) =
      f ⟨⁅a, b⁆, hcomm (commutator_mem_commutator (mem_top a) (mem_top b))⟩ :=
  rfl

/-- The commutator pairing vanishes on the diagonal. -/
theorem centralQuotientCommutator_self (hcent : N ≤ center G)
    (hcomm : ⁅(⊤ : Subgroup G), ⊤⁆ ≤ N) (f : N →* H) (q : G ⧸ N) :
    centralQuotientCommutator hcent hcomm f q q = 1 := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N q
  rw [centralQuotientCommutator_mk]
  exact ((congrArg f) (Subtype.ext (commutatorElement_self a))).trans (map_one f)

/-- If the second quotient coordinate squares to one, the same holds for the
commutator value. -/
theorem centralQuotientCommutator_sq (hcent : N ≤ center G)
    (hcomm : ⁅(⊤ : Subgroup G), ⊤⁆ ≤ N) (f : N →* H) (x y : G ⧸ N) (hy : y ^ 2 = 1) :
    (centralQuotientCommutator hcent hcomm f x y) ^ 2 = 1 := by
  rw [← map_pow, hy, map_one]

end Erdos1160

/-- info: 'Erdos1160.centralQuotientCommutator_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.centralQuotientCommutator_mk

/-- info: 'Erdos1160.centralQuotientCommutator_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.centralQuotientCommutator_self

/-- info: 'Erdos1160.centralQuotientCommutator_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.centralQuotientCommutator_sq
