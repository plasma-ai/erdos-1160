module

public import Erdos1160.NoncentralThirdLayerCommutators

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160

variable {G : Type*} [Group G]

/-- In a noncentral elementary third layer, the right kernel of the projected
mixed pairing is the radical of the second-layer commutator form. -/
theorem mixed_commutator_mem_iff_centralizes_secondLayer_of_elementary {L : Subgroup G}
    (hL : L ≤ center G) (r : exponentTwoLayer (⊤ : Subgroup G))
    (hcentralizes : ∀ s : exponentTwoLayer (⊤ : Subgroup G),
      ∀ z ∈ exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)), Commute (s : G) z)
    (h₂ : ∀ z ∈ exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)), z ^ 2 = 1)
    (x : G) (hx : ¬ ∀ z ∈ exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)), Commute x z)
    (hfixed : ∀ g : G, (¬ ∀ z ∈ exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)), Commute g z) →
      ∀ z ∈ exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)), Commute g z → z ∈ L) :
    (∀ g : G, ⁅g, (r : G)⁆ ∈ L) ↔ ∀ s : exponentTwoLayer (⊤ : Subgroup G), Commute (r : G) (s : G) := by
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  have habel (z : G) (hz : z ∈ K) (w : G) (hw : w ∈ K) : Commute z w :=
    hcentralizes ⟨z, exponentTwoLayer_le R hz⟩ w hw
  constructor
  · intro h s
    have h' (g : G) : ⁅(r : G), g⁆ ∈ L := by
      rw [← commutatorElement_inv]
      exact L.inv_mem (h g)
    let f : G →* G := {
      toFun g := ⁅(r : G), g⁆
      map_one' := commutatorElement_one_right _
      map_mul' a b := by
        have hc := mem_center_iff.mp (hL (h' b)) a
        rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc ⁅(r : G), a⁆ a, hc]
        simp [mul_assoc] }
    have hker := exponentTwoLayer_top_le_ker f
      (fun a b => mem_center_iff.mp (hL (h' b)) (f a))
      (fun g => by
        change ⁅(r : G), g⁆ ^ 2 = 1
        rw [← commutatorElement_inv, inv_pow, h₂ _ (mixed_commutator_mem_exponentTwoLayer r g), inv_one])
    exact commutatorElement_eq_one_iff_commute.mp (hker s.property)
  · intro h g
    by_cases hg : ∀ z ∈ K, Commute g z
    · have hu : ⁅x, g⁆ ∈ R := mem_sup_left (commutator_mem_commutator (mem_top x) (mem_top g))
      have hcomm := (h ⟨⁅x, g⁆, hu⟩).symm.commutator_eq
      rw [nested_commutator_eq_of_centralizes_values habel x g (r : G)
        (mixed_commutator_mem_exponentTwoLayer r) hg] at hcomm
      exact hfixed x hx _ (mixed_commutator_mem_exponentTwoLayer r g)
        (commutatorElement_eq_one_iff_commute.mp hcomm)
    · have hu : g ^ 2 ∈ R := square_mem_exponentTwoLayer (mem_top g)
      have hcomm := (h ⟨g ^ 2, hu⟩).symm.commutator_eq
      rw [mixed_square_commutator_eq_nested_of_sq_eq_one g (r : G)
        (h₂ _ (mixed_commutator_mem_exponentTwoLayer r g))] at hcomm
      exact hfixed g hg _ (mixed_commutator_mem_exponentTwoLayer r g)
        (commutatorElement_eq_one_iff_commute.mp hcomm)

/-- An elementary noncentral third layer with one central fixed layer requires
a nonabelian second layer. -/
theorem not_isMulCommutative_secondLayer_of_noncentral_elementary_thirdLayer {L : Subgroup G}
    (hL : L ≤ center G)
    (hcentralizes : ∀ s : exponentTwoLayer (⊤ : Subgroup G),
      ∀ z ∈ exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)), Commute (s : G) z)
    (h₂ : ∀ z ∈ exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)), z ^ 2 = 1)
    (x : G) (hx : ¬ ∀ z ∈ exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)), Commute x z)
    (hfixed : ∀ g : G, (¬ ∀ z ∈ exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)), Commute g z) →
      ∀ z ∈ exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)), Commute g z → z ∈ L) :
    ¬ IsMulCommutative (exponentTwoLayer (⊤ : Subgroup G)) := by
  intro h
  let R := exponentTwoLayer (⊤ : Subgroup G)
  have he (r : R) (g : G) : ⁅g, (r : G)⁆ ∈ L :=
    (mixed_commutator_mem_iff_centralizes_secondLayer_of_elementary hL r hcentralizes h₂ x hx hfixed).mpr
      (fun s => congrArg Subtype.val (isMulCommutative_iff.mp h r s)) g
  have hcent : exponentTwoLayer R ≤ center G := by
    refine sup_le (commutator_le.mpr fun a ha b _ => ?_) (normalClosure_le_normal ?_)
    · rw [← commutatorElement_inv]
      exact (center G).inv_mem (hL (he ⟨a, ha⟩ b))
    · rintro _ ⟨a, ha, rfl⟩
      exact secondLayer_square_mem_center_of_elementary_nextLayer ⟨a, ha⟩ (hcentralizes ⟨a, ha⟩) h₂
  exact hx fun z hz => mem_center_iff.mp (hcent hz) x

end Erdos1160

/-- info: 'Erdos1160.mixed_commutator_mem_iff_centralizes_secondLayer_of_elementary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mixed_commutator_mem_iff_centralizes_secondLayer_of_elementary

/-- info: 'Erdos1160.not_isMulCommutative_secondLayer_of_noncentral_elementary_thirdLayer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.not_isMulCommutative_secondLayer_of_noncentral_elementary_thirdLayer
