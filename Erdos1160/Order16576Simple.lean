module

public import Erdos1160.Definitions
public import Erdos1160.PrimeTripleLargeOrbit
public import Erdos1160.PrimeTripleOddCopies
import all Erdos1160.PrimeSylowNormalizerIncidence
import all Erdos1160.Order3960RadicalQuotients
import all Erdos1160.Order1260SimpleDivisors
import Mathlib.GroupTheory.GroupAction.SubMulAction

/-! # The simple group count at order 16576 -/

@[expose] public section

open MulAction Subgroup Equiv

namespace Erdos1160.SeedFifteen

private theorem sign_restrict_one {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (p : A) (j : B ≃ {v : A // v ≠ p}) (s : Perm A) (t : Perm B) (hs : s p = p)
    (he : ∀ b, (j (t b) : A) = s (j b)) : Perm.sign t = Perm.sign s := by
  have hp (a : A) : s a ≠ p ↔ a ≠ p := by
    rw [← hs, s.injective.ne_iff, hs]
  have h := Perm.sign_eq_sign_of_equiv t (s.subtypePerm hp) j (fun b => Subtype.ext (he b))
  exact h.trans (Perm.sign_subtypePerm s hp (fun v hv heq => hv (heq ▸ hs)))

set_option maxRecDepth 8192 in
private theorem order16576_not_simple (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 16576) : False := by
  classical
  let : Fact (Nat.Prime 37) := ⟨by decide⟩
  have hns : ¬ Group.IsSolvable G := by
    intro hs
    let : IsMulCommutative G := ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
    have hp : Nat.Prime 16576 := hG ▸ IsSimpleGroup.prime_card
    have hh := (Nat.dvd_prime hp).mp (show 2 ∣ 16576 by decide)
    omega
  let X := Sylow 37 G
  let : Fintype X := Fintype.ofFinite _
  let P : X := default
  obtain ⟨hP, hN, hd, ht⟩ := actual_incidence_conditions (a := 448) 1
    (by decide : 2 < 16576) hG (by decide) (by decide) hns P
  have hX : Nat.card X = 112 :=
    (show ∀ r ∈ (448 : ℕ).divisors, primeSylowIncidenceConditions 1 16576 37 r → r = 112
      by decide +kernel) _ hd ht
  let H := stabilizer G P
  have hH : Nat.card H = 148 := by
    rw [show H = normalizer (P : Set G) from P.stabilizer_eq_normalizer, hN, hX]
  have hpres (g : H) (v : X) : (g.val • v ≠ P) ↔ v ≠ P := by
    have h : (g.val • v = P) ↔ v = P := by
      nth_rw 1 [← show g.val • P = P from g.property]
      exact smul_left_cancel_iff g.val
    exact not_congr h
  let B : SubMulAction H X :=
    { carrier := {v | v ≠ P}
      smul_mem' := fun g w hw => (hpres g w).mpr hw }
  let : Fintype B := Fintype.ofFinite _
  have hB : Nat.card B = 111 := by
    have hc := Set.ncard_add_ncard_compl ({P} : Set X)
    rw [Set.ncard_singleton, hX] at hc
    change 1 + Nat.card B = 112 at hc
    omega
  have hsub (v : B) : Nat.card (orbit H v) = 37 := by
    have he := Set.ncard_image_of_injective (orbit H v) (Subtype.val_injective (p := fun w => w ∈ B))
    rw [SubMulAction.val_image_orbit] at he
    exact he.symm.trans (order16576_sylow_subdegree_eq_37 P v.val hP v.property.symm hX hH)
  let f := toPermHom G X
  have hf : Function.Injective f := injective_sylow_action_of_simple (by
    change 1 < Nat.card X
    rw [hX]
    decide)
  apply false_of_order148_three_orbits hH hB hsub
  · intro a b hab
    apply Subtype.ext
    apply hf
    ext1 v
    by_cases hv : v = P
    · subst v
      exact a.property.trans b.property.symm
    · exact congrArg Subtype.val (congrArg (fun w : Perm B => w ⟨v,hv⟩) hab)
  · intro g
    let j : B ≃ {v : X // v ≠ P} :=
      ⟨fun b => ⟨b.val, b.property⟩, fun b => ⟨b.val, b.property⟩, fun _ => rfl, fun _ => rfl⟩
    exact (sign_restrict_one P j (f g.val) (toPermHom H B g) g.property (fun _ => rfl)).trans
      (sign_eq_one_of_simple_of_two_lt_card (hG ▸ (by decide : 2 < 16576)) f g.val)

/-- There are no simple groups of order 16576. -/
theorem gWith_order16576_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 16576 = 0 := by
  have he : {G : FiniteGrp.{0} | Nat.card G = 16576 ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hc, hs⟩
    let : IsSimpleGroup G := hs
    exact order16576_not_simple G hc
  simp [gWith, he]

end Erdos1160.SeedFifteen

/-- info: 'Erdos1160.SeedFifteen.gWith_order16576_simple_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFifteen.gWith_order16576_simple_eq_zero
