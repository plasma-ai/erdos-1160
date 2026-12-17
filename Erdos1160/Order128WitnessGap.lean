module

public import Erdos1160.BinaryPermutationWitness

/-!
# Combining retained Higman groups with other undoubled witnesses

An element whose fourth power is nontrivial or whose square is noncentral
excludes the central elementary square family. Such witnesses can be
added to the retained part of that family.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- A square obstruction transports through a multiplicative equivalence
and excludes the central elementary square family. -/
theorem not_centralElementarySquares_of_square_obstruction {G H : Type*}
    [Group G] [Group H] (e : G ≃* H) (x y : G)
    (h : (x * x) * (x * x) ≠ 1 ∨ x * x * y ≠ y * (x * x)) :
    ¬ Higman.HasCentralElementarySquares H := by
  intro hH
  let S := Subgroup.closure (Set.range fun z : H => z ^ 2)
  have hx : (e x) ^ 2 ∈ S := Subgroup.subset_closure ⟨e x, rfl⟩
  rcases h with hfour | hcomm
  · have hsq := hH.2 ⟨_, hx⟩
    apply hfour
    apply e.injective
    have hv := congrArg Subtype.val hsq
    simpa only [Subgroup.coe_pow, Subgroup.coe_one, Subgroup.coe_mul, pow_two, map_mul, map_one] using hv
  · have hz : (e x) ^ 2 ∈ Subgroup.center H := hH.1 hx
    apply hcomm
    apply e.injective
    simpa only [pow_two, map_mul] using (Subgroup.mem_center_iff.mp hz (e y)).symm

namespace BinaryPermutationChart

/-- The coordinate form of the fourth-power or noncentral-square test. -/
abbrev SquareObstructionChecked {n : ℕ} (c : BinaryPermutationChart n)
    (h : c.InversesChecked) (x y : Point n) :=
  let s := c.mulPoint h x x
  c.mulPoint h s s ≠ origin n ∨ c.mulPoint h s y ≠ c.mulPoint h y s

theorem of_square_obstruction {n : ℕ} (c : BinaryPermutationChart n)
    (h : c.InversesChecked) (hsq : c.SquaresChecked h) (hc : c.CommutatorsChecked h)
    (ho : c.OrbitChecked h) (x y : Point n)
    (hout : c.SquareObstructionChecked h x y) {H : Type*} [Group H] :
    letI := c.group h hsq hc ho
    (Point n ≃* H) → ¬ Higman.HasCentralElementarySquares H := by
  let _ := c.group h hsq hc ho
  intro e
  refine not_centralElementarySquares_of_square_obstruction e x y ?_
  simpa only [c.mul_eq_mulPoint h hsq hc ho, c.one_eq_origin h hsq hc ho] using hout

end BinaryPermutationChart

/-- An undoubled witness family with square obstructions adds to the
retained central elementary square count. -/
theorem witnesses_add_class_two_retained_le_dyadic_gap {n m : ℕ} (hn : 0 < n)
    (G : Fin m → FiniteGrp.{0}) (hG : ∀ i, Nat.card (G i) = 2 ^ n)
    (hdistinct : ∀ i j, Nonempty (G i ≃* G j) → i = j)
    (hundoubled : ∀ (i : Fin m) (H : FiniteGrp.{0}), ¬ Nonempty (H × C2 ≃* G i))
    (hout : ∀ (i : Fin m) (H : FiniteGrp.{0}), Nonempty (G i ≃* H) →
      ¬ Higman.HasCentralElementarySquares H) :
    m + (classesWith (fun H => Higman.HasCentralElementarySquares H) (2 ^ n) \
        (doubleClass '' (cls '' {H : FiniteGrp.{0} | Nat.card H = 2 ^ (n - 1)}))).ncard ≤
      g (2 ^ n) - g (2 ^ (n - 1)) := by
  let F (i : Fin m) := cls (G i)
  let S := classesWith (fun H => Higman.HasCentralElementarySquares H) (2 ^ n) \
    (doubleClass '' (cls '' {H : FiniteGrp.{0} | Nat.card H = 2 ^ (n - 1)}))
  have hF : Function.Injective F := fun i j h => hdistinct i j ((cls_eq_iff _ _).mp h)
  have hsub₁ : Set.range F ⊆ Higman.outsideDoubleClasses n := by
    rintro x ⟨i, rfl⟩
    refine ⟨⟨G i, hG i, rfl⟩, ?_⟩
    rintro ⟨_, ⟨H, _, rfl⟩, heq⟩
    rw [doubleClass_cls, cls_eq_iff] at heq
    exact hundoubled i H heq
  have hsub₂ : S ⊆ Higman.outsideDoubleClasses n := by
    rintro x ⟨⟨H, ⟨hH, _⟩, rfl⟩, hnot⟩
    exact ⟨⟨H, hH, rfl⟩, hnot⟩
  have hdis : Disjoint (Set.range F) S := by
    rw [Set.disjoint_left]
    rintro x ⟨i, rfl⟩ ⟨⟨H, ⟨_, hp⟩, heq⟩, _⟩
    exact hout i H ((cls_eq_iff _ _).mp heq.symm) hp
  have hfin := Higman.outsideDoubleClasses_finite n
  have hbound := Set.ncard_le_ncard (Set.union_subset hsub₁ hsub₂) hfin
  have hcard : (Set.range F).ncard = m := by
    rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hF, Nat.card_fin]
  rw [Set.ncard_union_eq hdis (Set.finite_range F) (hfin.subset hsub₂), hcard,
    Higman.ncard_outsideDoubleClasses n hn] at hbound
  exact hbound

end Erdos1160

/-- info: 'Erdos1160.witnesses_add_class_two_retained_le_dyadic_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.witnesses_add_class_two_retained_le_dyadic_gap
