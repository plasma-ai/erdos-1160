module

public import Erdos1160.HigmanClassTwoCount
public import Erdos1160.PowerMonotone

/-!
# Central elementary squares and adjoining a factor of order two

If a doubled group has central elementary squares, its source group has
the same property. Thus only source classes with the property can overlap
a family of classes with central elementary squares.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory

namespace Erdos1160.Higman

/-- A group embedded in a group with central elementary squares has central elementary squares. -/
theorem hasCentralElementarySquares_of_injective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Injective f) (h : HasCentralElementarySquares H) :
    HasCentralElementarySquares G := by
  let S := Subgroup.closure (Set.range fun g : G => g ^ 2)
  let T := Subgroup.closure (Set.range fun g : H => g ^ 2)
  have hmap : S ≤ T.comap f := by
    rw [Subgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    change f (x ^ 2) ∈ T
    rw [map_pow]
    exact Subgroup.subset_closure ⟨f x, rfl⟩
  refine ⟨?_, ?_⟩
  · intro x hx
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply hf
    rw [map_mul, map_mul]
    exact Subgroup.mem_center_iff.mp (h.1 (hmap hx)) (f y)
  · intro x
    apply Subtype.ext
    change x.val ^ 2 = 1
    apply hf
    rw [map_pow, map_one]
    exact congrArg Subtype.val (h.2 ⟨f x.val, hmap x.property⟩)

/-- The number of classes with central elementary squares outside the doubled
image is at least the difference of the two counts with the same property. -/
theorem central_square_count_sub_le_classes_outside_double (n : ℕ) :
    gWith (fun G : FiniteGrp.{0} => HasCentralElementarySquares G) (2 * n) -
      gWith (fun G : FiniteGrp.{0} => HasCentralElementarySquares G) n ≤
      (classesWith (fun G : FiniteGrp.{0} => HasCentralElementarySquares G) (2 * n) \
        (doubleClass '' (cls '' {G : FiniteGrp.{0} | Nat.card G = n}))).ncard := by
  let P (G : FiniteGrp.{0}) := HasCentralElementarySquares G
  let W := doubleClass '' (cls '' {G : FiniteGrp.{0} | Nat.card G = n})
  let S := classesWith P (2 * n)
  let T := classesWith P n
  have hsub : S ∩ W ⊆ doubleClass '' T := by
    rintro _ ⟨⟨H, ⟨-, hH⟩, h₁⟩, z, ⟨G, hG, rfl⟩, h₂⟩
    have h : cls (FiniteGrp.of (G × C2)) = cls H :=
      (doubleClass_cls G).symm.trans (h₂.trans h₁.symm)
    obtain ⟨e⟩ := (cls_eq_iff _ _).mp h
    let f := e.toMonoidHom.comp (MonoidHom.inl G C2)
    have hf : Function.Injective f := by
      intro x y he
      exact congrArg Prod.fst (e.injective he)
    exact ⟨cls G, ⟨G, ⟨hG, hasCentralElementarySquares_of_injective f hf hH⟩, rfl⟩, h₂⟩
  have hle : (S ∩ W).ncard ≤ T.ncard := calc
    _ ≤ (doubleClass '' T).ncard :=
      Set.ncard_le_ncard hsub ((classesWith_finite P n).image _)
    _ ≤ T.ncard := Set.ncard_image_le (hs := classesWith_finite P n)
  have hsum := Set.ncard_inter_add_ncard_sdiff_eq_ncard S W (classesWith_finite P (2 * n))
  change S.ncard - T.ncard ≤ (S \ W).ncard
  omega

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.central_square_count_sub_le_classes_outside_double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.central_square_count_sub_le_classes_outside_double
