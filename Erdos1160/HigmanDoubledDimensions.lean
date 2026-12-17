module

public import Erdos1160.HigmanClassTwoCount
public import Erdos1160.PowerMonotone

/-!
# The dimensions of doubled Higman groups

Removing a direct factor of order two lowers the first coordinate dimension
by one and preserves the square-generated subgroup.
-/

@[expose] public section

open Finset CategoryTheory

namespace Erdos1160.Higman

private theorem c2_square (x : C2) : x ^ 2 = 1 := by
  revert x
  decide

private theorem map_square_closure_prod_inl (G : Type) [Group G] :
    (Subgroup.closure (Set.range fun x : G => x ^ 2)).map (MonoidHom.inl G C2) =
      Subgroup.closure (Set.range fun x : G × C2 => x ^ 2) := by
  rw [MonoidHom.map_closure]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨(y, 1), Prod.ext rfl (one_pow _)⟩
  · rintro ⟨⟨y, a⟩, rfl⟩
    exact ⟨y ^ 2, ⟨y, rfl⟩, Prod.ext rfl (c2_square a).symm⟩

/-- A spanning Higman group that is a double comes from a spanning group
with one fewer first coordinate and the same second coordinate dimension. -/
theorem exists_higman_factor_of_double {G : Type} [Group G] [Finite G] {d k : ℕ}
    {b : Idx d → Fin k → ZMod 2} (hb : Spans b) (e : G × C2 ≃* HG b) :
    ∃ c : Idx (d - 1) → Fin k → ZMod 2, Spans c ∧ Nonempty (HG c ≃* G) := by
  let f := e.toMonoidHom.comp (MonoidHom.inl G C2)
  have hf : Function.Injective f := fun _ _ h =>
    congrArg Prod.fst (e.injective h)
  have hm : (Subgroup.closure (Set.range fun x : G => x ^ 2)).map f =
      Subgroup.closure (Set.range fun x : HG b => x ^ 2) := by
    rw [← Subgroup.map_map, map_square_closure_prod_inl, map_square_closure_eq]
  have hmem {x : G} (hx : x ∈ Subgroup.closure (Set.range fun x : G => x ^ 2)) :
      f x ∈ Subgroup.closure (Set.range fun x : HG b => x ^ 2) :=
    hm ▸ ⟨x, hx, rfl⟩
  have hH := hasCentralElementarySquares_HG b
  have hc : Subgroup.closure (Set.range fun x : G => x ^ 2) ≤ Subgroup.center G := by
    intro x hx
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply hf
    simpa only [map_mul] using (Subgroup.mem_center_iff.mp (hH.1 (hmem hx))) (f y)
  have hs (x : Subgroup.closure (Set.range fun x : G => x ^ 2)) : x ^ 2 = 1 := by
    apply Subtype.ext
    apply hf
    have he := congrArg Subtype.val (hH.2 ⟨f x.val, hmem x.property⟩)
    simpa only [map_pow, map_one, Subgroup.coe_pow, Subgroup.coe_one] using he
  obtain ⟨d', k', c, hc, ⟨u⟩⟩ := exists_spanning_higman_of_central_squares hc hs
  have hcard := Nat.card_congr
    ((Subgroup.closure (Set.range fun x : G => x ^ 2)).equivMapOfInjective f hf).toEquiv
  rw [hm] at hcard
  have hmap' := Nat.card_congr
    ((Subgroup.closure (Set.range fun x : HG c => x ^ 2)).equivMapOfInjective
      u.toMonoidHom u.injective).toEquiv
  rw [map_square_closure_eq u, card_square_closure_HG hc, hcard, card_square_closure_HG hb] at hmap'
  have hk : k' = k := Nat.pow_right_injective (by decide : 1 < 2) hmap'
  subst k'
  have hwhole := Nat.card_congr ((u.prodCongr (MulEquiv.refl C2)).trans e).toEquiv
  rw [Nat.card_prod, card_HG, card_HG, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
    ← pow_succ] at hwhole
  have hd' := Nat.pow_right_injective (by decide : 1 < 2) hwhole
  have hd : d' = d - 1 := by omega
  subst d'
  exact ⟨c, hc, ⟨u⟩⟩

open Classical in
/-- Within fixed Higman dimensions, doubled classes are at most the class
count at the smaller first coordinate dimension. -/
theorem card_doubled_higman_classes_le (d k : ℕ) (n : ℕ) :
    ((↑((spanning d k).image (hclass d k)) : Set _) ∩
      doubleClass '' (cls '' {G : FiniteGrp.{0} | Nat.card G = n})).ncard ≤
        #((spanning (d - 1) k).image (hclass (d - 1) k)) := by
  let F := (spanning (d - 1) k).image (hclass (d - 1) k)
  have hsub : ((↑((spanning d k).image (hclass d k)) : Set _) ∩
      doubleClass '' (cls '' {G : FiniteGrp.{0} | Nat.card G = n})) ⊆
        doubleClass '' (↑F : Set _) := by
    rintro x ⟨hx, y, ⟨G, -, rfl⟩, heq⟩
    obtain ⟨b, hb, rfl⟩ := mem_image.mp (mem_coe.mp hx)
    rw [doubleClass_cls, hclass, cls_eq_iff] at heq
    obtain ⟨c, hc, ⟨u⟩⟩ := exists_higman_factor_of_double (by simpa [spanning] using hb) heq.some
    refine ⟨cls G, mem_coe.mpr (mem_image.mpr ⟨c, by simpa [spanning] using hc, ?_⟩), ?_⟩
    · exact (cls_eq_iff _ _).mpr ⟨u⟩
    · exact (doubleClass_cls G).trans ((cls_eq_iff _ _).mpr heq)
  have hfinite := F.finite_toSet
  exact ((Set.ncard_le_ncard hsub (hfinite.image _)).trans
    (Set.ncard_image_le hfinite)).trans_eq (Set.ncard_coe_finset F)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.card_doubled_higman_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_doubled_higman_classes_le
