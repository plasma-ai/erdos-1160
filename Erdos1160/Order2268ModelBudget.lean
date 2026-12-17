module

public import Erdos1160.Order2268MatchingBudget
public import Erdos1160.Order2268SimpleReduction
public import Erdos1160.Order2268SubgroupAlphabet
import Erdos1160.OrderEightyOneCount
import Mathlib.Data.Fintype.BigOperators

/-!
# Numerical cost of the order-2268 marked models

The long orbit is specified by a generator of its order-three stabilizer.
Three short orbits are specified by their three order-nine stabilizers.
The base point has at most three orbit representatives as matching targets.
-/

@[expose] public section

open Finset

namespace Erdos1160

theorem card_order2268_cosetData_le (A : Type) [Group A] [Finite A] (hA : Nat.card A = 81) :
    Nat.card (Order2268CosetData A) ≤ 81 + 136 ^ 3 := by
  let : Finite (Subgroup A) := Finite.of_injective (fun K : Subgroup A => (K : Set A)) SetLike.coe_injective
  change Nat.card (A ⊕ (Fin 3 → {H : Subgroup A // Nat.card H = 9})) ≤ _
  rw [Nat.card_sum, hA, Nat.card_fun, Nat.card_fin]
  exact Nat.add_le_add_left (Nat.pow_le_pow_left (card_order_nine_subgroups_of_order_eighty_one_le hA) 3) 81

/-- Each of the two nontrivial possible orbit lengths costs at most the
six bijections of a three-point orbit times the matchings on twenty points. -/
theorem order2268_orbit_matching_arithmetic {h : ℕ} (hh : h = 3 ∨ h = 9) :
    h.factorial * ((26 - 2 * h).factorial /
      (2 ^ ((26 - 2 * h) / 2) * ((26 - 2 * h) / 2).factorial)) ≤
      6 * 654729075 := by
  rcases hh with rfl | rfl <;> decide +kernel

/-- An onto family of marked simple groups with the orbit matching cost
suffices for the full order-2268 count. -/
private theorem simple_le_of_coset_matching_models
    (C : Type 1) [Fintype C] (A : C → FiniteGrp.{0}) (hC : Nat.card C ≤ 15)
    (hA : ∀ c, Nat.card (A c) = 81)
    (T : (c : C) → Order2268CosetData (A c) → Type) [∀ c d, Finite (T c d)]
    (hT : ∀ c d, Nat.card (T c d) ≤ 3 * 28 * (6 * 654729075))
    (model : (c : C) → (d : Order2268CosetData (A c)) → T c d → FiniteGrp.{0})
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 2268 → IsSimpleGroup G →
      ∃ c d t, Nonempty (G ≃* model c d t)) :
    gWith (fun G => IsSimpleGroup G) 2268 ≤ 12451283811325359000 := by
  classical
  let (c : C) : Finite (Subgroup (A c)) := Finite.of_injective
    (fun K : Subgroup (A c) => (K : Set (A c))) SetLike.coe_injective
  let I := Σ c, Σ d : Order2268CosetData (A c), T c d
  let code (i : I) := cls (model i.1 i.2.1 i.2.2)
  have hsub : classesWith (fun G => IsSimpleGroup G) 2268 ⊆ Set.range code := by
    rintro _ ⟨G, ⟨hG, hs⟩, rfl⟩
    obtain ⟨c, d, t, he⟩ := hcover G hG hs
    exact ⟨⟨c, d, t⟩, ((cls_eq_iff G _).mpr he).symm⟩
  have hcard (c : C) : Nat.card (Σ d : Order2268CosetData (A c), T c d) ≤
      (81 + 136 ^ 3) * (3 * 28 * (6 * 654729075)) := by
    let : Fintype (Order2268CosetData (A c)) := Fintype.ofFinite _
    rw [Nat.card_sigma]
    calc
      _ ≤ ∑ _d : Order2268CosetData (A c), 3 * 28 * (6 * 654729075) :=
        sum_le_sum fun d _ => hT c d
      _ = _ * _ := by simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, ← Nat.card_eq_fintype_card]
      _ ≤ _ := Nat.mul_le_mul_right _ (card_order2268_cosetData_le (A c) (hA c))
  have hI : Nat.card I ≤ 12451283811325359000 := by
    change Nat.card (Σ c, Σ d : Order2268CosetData (A c), T c d) ≤ _
    rw [Nat.card_sigma]
    calc
      _ ≤ ∑ _ : C, (81 + 136 ^ 3) * (3 * 28 * (6 * 654729075)) :=
        sum_le_sum fun c _ => hcard c
      _ = _ * _ := by simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, ← Nat.card_eq_fintype_card]
      _ ≤ _ := Nat.mul_le_mul_right ((81 + 136 ^ 3) * (3 * 28 * (6 * 654729075))) hC
  calc
    _ ≤ (Set.range code).ncard := Set.ncard_le_ncard hsub (Set.finite_range _)
    _ ≤ Nat.card I := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ ≤ _ := hI

/-- The simple order-2268 groups covered by the normalized coset matching models. -/
theorem gWith_order2268_simple_le : gWith (fun G => IsSimpleGroup G) 2268 ≤ 12451283811325359000 := by
  classical
  let C := cls '' {G : FiniteGrp.{0} | Nat.card G = 81}
  let : Finite C := (classes_finite 81).to_subtype
  let : Fintype C := Fintype.ofFinite _
  have hrep (c : C) : ∃ R : FiniteGrp.{0}, Nat.card R = 81 ∧ cls R = c.val := c.property
  let A (c : C) := (hrep c).choose
  let model (c : C) (d : Order2268CosetData (A c)) (t : d.MatchingModel) :=
    FiniteGrp.of ↥((MulAction.toPermHom (A c) d.Space).range ⊔ Subgroup.zpowers t.2.val.val)
  apply simple_le_of_coset_matching_models C A (show Nat.card C ≤ 15 from g_eighty_one_le_15)
    (fun c => (hrep c).choose_spec.1) (fun _ d => d.MatchingModel)
    (fun _ d => d.card_matchingModel_le) model
  intro G hG hs
  let : IsSimpleGroup G := hs
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let P : Sylow 3 G := default
  let c : C := ⟨cls (FiniteGrp.of P), FiniteGrp.of P, order2268_sylow_three_card hG P, rfl⟩
  obtain ⟨m⟩ := (cls_eq_iff _ _).mp (hrep c).choose_spec.2
  change A c ≃* P at m
  obtain ⟨d, i, t, ht, he⟩ := Order2268CosetData.exists_matching_model hG P m
  exact ⟨c, d, ⟨i, t, ht⟩, he⟩

/-- The nonsolvable subtotal charged to the exponent-twelve comparison. -/
theorem gWith_order2268_nonsolvable_le :
    gWith (fun G => ¬ Group.IsSolvable G) 2268 ≤ 12451283811325359000 := by
  refine le_trans ?_ gWith_order2268_simple_le
  apply Set.ncard_le_ncard _ (classesWith_finite _ _)
  rintro _ ⟨G, ⟨hG, hn⟩, rfl⟩
  exact ⟨G, ⟨hG, order2268_simple_of_nonsolvable G hG hn⟩, rfl⟩

/-- The complete order-2268 subtotal, including all solvable and all simple groups. -/
theorem g_order2268_le : g 2268 ≤ 12451283906479878138 :=
  (order2268_le_of_simple_count gWith_order2268_simple_le).trans_eq (by decide)

end Erdos1160

/-- info: 'Erdos1160.g_order2268_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order2268_le
