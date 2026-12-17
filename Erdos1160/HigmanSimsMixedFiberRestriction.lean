module

public import Erdos1160.HigmanSimsCyclicMixedSlices
public import Erdos1160.SimsSelectedRelationCount

/-!
# Counting distinct mixed arrays by their selected entries
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

/-- Recovery may use different quotient groups for each pair of
realizations. The selected thresholds and digit alphabet are common. -/
theorem card_simsMixedArrayFiber_le_of_pairwise_recovery
    {s r : ℕ} {D : Type*} [Finite D]
    (M : Set (Fin s → Fin r → D)) (b : Fin r → Fin s) (d : Fin s → ℕ)
    (hd : ∀ k, d k ≤ r) (horder : ∀ k j, k ≤ b j ↔ d k ≤ j.val)
    (hrecover : ∀ X Y : M, (∀ k j, k ≤ b j → X.val k j = Y.val k j) →
      ∀ k j, X.val k j = Y.val k j) :
    Nat.card M ≤ Nat.card D ^ (∑ k, (r - d k)) := by
  let S := {p : Fin s × Fin r // d p.1 ≤ p.2.val}
  let restrict (X : M) (p : S) := X.val p.val.1 p.val.2
  have hinj : Function.Injective restrict := by
    intro X Y h
    apply Subtype.ext
    funext k j
    exact hrecover X Y (fun u v huv => congrFun h ⟨(u, v), (horder u v).mp huv⟩) k j
  calc
    Nat.card M ≤ Nat.card (S → D) := Nat.card_le_card_of_injective restrict hinj
    _ = Nat.card D ^ (∑ k, (r - d k)) := by
      rw [Nat.card_fun]
      exact congrArg (Nat.card D ^ ·) (card_simsSelectedRelations d hd)

/-- On one comparison, the three cyclic mixed terms force equality of all
bounded cells once the retained cells agree. The characters may be the
ones from the actual next-cut kernels of the two charts. -/
theorem simsMixedArray_eq_of_cyclicSlices
    {s r : ℕ} {D W A : Type*} [Group W] [CommGroup A]
    (U V : Fin s → Fin r → D) (B : Fin s → Fin s → W) (a b : Fin r → Fin s)
    (hab : ∀ j, a j < b j)
    (hgen : Subgroup.closure (Set.range fun j => B (a j) (b j)) = ⊤)
    (δ : Fin s → W →* A)
    (hcyc : ∀ a b k, δ k (B a b) * δ a (B b k) * δ b (B k a) = 1)
    (hread : ∀ k j, δ k (B (a j) (b j)) = 1 ↔ U k j = V k j)
    (hselected : ∀ k j, k ≤ b j → U k j = V k j) :
    ∀ k j, U k j = V k j := by
  let C (i j : Fin s) : Additive W := Additive.ofMul (B i j)
  have hC : AddSubgroup.closure (Set.range fun j => C (a j) (b j)) = ⊤ := by
    change AddSubgroup.closure (Additive.toMul ⁻¹' Set.range (fun j => B (a j) (b j))) = ⊤
    rw [← Subgroup.toAddSubgroup_closure, hgen]
    rfl
  have hzero := simsMixed_eq_zero_of_selected C (fun k => (δ k).toAdditive) a b hab hC
    (fun k j hk => congrArg Additive.ofMul ((hread k j).mpr (hselected k j hk)))
    (fun k j _ => congrArg Additive.ofMul (hcyc (a j) (b j) k))
  exact fun k j => (hread k j).mp (congrArg Additive.toMul (hzero k (C (a j) (b j))))

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.card_simsMixedArrayFiber_le_of_pairwise_recovery' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_simsMixedArrayFiber_le_of_pairwise_recovery
