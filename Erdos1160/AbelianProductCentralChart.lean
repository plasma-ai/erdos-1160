module

public import Erdos1160.AbelianProductQuotient
public import Erdos1160.OrderEightyOneAbelianLifts
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Central charts with a cyclic product quotient

A chosen lift of each cyclic generator gives one relation value for every
power and pair commutator. Each value has a coordinate in the central
subgroup of order three.
-/

@[expose] public section

namespace Erdos1160

/-- Power and commutator coordinates in a central subgroup of order three. -/
abbrev AbelianProductParameters (d : ℕ) := (Fin d ⊕ AbelianProductPair d) → Fin 3

/-- Lifts of the given cyclic generators whose central relation values have prescribed coordinates. -/
def HasAbelianProductChart {d : ℕ} (G : Type*) [Group G] (m : Fin d → ℕ)
    (a : AbelianProductParameters d) : Prop :=
  ∃ (z : G) (π : G →* AbelianProduct m) (x : Fin d → G),
    orderOf z = 3 ∧ (∀ t, Commute z t) ∧ Function.Surjective π ∧
      π.ker = Subgroup.zpowers z ∧ (∀ i, π (x i) = abelianProductGenerator m i) ∧
        ∀ j, FreeGroup.lift x (abelianProductRelator m j) = z ^ (a j : ℕ)

/-- A central subgroup of order three admits a generator usable with every quotient model. -/
theorem central_order_three_generator {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) (hK : Nat.card K = 3) (hcentral : K ≤ Subgroup.center G) :
    ∃ z : G, orderOf z = 3 ∧ (∀ t, Commute z t) ∧ Subgroup.zpowers z = K := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := K) 3 (by rw [hK])
  let z : G := u
  have hz : orderOf z = 3 := (Subgroup.orderOf_coe u).trans hu
  have hzcentral (t : G) : Commute z t :=
    (Subgroup.mem_center_iff.mp (hcentral u.property) t).symm
  have hzpowers : Subgroup.zpowers z = K :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr u.property)
      (by rw [Nat.card_zpowers, hz, hK])
  exact ⟨z, hz, hzcentral, hzpowers⟩

/-- A quotient map to a cyclic product agrees with the presentation map on lifts. -/
theorem abelianProduct_comp_lift {G : Type*} [Group G] {d : ℕ} {m : Fin d → ℕ}
    (π : G →* AbelianProduct m) (x : Fin d → G)
    (hx : ∀ i, π (x i) = abelianProductGenerator m i) :
    π.comp (FreeGroup.lift x) = abelianProductProjection m :=
  FreeGroup.ext_hom _ _ fun i => by
    change π (FreeGroup.lift x (FreeGroup.of i)) =
      FreeGroup.lift (abelianProductGenerator m) (FreeGroup.of i)
    rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, hx]

/-- Each lifted relator gives one coordinate in the cyclic kernel. -/
theorem exists_abelianProduct_parameter {G : Type*} [Group G] {d : ℕ} {m : Fin d → ℕ}
    {z : G} (hz : orderOf z = 3) {π : G →* AbelianProduct m}
    (hker : π.ker = Subgroup.zpowers z) (x : Fin d → G)
    (hx : ∀ i, π (x i) = abelianProductGenerator m i) (j : Fin d ⊕ AbelianProductPair d) :
    ∃ a : Fin 3, FreeGroup.lift x (abelianProductRelator m j) = z ^ (a : ℕ) := by
  have hrel : abelianProductRelator m j ∈ (abelianProductProjection m).ker := by
    rw [← abelianProduct_normalClosure_relators]
    exact Subgroup.subset_normalClosure ⟨j, rfl⟩
  have hval : FreeGroup.lift x (abelianProductRelator m j) ∈ Subgroup.zpowers z := by
    rw [← hker, MonoidHom.mem_ker]
    change (π.comp (FreeGroup.lift x)) (abelianProductRelator m j) = 1
    rw [abelianProduct_comp_lift π x hx]
    exact hrel
  obtain ⟨a, ha⟩ := order81_exists_zpowers_three_word hz hval
  exact ⟨a, ha.symm⟩

/-- An extension by a central subgroup of order three has a chart over any cyclic product model. -/
theorem exists_abelianProduct_chart {G : Type*} [Group G] {d : ℕ} {m : Fin d → ℕ}
    {z : G} (hz : orderOf z = 3) (hcentral : ∀ t, Commute z t) (π : G →* AbelianProduct m)
    (hπ : Function.Surjective π) (hker : π.ker = Subgroup.zpowers z) :
    ∃ a : AbelianProductParameters d, HasAbelianProductChart G m a := by
  classical
  choose x hx using fun i => hπ (abelianProductGenerator m i)
  choose a ha using fun j => exists_abelianProduct_parameter hz hker x hx j
  exact ⟨a, z, π, x, hz, hcentral, hπ, hker, hx, ha⟩

end Erdos1160

/-- info: 'Erdos1160.exists_abelianProduct_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_abelianProduct_chart
