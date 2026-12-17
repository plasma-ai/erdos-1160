module

public import Erdos1160.TerminalSolvableSubgroupActions
import Mathlib.Algebra.Group.Action.Sigma

/-! # Faithful terminal actions from a family of coset spaces -/

@[expose] public section

namespace Erdos1160

/-- A solvable intersection of stabilizers suffices for faithfulness on their disjoint
coset spaces. Individual stabilizers may be nonsolvable. -/
theorem terminalPermutationDegree_of_solvable_intersection (G : FiniteGrp.{0}) {ι : Type} [Fintype ι]
    (H : ι → Subgroup (G ⧸ solvableRadical G)) [Group.IsSolvable (⨅ i, H i : Subgroup _)] :
    HasTerminalPermutationDegree (∑ i, (H i).index) (FiniteGrp.of (G ⧸ solvableRadical G)) := by
  classical
  let D := G ⧸ solvableRadical G
  let X := Σ i, D ⧸ H i
  let f := MulAction.toPermHom D X
  have hk : f.ker ≤ ⨅ i, H i := by
    apply le_iInf
    intro i
    refine le_trans ?_ (H i).normalCore_le
    rw [(H i).normalCore_eq_ker]
    intro x hx
    change f x = 1 at hx
    apply Equiv.ext
    intro y
    exact (@sigma_mk_injective ι (fun j => D ⧸ H j) i) (Equiv.congr_fun hx (Sigma.mk i y))
  let : Group.IsSolvable f.ker := Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hk)
  have hb : f.ker = ⊥ := quotient_solvableRadical_no_solvable_normal_subgroup G _ inferInstance inferInstance
  have hx : Nat.card X = ∑ i, (H i).index := by
    change Nat.card (Σ i, D ⧸ H i) = _
    rw [Nat.card_sigma]
    exact Finset.sum_congr rfl fun i _ => (H i).index_eq_card.symm
  let e := (Finite.equivFin X).trans (finCongr hx)
  exact ⟨e.permCongrHom.toMonoidHom.comp f, e.permCongrHom.injective.comp ((MonoidHom.ker_eq_bot_iff f).mp hb)⟩

/-- Solvable intersections give a sufficient test in terms of the sum of subgroup indices. -/
theorem hasAffordableTerminalPermutation_of_solvable_intersection {m n : ℕ} {G : FiniteGrp.{0}}
    {ι : Type} [Fintype ι] (H : ι → Subgroup (G ⧸ solvableRadical G)) [Group.IsSolvable (⨅ i, H i : Subgroup _)]
    (h : ∑ i, (H i).index ≤ (m - (n.factorization 2 + 1)) / 3) :
    HasAffordableTerminalPermutation m n G :=
  hasAffordableTerminalPermutation_of_third_degree
    (hasTerminalPermutationDegree_mono h (terminalPermutationDegree_of_solvable_intersection G H))

/-- Faithful maps to a product of radical quotients use the sum of the factors' Sylow
two counts. This also applies to subdirect products. -/
theorem terminalPermutationDegree_of_subdirect_quotients {ι : Type} [Fintype ι]
    (G : FiniteGrp.{0}) (E : ι → FiniteGrp.{0})
    (f : (G ⧸ solvableRadical G) →* ∀ i, E i ⧸ solvableRadical (E i)) (hf : Function.Injective f) :
    HasTerminalPermutationDegree (∑ i, Nat.card (Sylow 2 (E i ⧸ solvableRadical (E i))))
      (FiniteGrp.of (G ⧸ solvableRadical G)) := by
  classical
  let k (i : ι) := Nat.card (Sylow 2 (E i ⧸ solvableRadical (E i)))
  choose ρ hρ using fun i : ι => terminalPermutationDegree_sylow_two_count (E i)
  let g : (G ⧸ solvableRadical G) →* ∀ i, Equiv.Perm (Fin (k i)) :=
    { toFun := fun x i => ρ i (f x i)
      map_one' := by
        funext i
        rw [map_one f]
        exact (ρ i).map_one
      map_mul' := by
        intro x y
        funext i
        rw [map_mul f]
        exact (ρ i).map_mul _ _ }
  have hg : Function.Injective g := by
    intro x y hxy
    exact hf (funext fun i => hρ i (congrFun hxy i))
  let σ := Equiv.Perm.sigmaCongrRightHom (fun i => Fin (k i))
  have hx : Nat.card (Σ i, Fin (k i)) = ∑ i, k i := by simp only [Nat.card_sigma, Nat.card_fin]
  let e := (Finite.equivFin (Σ i, Fin (k i))).trans (finCongr hx)
  exact ⟨e.permCongrHom.toMonoidHom.comp (σ.comp g),
    e.permCongrHom.injective.comp (Equiv.Perm.sigmaCongrRightHom_injective.comp hg)⟩

end Erdos1160

/-- info: 'Erdos1160.terminalPermutationDegree_of_solvable_intersection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.terminalPermutationDegree_of_solvable_intersection
