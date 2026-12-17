module

public import Erdos1160.SolvableRadical
public import Mathlib.GroupTheory.Coset.Card

/-!
# Radical quotients after factoring out a solvable normal subgroup
-/

@[expose] public section

namespace Erdos1160

/-- Factoring out a solvable normal subgroup sends the solvable radical onto
the radical of the quotient. -/
theorem solvableRadical_quotient {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [Group.IsSolvable N] :
    solvableRadical (G ⧸ N) = (solvableRadical G).map (QuotientGroup.mk' N) := by
  let π := QuotientGroup.mk' N
  let R := solvableRadical G
  let S := solvableRadical (G ⧸ N)
  change S = R.map π
  apply le_antisymm
  · let : (S.comap π).Normal := (inferInstance : S.Normal).comap π
    let : Group.IsSolvable (S.comap π) := isSolvable_comap_quotient_mk' N S
    calc
      S = (S.comap π).map π :=
        (Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) S).symm
      _ ≤ R.map π := Subgroup.map_mono (le_solvableRadical (S.comap π))
  · let : (R.map π).Normal := (inferInstance : R.Normal).map π (QuotientGroup.mk'_surjective N)
    let : Group.IsSolvable (R.map π) := Group.isSolvable_of_surjective (π.subgroupMap_surjective R)
    exact le_solvableRadical (R.map π)

/-- A finite group and its quotient by a solvable normal subgroup have
isomorphic quotients by their solvable radicals. -/
noncomputable def quotientSolvableRadicalEquiv {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [Group.IsSolvable N] :
    (G ⧸ N) ⧸ solvableRadical (G ⧸ N) ≃* G ⧸ solvableRadical G :=
  (QuotientGroup.quotientMulEquivOfEq (solvableRadical_quotient N)).trans
    (QuotientGroup.quotientQuotientEquivQuotient N (solvableRadical G) (le_solvableRadical N))

end Erdos1160

/-- info: 'Erdos1160.solvableRadical_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.solvableRadical_quotient

/-- info: 'Erdos1160.quotientSolvableRadicalEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.quotientSolvableRadicalEquiv
