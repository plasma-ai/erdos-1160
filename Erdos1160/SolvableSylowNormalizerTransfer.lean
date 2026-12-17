module

public import Erdos1160.PrimeMatrixActionCount
public import Mathlib.GroupTheory.Solvable

/-!
# Normal Sylow subgroups from an ambient normalizer condition
-/

@[expose] public section

open scoped MatrixGroups Pointwise

namespace Erdos1160

/-- It suffices to check the normalizer condition for solvable subgroups
containing one specified ambient Sylow subgroup of prime order. -/
theorem sylow_normal_of_solvable_subgroup_normalizer_condition
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (U : Sylow p G)
    (hU : Nat.card U = p)
    (hnormalizer : ∀ K : Subgroup G, Group.IsSolvable K → U.toSubgroup ≤ K →
      K ≤ Subgroup.normalizer (U.toSubgroup : Set G))
    (H : Subgroup G) [Group.IsSolvable H] (P : Sylow p H) : P.toSubgroup.Normal := by
  have hp : p.Prime := Fact.out
  let M := P.toSubgroup.map H.subtype
  have hM : IsPGroup p M := P.isPGroup'.map H.subtype
  obtain ⟨S, hMS⟩ := hM.exists_le_sylow
  have hS : Nat.card S = p := (Nat.card_congr (S.equiv U).toEquiv).trans hU
  have hMP : Nat.card P = Nat.card M :=
    Nat.card_congr (P.toSubgroup.equivMapOfInjective H.subtype H.subtype_injective).toEquiv
  have hdiv : Nat.card M ∣ p := hS ▸
    Subgroup.card_dvd_of_injective (Subgroup.inclusion hMS) (Subgroup.inclusion_injective hMS)
  rcases (Nat.dvd_prime hp).mp hdiv with hone | hprime
  · have hbot : P.toSubgroup = ⊥ := P.toSubgroup.eq_bot_of_card_eq (hMP.trans hone)
    rw [hbot]
    infer_instance
  have hEq : M = S.toSubgroup := Subgroup.eq_of_le_of_card_ge hMS (hS.trans hprime.symm).le
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G S U
  let e := MulAut.conj g
  let K := H.map e.toMonoidHom
  let eH := H.equivMapOfInjective e.toMonoidHom e.injective
  let : Group.IsSolvable K :=
    Group.isSolvable_of_isSolvable_injective (f := eH.symm.toMonoidHom) eH.symm.injective
  have hMap : M.map e.toMonoidHom = U.toSubgroup := by
    rw [hEq, ← hg]
    rfl
  have hKU : U.toSubgroup ≤ K := hMap ▸ Subgroup.map_mono (Subgroup.map_subtype_le _)
  let : (U.toSubgroup.subgroupOf K).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hKU).mpr (hnormalizer K inferInstance hKU)
  have hP : P.toSubgroup = (U.toSubgroup.subgroupOf K).comap eH.toMonoidHom := by
    ext x
    change x ∈ P.toSubgroup ↔ e (x : G) ∈ U.toSubgroup
    rw [← hMap]
    constructor
    · intro hx
      exact ⟨x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, he⟩
      have hx : z = x := H.subtype_injective (e.injective he)
      exact hx ▸ hz
  rw [hP]
  infer_instance

/-- The ambient normalizer condition for one subgroup of prime order in
`GL₂(F_p)` gives normal Sylow subgroups in all solvable subgroups. -/
theorem sylow_normal_of_solvable_gl_two_normalizer_condition
    {p : ℕ} [Fact p.Prime] (U : Subgroup (GL (Fin 2) (ZMod p))) (hU : Nat.card U = p)
    (hnormalizer : ∀ K : Subgroup (GL (Fin 2) (ZMod p)),
      Group.IsSolvable K → U ≤ K → K ≤ Subgroup.normalizer (U : Set _))
    (H : Subgroup (GL (Fin 2) (ZMod p))) [Group.IsSolvable H] (P : Sylow p H) :
    P.toSubgroup.Normal := by
  let S : Sylow p (GL (Fin 2) (ZMod p)) := Classical.choice inferInstance
  let V := Multiplicative (Fin 2 → ZMod p)
  let T : Sylow p (MulAut V) := Classical.choice inferInstance
  have hS : Nat.card S = p := by
    rw [S.card_eq_multiplicity, ← Nat.card_congr (primeCoordinateMulAutEquivGL p 2).toEquiv,
      ← T.card_eq_multiplicity]
    simpa using card_sylow_mulAut_prime_coordinates T
  let R : Sylow p (GL (Fin 2) (ZMod p)) :=
    Sylow.ofCard U (hU.trans (hS.symm.trans S.card_eq_multiplicity))
  exact sylow_normal_of_solvable_subgroup_normalizer_condition R hU hnormalizer H P

end Erdos1160

/-- info: 'Erdos1160.sylow_normal_of_solvable_subgroup_normalizer_condition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sylow_normal_of_solvable_subgroup_normalizer_condition

/-- info: 'Erdos1160.sylow_normal_of_solvable_gl_two_normalizer_condition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sylow_normal_of_solvable_gl_two_normalizer_condition
