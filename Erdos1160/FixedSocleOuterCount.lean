module

public import Erdos1160.Classes
public import Erdos1160.InnerAutomorphismQuotient
public import Erdos1160.RadicalFreeSocle
public import Mathlib.Data.Nat.Factors
public import Mathlib.GroupTheory.Rank

import all Erdos1160.FullIndexPrimeSylowCount
import all Erdos1160.PrimeCubeQuotientCover

/-!
# Radical-free groups with a fixed socle

The image of socle conjugation contains the inner automorphisms. Under the
correspondence for the outer quotient, this image is the preimage of a
subgroup of the outer automorphism group.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- The group of automorphisms modulo inner automorphisms. -/
abbrev OuterAutomorphismGroup (S : Type*) [Group S] :=
  MulAut S ⧸ (MulAut.conj (G := S)).range

/-- The quotient map from automorphisms to outer automorphisms. -/
abbrev outerAutomorphismProjection (S : Type*) [Group S] :
    MulAut S →* OuterAutomorphismGroup S :=
  QuotientGroup.mk' (MulAut.conj (G := S)).range

instance outerAutomorphismGroup_finite (S : Type*) [Group S] [Finite S] :
    Finite (OuterAutomorphismGroup S) := by
  let : Finite (MulAut S) :=
    Finite.of_injective (fun a : MulAut S => (a : S → S)) DFunLike.coe_injective
  exact Finite.of_surjective _ (QuotientGroup.mk'_surjective (MulAut.conj (G := S)).range)

/-- A radical-free group is the preimage of an outer subgroup of its socle.
Its quotient by the socle is isomorphic to that outer subgroup. -/
theorem exists_outer_subgroup_model_of_socle {G S : Type*} [Group G] [Finite G] [Group S]
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥)
    (e : socle G ≃* S) :
    ∃ U : Subgroup (OuterAutomorphismGroup S),
      Nonempty (G ≃* U.comap (outerAutomorphismProjection S)) ∧
        Nonempty (G ⧸ socle G ≃* U) := by
  let I := (MulAut.conj (G := S)).range
  let π := outerAutomorphismProjection S
  let f : G →* MulAut S := (MulAut.congr e).toMonoidHom.comp (MulAut.conjNormal (H := socle G))
  have hf : Function.Injective f :=
    (MulAut.congr e).injective.comp (socle_conjugation_injective_of_radical_free hrad)
  have hconj : f.comp (socle G).subtype = (MulAut.conj (G := S)).comp e.toMonoidHom := by
    apply MonoidHom.ext
    intro x
    apply MulEquiv.ext
    intro y
    change MulAut.congr e (MulAut.conjNormal (H := socle G) (x : G)) y = MulAut.conj (e x) y
    rw [MulAut.conjNormal_val]
    simp [MulAut.congr_apply, MulAut.conj_apply]
  have hI : (socle G).map f = I := by
    rw [← (socle G).range_subtype, ← MonoidHom.range_comp, hconj, MonoidHom.range_comp,
      MonoidHom.range_eq_top.mpr e.surjective, Subgroup.map_top]
  have hIle : I ≤ f.range := hI ▸ (socle G).map_le_range f
  let U := (π.comp f).range
  have hU : U = f.range.map π := MonoidHom.range_comp _ _
  have hpull : U.comap π = f.range := by
    rw [hU, QuotientGroup.comap_map_mk' I f.range, sup_eq_right.mpr hIle]
  have hπ : π.ker = I := QuotientGroup.ker_mk' I
  have hker : (π.comp f).ker = socle G := by
    rw [← MonoidHom.comap_ker, hπ, ← hI, Subgroup.comap_map_eq_self_of_injective hf]
  exact ⟨U, ⟨(MonoidHom.ofInjective hf).trans (MulEquiv.subgroupCongr hpull.symm)⟩,
    ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivRange (π.comp f))⟩⟩

/-- The group has trivial solvable radical and socle isomorphic to `S`. -/
def HasRadicalFreeSocleType (S : Type) [Group S] (G : FiniteGrp.{0}) : Prop :=
  (∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) ∧ Nonempty (socle G ≃* S)

/-- Padded generator tuples for the outer subgroups of the required order
count the groups of order `n` with fixed socle type. -/
theorem gWith_radical_free_of_socle_le_outer_tuples (S : Type) [Group S] [Finite S]
    (n r : ℕ) (hr : ∀ U : Subgroup (OuterAutomorphismGroup S),
      Nat.card U = n / Nat.card S → Group.rank U ≤ r) :
    gWith (HasRadicalFreeSocleType S) n ≤ Nat.card (OuterAutomorphismGroup S) ^ r := by
  classical
  let : Finite (MulAut S) :=
    Finite.of_injective (fun a : MulAut S => (a : S → S)) DFunLike.coe_injective
  let π := outerAutomorphismProjection S
  let model (t : Fin r → OuterAutomorphismGroup S) :=
    cls (FiniteGrp.of ((Subgroup.closure (Set.range t)).comap π))
  have hcover : classesWith (HasRadicalFreeSocleType S) n ⊆ Set.range model := by
    rintro _ ⟨G, ⟨hG, hrad, ⟨e⟩⟩, rfl⟩
    obtain ⟨U, ⟨eG⟩, ⟨eU⟩⟩ := exists_outer_subgroup_model_of_socle hrad e
    have hUcard : Nat.card U = n / Nat.card S := by
      rw [← Nat.card_congr eU.toEquiv, ← (socle G).index_eq_card,
        (socle G).index_eq_card_div, hG, Nat.card_congr e.toEquiv]
    obtain ⟨t, ht⟩ := exists_tuple_subgroup_of_rank_le U (hr U hUcard)
    refine ⟨t, ?_⟩
    change cls (FiniteGrp.of ((Subgroup.closure (Set.range t)).comap π)) = cls G
    rw [ht]
    exact ((cls_eq_iff G _).mpr ⟨eG⟩).symm
  calc
    _ ≤ (Set.range model).ncard := Set.ncard_le_ncard hcover (Set.finite_range model)
    _ ≤ Nat.card (Fin r → OuterAutomorphismGroup S) :=
      Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = _ := by rw [Nat.card_fun, Nat.card_fin]

/-- Prime factors of the outer subgroup order bound the required tuple length. -/
theorem gWith_radical_free_of_socle_le_outer_prime_factor_tuples
    (S : Type) [Group S] [Finite S] (n : ℕ) :
    gWith (HasRadicalFreeSocleType S) n ≤
      Nat.card (OuterAutomorphismGroup S) ^ (n / Nat.card S).primeFactorsList.length := by
  apply gWith_radical_free_of_socle_le_outer_tuples
  intro U hU
  simpa only [hU] using rank_le_prime_factor_length U

end Erdos1160

/-- info: 'Erdos1160.exists_outer_subgroup_model_of_socle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_outer_subgroup_model_of_socle

/-- info: 'Erdos1160.gWith_radical_free_of_socle_le_outer_tuples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_radical_free_of_socle_le_outer_tuples

/-- info: 'Erdos1160.gWith_radical_free_of_socle_le_outer_prime_factor_tuples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_radical_free_of_socle_le_outer_prime_factor_tuples
