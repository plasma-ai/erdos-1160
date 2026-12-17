module

public import Mathlib.GroupTheory.Sylow
import Erdos1160.SylowCore
import Mathlib.GroupTheory.Perm.Sign

/-! # Equal suborbits of prime degree for a group of order 148 -/

@[expose] public section

open MulAction Subgroup Equiv

namespace Erdos1160

private theorem equiv_orbit_of_stabilizer {H X : Type*} [Group H] [MulAction H X]
    (D : Subgroup H) (v : X) (hD : D = stabilizer H v) :
    ∃ e : H ⧸ D ≃ orbit H v, ∀ g : H, ∀ y, (e (g • y) : X) = g • (e y : X) := by
  subst D
  exact ⟨(orbitEquivQuotientStabilizer H v).symm, ofQuotientStabilizer_smul H v⟩

theorem order148_orbit_copies {H B : Type*} [Group H] [Finite H] [Finite B] [MulAction H B]
    (hH : Nat.card H = 148) (hB : Nat.card B = 111) (hsub : ∀ u : B, Nat.card (orbit H u) = 37) :
    ∃ D : Subgroup H, Nat.card (H ⧸ D) = 37 ∧
      ∃ e : Fin 3 × (H ⧸ D) ≃ B, ∀ g : H, ∀ i y, e (i, g • y) = g • e (i, y) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let D : Sylow 2 H := default
  obtain ⟨hD, hidx⟩ := sylow_card_index_of_card_eq_prime_pow_mul D (a := 2) (k := 37) hH (by decide)
  have hY : Nat.card (H ⧸ D.toSubgroup) = 37 := hidx
  let I := orbitRel.Quotient H B
  let Y := H ⧸ D.toSubgroup
  have hrep (q : I) : ∃ e : Y ≃ orbit H q.out,
      ∀ g : H, ∀ y, (e (g • y) : B) = g • (e y : B) := by
    obtain ⟨v, hv⟩ := D.isPGroup'.nonempty_fixed_point_of_prime_not_dvd_card (orbit H q.out)
      (by rw [hsub]; decide)
    have hdv : D.toSubgroup ≤ stabilizer H (v : B) := by
      intro g hg
      exact congrArg Subtype.val (hv (⟨g,hg⟩ : D))
    have hstab := (stabilizer H (v : B)).card_mul_index
    rw [index_stabilizer, hH] at hstab
    change Nat.card (stabilizer H (v : B)) * Nat.card (orbit H (v : B)) = 148 at hstab
    rw [hsub] at hstab
    have heq := eq_of_le_of_card_ge hdv (by omega)
    obtain ⟨e, he⟩ := equiv_orbit_of_stabilizer D.toSubgroup (v : B) heq
    have hs : orbit H (v : B) = orbit H q.out := orbit_eq_iff.mpr v.property
    refine ⟨e.trans (Set.equivOfEq hs), ?_⟩
    intro g u
    exact he g u
  choose f hf using hrep
  let e : I × Y ≃ B :=
    (Equiv.sigmaEquivProdOfEquiv (fun q : I => (f q).symm)).symm.trans
      (selfEquivSigmaOrbits H B).symm
  have he (i : I) (y : Y) : e (i,y) = (f i y : B) := rfl
  have hI : Nat.card I = 3 := by
    have hh := Nat.card_congr e
    rw [Nat.card_prod, hB, show Nat.card Y = 37 from hY] at hh
    omega
  let j : Fin 3 ≃ I := (Finite.equivFinOfCardEq hI).symm
  refine ⟨D.toSubgroup, hY, (j.prodCongr (Equiv.refl Y)).trans e, ?_⟩
  intro g i y
  exact hf (j i) g y

end Erdos1160
