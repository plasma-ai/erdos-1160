module

public import Erdos1160.CentralBinaryRelatorPivot
public import Erdos1160.AbelianProductQuotient
public import Erdos1160.FrattiniCoordinates
import Erdos1160.CentralPrimeSubgroup
public import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! # Presentations of binary groups from their abelianizations -/

@[expose] public section

open Subgroup

namespace Erdos1160

private theorem relators_over_binary_quotient {d b : ℕ} {Q : Type} [Group Q] [Finite Q]
    (hQ : Nat.card Q = 2^b) (k : ℕ) {E : Type} [Group E] [Finite E]
    (hE : Nat.card E = 2^(b+k)) (π : E →* Q) (hπ : Function.Surjective π)
    (e : FreeGroup (Fin d) →* E) (he : Function.Surjective e) {J : Type} [Finite J]
    (r : J → FreeGroup (Fin d)) (hr : (π.comp e).ker = normalClosure (Set.range r)) :
    ∃ J' : Type, ∃ _ : Finite J', ∃ r' : J' → FreeGroup (Fin d),
      e.ker = normalClosure (Set.range r') ∧ Nat.card J' = Nat.card J + d*k := by
  induction k generalizing E with
  | zero =>
    have hinj := ((Nat.bijective_iff_surjective_and_card π).mpr
      ⟨hπ, hE.trans hQ.symm⟩).1
    exact ⟨J, inferInstance, r, (MonoidHom.ker_comp_of_injective e π hinj).symm.trans hr, by simp⟩
  | succ k ih =>
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hcard : Nat.card π.ker = 2^(k+1) := by
      apply Nat.mul_right_cancel (m := 2^b) (by positivity)
      rw [← hQ, Subgroup.card_ker_mul_card_of_surjective hπ, hE, hQ, ← pow_add]
      congr 1
      omega
    obtain ⟨Z, hZ, hcent, hker⟩ := exists_central_prime_le_normal (IsPGroup.of_card hE) π.ker
      (hcard ▸ dvd_pow_self 2 (by omega : k+1 ≠ 0))
    let : Z.Normal := normal_of_le_center hcent
    let f := QuotientGroup.mk' Z
    have hf : Function.Surjective f := QuotientGroup.mk'_surjective Z
    let ρ := QuotientGroup.lift Z π hker
    have hρ : Function.Surjective ρ := by
      intro x
      obtain ⟨y, hy⟩ := hπ x
      exact ⟨f y, hy⟩
    have hEZ : Nat.card (E ⧸ Z) = 2^(b+k) := by
      have h := Z.card_mul_index
      rw [hZ, Z.index_eq_card, hE, show b + (k+1) = (b+k)+1 by omega, pow_succ'] at h
      omega
    have hcomp : (ρ.comp (f.comp e)).ker = normalClosure (Set.range r) := hr
    obtain ⟨J', hJ', r₁, hr₁, hsize⟩ := ih hEZ ρ hρ (f.comp e) (hf.comp he) hcomp
    let : Finite J' := hJ'
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' 2 (show 2 ∣ Nat.card Z by rw [hZ])
    have hzZ : zpowers z = (⊤ : Subgroup Z) := by
      apply eq_top_of_card_eq
      rw [Nat.card_zpowers, hz, hZ]
    have hZgen : f.ker = zpowers (z : E) := by
      change f.ker = zpowers (Z.subtype z)
      rw [← MonoidHom.map_zpowers Z.subtype z, hzZ, Subgroup.map_top, Z.range_subtype]
      exact QuotientGroup.ker_mk' _
    obtain ⟨r₂, hr₂⟩ := exists_central_binary_extension_relators e he f (hcent z.property)
      ((Subgroup.orderOf_coe z).trans hz) hZgen r₁ hr₁
    exact ⟨J' ⊕ Fin d, inferInstance, r₂, hr₂, by rw [Nat.card_sum, Nat.card_fin, hsize, Nat.mul_succ, Nat.add_assoc]⟩

private theorem binary_abelian_product_of_rank (A : Type) [CommGroup A] [Finite A]
    {b : ℕ} (hA : Nat.card A = 2^b) :
    ∃ m : Fin (Group.rank A) → ℕ, Nonempty (A ≃* AbelianProduct m) := by
  classical
  obtain ⟨ι, _, a, ha, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite A
  have hprod : ∏ i, a i = 2^b := by
    rw [← hA, Nat.card_congr e.toEquiv, Nat.card_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    let : NeZero (a i) := ⟨by have := ha i; omega⟩
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have heven (i : ι) : 2 ∣ a i := by
    obtain ⟨v, _, hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (show a i ∣ 2^b from hprod ▸ Finset.dvd_prod_of_mem a (Finset.mem_univ i))
    have hv0 : v ≠ 0 := by intro h; have := ha i; simp [h] at hv; omega
    exact hv ▸ dvd_pow_self 2 hv0
  let d := Fintype.card ι
  let σ := Fintype.equivFin ι
  let m (j : Fin d) := a (σ.symm j)
  let T : ((i : ι) → Multiplicative (ZMod (a i))) ≃* AbelianProduct m :=
    { Equiv.piCongrLeft' (fun i => Multiplicative (ZMod (a i))) σ with map_mul' := fun _ _ => rfl }
  let t := e.trans T
  let ψ : AbelianProduct m →* Multiplicative (Fin d → ZMod 2) :=
    { toFun := fun x => Multiplicative.ofAdd fun j =>
        ZMod.castHom (heven (σ.symm j)) (ZMod 2) (Multiplicative.toAdd (x j))
      map_one' := by
        apply Multiplicative.toAdd.injective
        funext j
        exact (ZMod.castHom (heven (σ.symm j)) (ZMod 2)).map_zero
      map_mul' := fun x y => by
        apply Multiplicative.toAdd.injective
        funext j
        exact (ZMod.castHom (heven (σ.symm j)) (ZMod 2)).map_add (Multiplicative.toAdd (x j)) (Multiplicative.toAdd (y j)) }
  have hψ : Function.Surjective ψ := by
    intro x
    choose f hf using fun j : Fin d => ZMod.castHom_surjective (heven (σ.symm j)) (x.toAdd j)
    exact ⟨fun j => Multiplicative.ofAdd (f j), Multiplicative.toAdd.injective (funext hf)⟩
  let : Finite (AbelianProduct m) := Finite.of_equiv A t.toEquiv
  have hl := Group.rank_le_of_surjective (ψ.comp t.toMonoidHom) (hψ.comp t.surjective)
  rw [rank_binary_coordinates] at hl
  have hu : Group.rank A ≤ d := by
    rw [Group.rank_congr t]
    let S := Finset.univ.image (abelianProductGenerator m)
    have hs : (S : Set (AbelianProduct m)) = Set.range (abelianProductGenerator m) := by simp [S]
    have hgen := FreeGroup.lift_surjective_iff_closure_range_eq_top.mp (abelianProductProjection_surjective m)
    exact (Group.rank_le (hs.symm ▸ hgen)).trans (Finset.card_image_le.trans_eq (by simp))
  have hd : d = Group.rank A := le_antisymm hl hu
  exact hd ▸ ⟨m, ⟨t⟩⟩

private theorem card_abelian_product_relators (d : ℕ) :
    Nat.card (Fin d ⊕ AbelianProductPair d) = (d+1).choose 2 := by
  let e : AbelianProductPair d ≃ Σ j : Fin d, Fin j.val :=
    { toFun := fun p => ⟨p.val.2, ⟨p.val.1.val, p.property⟩⟩
      invFun := fun ⟨j, i⟩ => ⟨(⟨i.val, i.isLt.trans j.isLt⟩, j), i.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_sum, Nat.card_fin, Nat.card_congr e, Nat.card_sigma]
  simp only [Nat.card_fin, Nat.choose_two_right, ← Finset.sum_range_id]
  rw [Finset.sum_range_succ, Nat.add_comm, Fin.sum_univ_eq_sum_range (fun j => j) d]

/-- A binary group of order two to the power u and abelianization of order
two to the power b has a presentation with one commutator per generator for
each of the u-b binary layers, in addition to its abelianization relators. -/
theorem exists_binary_abelianization_relators {G : Type} [Group G] [Finite G] {u b : ℕ}
    (hG : Nat.card G = 2^u) (hA : Nat.card (Abelianization G) = 2^b) :
    ∃ J : Type, ∃ _ : Finite J, ∃ e : FreeGroup (Fin (Group.rank G)) →* G, Function.Surjective e ∧
      ∃ r : J → FreeGroup (Fin (Group.rank G)), e.ker = normalClosure (Set.range r) ∧
        Nat.card J = (Group.rank G + 1).choose 2 + Group.rank G * (u-b) := by
  classical
  let π : G →* Abelianization G := Abelianization.of
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective (commutator G)
  let : Finite (Abelianization G) := Finite.of_surjective π hπ
  obtain ⟨v⟩ := frattini_binary_coordinates (IsPGroup.of_card hG)
  have hc := Abelianization.commutator_subset_ker (v.toMonoidHom.comp (QuotientGroup.mk' (frattini G)))
  rw [MonoidHom.ker_comp_of_injective _ _ v.injective, QuotientGroup.ker_mk'] at hc
  have hd : Group.rank G = Group.rank (Abelianization G) :=
    rank_eq_rank_quotient_of_le_frattini _ hc
  obtain ⟨m, ⟨t⟩⟩ : ∃ m : Fin (Group.rank G) → ℕ, Nonempty (Abelianization G ≃* AbelianProduct m) := by
    rw [hd]
    exact binary_abelian_product_of_rank (Abelianization G) hA
  let q := t.symm.toMonoidHom.comp (abelianProductProjection m)
  have hq := t.symm.surjective.comp (abelianProductProjection_surjective m)
  let x (i : Fin (Group.rank G)) := (hπ (q (FreeGroup.of i))).choose
  let e := FreeGroup.lift x
  have hcomp : π.comp e = q := by
    apply FreeGroup.ext_hom
    intro i
    change π (FreeGroup.lift x (FreeGroup.of i)) = q (FreeGroup.of i)
    rw [FreeGroup.lift_apply_of]
    exact (hπ _).choose_spec
  have he : Function.Surjective e := by
    have hmap : e.range.map π = ⊤ := by
      rw [← MonoidHom.range_comp, hcomp, MonoidHom.range_eq_top.mpr hq]
    have hsup : e.range ⊔ π.ker = ⊤ := by
      have h := congrArg (Subgroup.comap π) hmap
      rwa [Subgroup.comap_map_eq, Subgroup.comap_top] at h
    apply MonoidHom.range_eq_top.mp
    exact frattini_nongenerating (top_unique (hsup ▸ sup_le_sup_left ((Abelianization.ker_of G) ▸ hc) _))
  have hb : b ≤ u := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    (hA ▸ hG ▸ Nat.card_le_card_of_surjective π hπ)
  have hr : (π.comp e).ker = normalClosure (Set.range (abelianProductRelator m)) := by
    rw [hcomp, MonoidHom.ker_comp_of_injective _ _ t.symm.injective]
    exact (abelianProduct_normalClosure_relators m).symm
  obtain ⟨J, hJ, r, hker, hsize⟩ := relators_over_binary_quotient hA (u-b)
    (by rwa [Nat.add_sub_of_le hb]) π hπ e he (abelianProductRelator m) hr
  exact ⟨J, hJ, e, he, r, hker, by rw [hsize, card_abelian_product_relators]⟩

end Erdos1160

/-- info: 'Erdos1160.exists_binary_abelianization_relators' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_binary_abelianization_relators
