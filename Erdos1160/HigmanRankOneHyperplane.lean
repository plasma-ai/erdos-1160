module

public import Erdos1160.HigmanRankOneAlternating
public import Erdos1160.BinaryAlternatingBasis

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

variable {G : Type*} [Group G]

/-- The hyperplane that centralizes the kernel admits quotient lifts with
a fixed symplectic form table for the scalar of their lifted commutators. -/
theorem exists_rankOneHyperplane_lifts {d : ℕ}
    (π : G →* Multiplicative (Fin (d + 1) → ZMod 2)) (hπ : Function.Surjective π)
    (R : Subgroup G) (hR : π.ker = R)
    (hcent : ∀ x : G, (π x).toAdd 0 = 0 → ∀ r : R, Commute x (r : G))
    (Ω : Subgroup R) (hΩ : ∀ r : R, r ∈ Ω ↔ r ^ 2 = 1)
    (τ : Ω →* Multiplicative (ZMod 2)) :
    ∃ t : ℕ, 2 * t ≤ d ∧
      ∃ (b : Module.Basis (Fin d) (ZMod 2) (Fin d → ZMod 2)) (x : Fin d → G),
        (∀ i, (π (x i)).toAdd = Fin.cons 0 (b i)) ∧
        ∀ i j, ∃ q : Ω, ((q : R) : G) = ⁅x i, x j⁆ ∧
          (τ q).toAdd = binaryAlternatingEntry t i.val j.val := by
  subst R
  let R := π.ker
  let f0 : Multiplicative (Fin (d + 1) → ZMod 2) →* Multiplicative (ZMod 2) :=
    { toFun := fun a => Multiplicative.ofAdd (a.toAdd 0)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let fT : Multiplicative (Fin (d + 1) → ZMod 2) →* Multiplicative (Fin d → ZMod 2) :=
    { toFun := fun a => Multiplicative.ofAdd (Fin.tail a.toAdd)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let H := (f0.comp π).ker
  have hRH : R ≤ H := by
    intro x hx
    change f0 (π x) = 1
    change π x = 1 at hx
    rw [hx, map_one]
  let I := inclusion hRH
  let πH := fT.comp (π.comp H.subtype)
  have hH (x : H) : (π (x : G)).toAdd 0 = 0 := congrArg Multiplicative.toAdd x.property
  have hπH (x : H) : (πH x).toAdd = Fin.tail (π (x : G)).toAdd := rfl
  have hs : Function.Surjective πH := by
    intro v
    obtain ⟨x, hx⟩ := hπ (Multiplicative.ofAdd (Fin.cons 0 v.toAdd))
    have hxH : x ∈ H := by
      have hz : (π x).toAdd 0 = 0 := by simp [hx]
      exact congrArg Multiplicative.ofAdd hz
    refine ⟨⟨x, hxH⟩, Multiplicative.toAdd.injective ?_⟩
    rw [hπH, show π ((⟨x, hxH⟩ : H) : G) = _ from hx, toAdd_ofAdd,
      Fin.tail_cons]
  have hKer (x : H) (hx : x ∈ πH.ker) : (x : G) ∈ R := by
    change π (x : G) = 1
    apply Multiplicative.toAdd.injective
    change (π (x : G)).toAdd = 0
    rw [← Fin.cons_self_tail (π (x : G)).toAdd, hH, ← hπH]
    change πH x = 1 at hx
    rw [hx]
    change (@Fin.cons d (fun _ => ZMod 2) 0 (fun _ => 0)) = 0
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> simp
  have hRcent (x : H) (hx : (x : G) ∈ R) : x ∈ center H := by
    apply mem_center_iff.mpr
    intro y
    exact Subtype.ext (hcent (y : G) (hH y) ⟨x, hx⟩).eq
  have hπcent : πH.ker ≤ center H := fun x hx => hRcent x (hKer x hx)
  let A := Ω.map I
  have hAcent : A ≤ center H := by
    rintro _ ⟨r, _, rfl⟩
    exact hRcent (I r) r.property
  have hcR (x y : H) : ((⁅x, y⁆ : H) : G) ∈ R := by
    change π (H.subtype ⁅x, y⁆) = 1
    rw [map_commutatorElement, map_commutatorElement]
    exact (Commute.all _ _).commutator_eq
  have hsR (x : H) : ((x ^ 2 : H) : G) ∈ R := by
    change π (H.subtype (x ^ 2)) = 1
    rw [map_pow, map_pow]
    apply Multiplicative.toAdd.injective
    change (2 : ℕ) • (π (x : G)).toAdd = 0
    funext i
    change (2 : ℕ) • (π (x : G)).toAdd i = 0
    rw [two_nsmul, CharTwo.add_self_eq_zero]
  let S := (⊤ : Subgroup R).map I
  have hScent : S ≤ center H := by
    rintro _ ⟨r, _, rfl⟩
    exact hRcent (I r) r.property
  have hcS (x y : H) : ⁅x, y⁆ ∈ S :=
    ⟨⟨_, hcR x y⟩, mem_top _, Subtype.ext rfl⟩
  have hcA (x y : H) : ⁅x, y⁆ ∈ A := by
    let q : R := ⟨_, hcR x y⟩
    have hq : q ^ 2 = 1 := by
      apply Subtype.ext
      exact congrArg (fun u : H => (u : G))
        (commutator_square_eq_one_of_central_square S hScent hcS x y (hRcent _ (hsR x)))
    exact ⟨q, (hΩ q).2 hq, Subtype.ext rfl⟩
  let E : Ω ≃* A := Subgroup.equivMapOfInjective Ω I (inclusion_injective hRH)
  let L := τ.comp E.symm.toMonoidHom
  have hE (q : A) : I ((E.symm q : Ω) : R) = (q : H) := by
    exact congrArg Subtype.val (E.apply_symm_apply q)
  obtain ⟨B, hB, hb⟩ := exists_scalarAlternatingForm_of_central_quotient πH hs hπcent A hAcent hcA L
  obtain ⟨t, ht, b, hform⟩ := exists_binaryAlternatingBasis d (by simp) B hB
  choose u hu using fun i : Fin d => hs (Multiplicative.ofAdd (b i))
  refine ⟨t, ht, b, fun i => u i, ?_, ?_⟩
  · intro i
    rw [← Fin.cons_self_tail (π (u i : G)).toAdd, hH, ← hπH, hu, toAdd_ofAdd]
  · intro i j
    let q : A := ⟨⁅u i, u j⁆, hcA (u i) (u j)⟩
    refine ⟨E.symm q, ?_, ?_⟩
    · exact congrArg (fun h : H => (h : G)) (hE q)
    · change (L q).toAdd = _
      rw [← hb, hu, hu, toAdd_ofAdd, toAdd_ofAdd, hform]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_rankOneHyperplane_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_rankOneHyperplane_lifts
