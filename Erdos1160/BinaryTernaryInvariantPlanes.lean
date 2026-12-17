module

public import Erdos1160.HigmanGaussianExact
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Prod

/-!
# Invariant planes of a binary automorphism of order three

For a fixed-point-free automorphism, a nonzero vector and its image span
an invariant plane. Each such plane accounts for at most three nonzero
vectors, so dimension four gives at least five invariant planes.
-/

@[expose] public section

open scoped BigOperators

namespace Erdos1160

private instance ternaryInvariantPlaneBinaryPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

private theorem add_self_eq_zero_binary (x : V) : x + x = 0 := by
  rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 by decide, zero_smul]

private theorem rotation_square_eq_add (a : V ≃ₗ[ZMod 2] V) (ha : a ^ 3 = 1)
    (hfix : ∀ x : V, a x = x → x = 0) (x : V) :
    a (a x) = x + a x := by
  have h₃ : a (a (a x)) = x := by
    have h := congrArg (fun e : V ≃ₗ[ZMod 2] V => e x) ha
    simp only [pow_succ, pow_zero, one_mul, LinearEquiv.mul_apply] at h
    exact h
  have hsum : a (x + a x + a (a x)) = x + a x + a (a x) := by
    rw [map_add, map_add, h₃]
    ac_rfl
  exact add_left_cancel ((hfix _ hsum).trans (add_self_eq_zero_binary (x + a x)).symm)

private def orbitPlaneMap (a : V ≃ₗ[ZMod 2] V) (x : V) :
    (ZMod 2 × ZMod 2) →ₗ[ZMod 2] V :=
  (LinearMap.toSpanSingleton (ZMod 2) V x).coprod
    (LinearMap.toSpanSingleton (ZMod 2) V (a x))

private theorem orbitPlaneMap_injective (a : V ≃ₗ[ZMod 2] V)
    (hfix : ∀ x : V, a x = x → x = 0) {x : V} (hx : x ≠ 0) :
    Function.Injective (orbitPlaneMap a x) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [eq_bot_iff]
  rintro ⟨u, v⟩ h
  apply (Submodule.mem_bot (ZMod 2)).mpr
  change u • x + v • a x = 0 at h
  rcases Higman.zmod_two_cases u with rfl | rfl <;>
    rcases Higman.zmod_two_cases v with rfl | rfl
  · rfl
  · have hzero : a x = 0 := by simpa using h
    exact (hx (a.map_eq_zero_iff.mp hzero)).elim
  · exact (hx (by simpa using h)).elim
  · have hzero : x + a x = 0 := by simpa using h
    exact (hx (hfix x (add_left_cancel (hzero.trans (add_self_eq_zero_binary x).symm)))).elim

private theorem orbitPlane_map_eq (a : V ≃ₗ[ZMod 2] V) (ha : a ^ 3 = 1)
    (hfix : ∀ x : V, a x = x → x = 0) (x : V) :
    (orbitPlaneMap a x).range.map a.toLinearMap = (orbitPlaneMap a x).range := by
  apply Submodule.eq_of_le_of_finrank_le
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨⟨u, v⟩, rfl⟩ := LinearMap.mem_range.mp hz
    refine ⟨(v, u + v), ?_⟩
    change v • x + (u + v) • a x = a (u • x + v • a x)
    rw [map_add, map_smul, map_smul, rotation_square_eq_add a ha hfix x]
    simp only [add_smul, smul_add, add_left_comm]
  · rw [a.finrank_map_eq]

private abbrev InvariantPlane (a : V ≃ₗ[ZMod 2] V) :=
  {F : Higman.DimSubspace V 2 // F.val.map a.toLinearMap = F.val}

private def orbitPlane (a : V ≃ₗ[ZMod 2] V) (ha : a ^ 3 = 1)
    (hfix : ∀ x : V, a x = x → x = 0) (x : {x : V // x ≠ 0}) :
    InvariantPlane a :=
  ⟨⟨(orbitPlaneMap a x).range, by
    rw [LinearMap.finrank_range_of_inj (orbitPlaneMap_injective a hfix x.property)]
    simp [Module.finrank_prod]⟩, orbitPlane_map_eq a ha hfix x⟩

private theorem card_nonzero (X : Type*) [Zero X] [Finite X] :
    Nat.card {x : X // x ≠ 0} = Nat.card X - 1 := by
  classical
  let : Fintype X := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := X),
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]

variable [Module.Finite (ZMod 2) V]

private theorem card_orbitPlane_fibre_le (a : V ≃ₗ[ZMod 2] V) (ha : a ^ 3 = 1)
    (hfix : ∀ x : V, a x = x → x = 0) (F : InvariantPlane a) :
    Nat.card {x // orbitPlane a ha hfix x = F} ≤ 3 := by
  let _ : Finite V := Finite.of_equiv _ (Module.finBasis (ZMod 2) V).equivFun.toEquiv.symm
  have hmem (x : {x // orbitPlane a ha hfix x = F}) : (x.val : V) ∈ F.val.val := by
    have hF := congrArg (fun T : InvariantPlane a => T.val.val) x.property
    change (orbitPlaneMap a x.val).range = F.val.val at hF
    rw [← hF]
    exact ⟨(1, 0), by simp [orbitPlaneMap]⟩
  let encode (x : {x // orbitPlane a ha hfix x = F}) : {y : F.val.val // y ≠ 0} :=
    ⟨⟨x.val, hmem x⟩, fun h => x.val.property (congrArg Subtype.val h)⟩
  have hinj : Function.Injective encode := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : {y : F.val.val // y ≠ 0} => (z.val : V)) h
  have hcount := Nat.card_le_card_of_injective encode hinj
  have hFcard : Nat.card F.val.val = 4 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, F.val.property]
    decide +kernel
  rw [card_nonzero, hFcard] at hcount
  exact hcount

/-- A fixed-point-free automorphism of order three on a binary space of
dimension four preserves at least five two-dimensional subspaces. -/
theorem five_le_card_invariant_binary_planes (a : V ≃ₗ[ZMod 2] V)
    (ha : a ^ 3 = 1) (hfix : ∀ x : V, a x = x → x = 0)
    (hd : Module.finrank (ZMod 2) V = 4) :
    5 ≤ Nat.card {F : Higman.DimSubspace V 2 // F.val.map a.toLinearMap = F.val} := by
  classical
  let _ : Finite V := Finite.of_equiv _ (Module.finBasis (ZMod 2) V).equivFun.toEquiv.symm
  let : Finite (Submodule (ZMod 2) V) := Finite.of_injective
    (fun L : Submodule (ZMod 2) V => (L : Set V)) SetLike.coe_injective
  let : Fintype (InvariantPlane a) := Fintype.ofFinite _
  let X := {x : V // x ≠ 0}
  let f : X → InvariantPlane a := orbitPlane a ha hfix
  have hX : Nat.card X = 15 := by
    rw [card_nonzero, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, hd]
    decide +kernel
  have hbound : Nat.card X ≤ Nat.card (InvariantPlane a) * 3 := calc
    _ = Nat.card (Σ F : InvariantPlane a, {x : X // f x = F}) :=
      (Nat.card_congr (Equiv.sigmaFiberEquiv f)).symm
    _ = ∑ F : InvariantPlane a, Nat.card {x : X // f x = F} := Nat.card_sigma
    _ ≤ ∑ _F : InvariantPlane a, 3 := Finset.sum_le_sum fun F _ =>
      card_orbitPlane_fibre_le a ha hfix F
    _ = _ := by simp [Nat.card_eq_fintype_card]
  change 5 ≤ Nat.card (InvariantPlane a)
  omega

omit [Module.Finite (ZMod 2) V] in
private theorem orbitPlane_le_invariant (a : V ≃ₗ[ZMod 2] V) {L : Submodule (ZMod 2) V}
    (hL : L.map a.toLinearMap = L) {x : V} (hx : x ∈ L) :
    (orbitPlaneMap a x).range ≤ L := by
  have hax : a x ∈ L := hL ▸ Submodule.mem_map.mpr ⟨x, hx, rfl⟩
  intro z hz
  obtain ⟨⟨u, v⟩, rfl⟩ := LinearMap.mem_range.mp hz
  exact L.add_mem (L.smul_mem u hx) (L.smul_mem v hax)

omit [Module.Finite (ZMod 2) V] in
private theorem orbitPlane_le_seed_span {k : ℕ} (a : V ≃ₗ[ZMod 2] V)
    (seeds : Fin k → V) (i : Fin k) :
    (orbitPlaneMap a (seeds i)).range ≤
      Submodule.span (ZMod 2) (Set.range fun p : Fin k × ℕ => (a ^ p.2) (seeds p.1)) := by
  let L := Submodule.span (ZMod 2) (Set.range fun p : Fin k × ℕ => (a ^ p.2) (seeds p.1))
  have hx : seeds i ∈ L := Submodule.subset_span ⟨(i, 0), by
    change (a ^ 0) (seeds i) = seeds i
    simp⟩
  have hax : a (seeds i) ∈ L := Submodule.subset_span ⟨(i, 1), by
    change (a ^ 1) (seeds i) = a (seeds i)
    rw [pow_one]⟩
  intro z hz
  obtain ⟨⟨u, v⟩, rfl⟩ := LinearMap.mem_range.mp hz
  exact L.add_mem (L.smul_mem u hx) (L.smul_mem v hax)

/-- In dimensions two and four, one or two seed vectors suffice to generate
the binary space using their orbits under the fixed-point-free rotation. -/
theorem exists_binary_ternary_orbit_seeds_span (a : V ≃ₗ[ZMod 2] V)
    (ha : a ^ 3 = 1) (hfix : ∀ x : V, a x = x → x = 0) {k : ℕ}
    (hk : k = 1 ∨ k = 2) (hd : Module.finrank (ZMod 2) V = 2 * k) :
    ∃ seeds : Fin k → V,
      Submodule.span (ZMod 2) (Set.range fun p : Fin k × ℕ => (a ^ p.2) (seeds p.1)) = ⊤ := by
  classical
  have hpos : 0 < Module.finrank (ZMod 2) V := by rcases hk with rfl | rfl <;> omega
  obtain ⟨x, hx⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ZMod 2)).mp hpos
  let A := (orbitPlaneMap a x).range
  have hA : Module.finrank (ZMod 2) A = 2 := (orbitPlane a ha hfix ⟨x, hx⟩).val.property
  rcases hk with rfl | rfl
  · let seeds : Fin 1 → V := fun _ => x
    refine ⟨seeds, eq_top_iff.mpr ?_⟩
    have htop : A = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
    rw [← htop]
    exact orbitPlane_le_seed_span a seeds 0
  · have hAne : A ≠ ⊤ := by
      intro h
      rw [h, finrank_top] at hA
      omega
    obtain ⟨y, hy⟩ : ∃ y : V, y ∉ A := by
      by_contra! hall
      exact hAne (eq_top_iff.mpr fun y _ => hall y)
    have hy₀ : y ≠ 0 := fun h => hy (h ▸ A.zero_mem)
    let B := (orbitPlaneMap a y).range
    have hB : Module.finrank (ZMod 2) B = 2 := (orbitPlane a ha hfix ⟨y, hy₀⟩).val.property
    have hyB : y ∈ B := ⟨(1, 0), by simp [orbitPlaneMap]⟩
    have hdisj : Disjoint A B := by
      apply Submodule.disjoint_def.mpr
      intro z hzA hzB
      by_contra hz
      let C := (orbitPlaneMap a z).range
      have hC : Module.finrank (ZMod 2) C = 2 := (orbitPlane a ha hfix ⟨z, hz⟩).val.property
      have hCA : C = A := Submodule.eq_of_le_of_finrank_le
        (orbitPlane_le_invariant a (orbitPlane_map_eq a ha hfix x) hzA) (by omega)
      have hCB : C = B := Submodule.eq_of_le_of_finrank_le
        (orbitPlane_le_invariant a (orbitPlane_map_eq a ha hfix y) hzB) (by omega)
      exact hy ((hCB.symm.trans hCA) ▸ hyB)
    have htop : A ⊔ B = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have h := Submodule.finrank_sup_add_finrank_inf_eq A B
      rw [hdisj.eq_bot, finrank_bot, add_zero, hA, hB] at h
      omega
    let seeds (i : Fin 2) := if i = 0 then x else y
    refine ⟨seeds, eq_top_iff.mpr ?_⟩
    rw [← htop]
    exact sup_le
      (by simpa [A, seeds] using orbitPlane_le_seed_span a seeds 0)
      (by simpa [B, seeds] using orbitPlane_le_seed_span a seeds 1)

end Erdos1160

/-- info: 'Erdos1160.five_le_card_invariant_binary_planes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.five_le_card_invariant_binary_planes

/-- info: 'Erdos1160.exists_binary_ternary_orbit_seeds_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_binary_ternary_orbit_seeds_span
