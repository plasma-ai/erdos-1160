module

public import Erdos1160.BinaryCoordinates
public import Erdos1160.ExponentTwoGanea
public import Mathlib.GroupTheory.Frattini
public import Mathlib.GroupTheory.Rank

import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# Rank and the elementary abelian quotient of a finite 2-group
-/

@[expose] public section

namespace Erdos1160

open Subgroup

private theorem exponentTwoLayer_top_le_frattini {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup 2 G) : exponentTwoLayer (⊤ : Subgroup G) ≤ frattini G := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Group.IsNilpotent G := hG.isNilpotent
  unfold frattini Order.radical
  refine le_iInf fun M => le_iInf fun hM => ?_
  let : M.Normal := Group.normalizerCondition_of_isNilpotent.normal_of_coatom M hM
  have hcard : Nat.card (G ⧸ M) = 2 := hG.isCoatom_iff_index_eq_prime.mp hM
  let : IsCyclic (G ⧸ M) := isCyclic_of_prime_card hcard
  let : CommGroup (G ⧸ M) := IsCyclic.commGroup
  have h := exponentTwoLayer_top_le_ker (QuotientGroup.mk' M)
    (fun _ _ => mul_comm _ _) (fun x => by
      simpa only [hcard] using (pow_card_eq_one' (x := (QuotientGroup.mk' M) x)))
  rwa [QuotientGroup.ker_mk'] at h

/-- Quotienting by a normal subgroup of the Frattini subgroup preserves generator rank. -/
theorem rank_eq_rank_quotient_of_le_frattini {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (hN : N ≤ frattini G) :
    Group.rank G = Group.rank (G ⧸ N) := by
  classical
  let q := QuotientGroup.mk' N
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective N
  refine le_antisymm ?_ (Group.rank_le_of_surjective q hq)
  obtain ⟨S, hS, hgen⟩ := Group.rank_spec (G ⧸ N)
  let x (s : G ⧸ N) : G := (hq s).choose
  have hx (s : G ⧸ N) : q (x s) = s := (hq s).choose_spec
  let T := S.image x
  have hmap : (closure (T : Set G)).map q = ⊤ := by
    rw [MonoidHom.map_closure, show q '' (T : Set G) = (S : Set (G ⧸ N)) from by
      simp only [T, Finset.coe_image, Set.image_image, hx, Set.image_id'], hgen]
  have hsup : closure (T : Set G) ⊔ N = ⊤ := by
    have h := congrArg (Subgroup.comap q) hmap
    rwa [comap_map_eq, comap_top, QuotientGroup.ker_mk'] at h
  have hT : closure (T : Set G) = ⊤ :=
    frattini_nongenerating (top_unique (hsup ▸ sup_le_sup_left hN _))
  exact (Group.rank_le hT).trans (Finset.card_image_le.trans_eq hS)

/-- The elementary abelian binary group on `d` coordinates has generator rank `d`. -/
theorem rank_binary_coordinates (d : ℕ) :
    Group.rank (Multiplicative (Fin d → ZMod 2)) = d := by
  classical
  let B := Multiplicative (Fin d → ZMod 2)
  let v (i : Fin d) : B := Multiplicative.ofAdd (Pi.single i 1)
  have hgen : closure (Set.range v) = ⊤ := by
    apply top_unique
    intro y _
    have he : y = ∏ i : Fin d, Multiplicative.ofAdd (Pi.single i (Multiplicative.toAdd y i)) := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_prod]
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [he]
    refine Subgroup.prod_mem _ fun i _ => ?_
    have hcase : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    exact (hcase (Multiplicative.toAdd y i)).elim
      (fun h => by simp [h, Pi.single_zero])
      (fun h => by simpa [h, v] using (subset_closure (Set.mem_range_self i) :
        v i ∈ closure (Set.range v)))
  refine le_antisymm ?_ ?_
  · let S := Finset.univ.image v
    have hS : (S : Set B) = Set.range v := by simp [S]
    exact (Group.rank_le (hS.symm ▸ hgen)).trans (Finset.card_image_le.trans_eq (by simp))
  · obtain ⟨S, hS, hgenS⟩ := Group.rank_spec B
    let w : S → B := Subtype.val
    have hw : Set.range w = (S : Set B) := by simp [w]
    have hcenter : closure (Set.range w) ≤ center B :=
      fun x _ => mem_center_iff.mpr (fun _ => mul_comm _ _)
    have hsq (x : B) : x ^ 2 = 1 := by
      apply Multiplicative.toAdd.injective
      change 2 • Multiplicative.toAdd x = 0
      ext i
      change 2 • Multiplicative.toAdd x i = 0
      rw [two_nsmul, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
    have h := card_closure_range_le_two_pow w hcenter (fun x _ => hsq x)
    have hwcard : Nat.card S = S.card := by simp [Nat.card_eq_fintype_card]
    rw [hw, hgenS, Nat.card_congr (Subgroup.topEquiv.toEquiv), hwcard, hS] at h
    have hcard : Nat.card B = 2 ^ d := by simp [B]
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (hcard ▸ h)

/-- The elementary abelian quotient has binary dimension equal to the generator rank. -/
theorem exists_exponentTwoLayerQuotient_mulEquiv_rank {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup 2 G) :
    Nonempty ((G ⧸ exponentTwoLayer (⊤ : Subgroup G)) ≃*
      Multiplicative (Fin (Group.rank G) → ZMod 2)) := by
  let R := exponentTwoLayer (⊤ : Subgroup G)
  obtain ⟨d, ⟨e⟩⟩ := Higman.finite_quotient_mulEquiv_binary_of_sq_mem R
    (fun x => square_mem_exponentTwoLayer (mem_top x))
  have hr : Group.rank G = d :=
    (rank_eq_rank_quotient_of_le_frattini R (exponentTwoLayer_top_le_frattini hG)).trans
      ((Group.rank_congr e).trans (rank_binary_coordinates d))
  rw [hr]
  exact ⟨e⟩

/-- The elementary abelian quotient of a finite 2-group has one dimension
per generator in a generating set of minimum size. -/
theorem index_exponentTwoLayer_top_of_isPGroup {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup 2 G) : (exponentTwoLayer (⊤ : Subgroup G)).index = 2 ^ Group.rank G := by
  obtain ⟨e⟩ := exists_exponentTwoLayerQuotient_mulEquiv_rank hG
  rw [index_eq_card, Nat.card_congr e.toEquiv]
  simp

/-- Lifts of a basis of the elementary abelian quotient generate a finite 2-group. -/
theorem closure_eq_top_of_lifts_binary_basis {G : Type*} [Group G] [Finite G] {d : ℕ}
    (hG : IsPGroup 2 G)
    (e : (G ⧸ exponentTwoLayer (⊤ : Subgroup G)) ≃* Multiplicative (Fin d → ZMod 2))
    (b : Module.Basis (Fin d) (ZMod 2) (Fin d → ZMod 2)) (x : Fin d → G)
    (hx : ∀ i, e (QuotientGroup.mk' (exponentTwoLayer (⊤ : Subgroup G)) (x i)) =
      Multiplicative.ofAdd (b i)) : closure (Set.range x) = ⊤ := by
  classical
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let p := e.toMonoidHom.comp (QuotientGroup.mk' R)
  change ∀ i, p (x i) = Multiplicative.ofAdd (b i) at hx
  have hbgen : closure (Set.range (fun i => Multiplicative.ofAdd (b i))) = ⊤ := by
    apply top_unique
    intro y _
    have hy : y = ∏ i, Multiplicative.ofAdd (b.repr (Multiplicative.toAdd y) i • b i) := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_prod]
      exact (b.sum_repr _).symm
    rw [hy]
    refine Subgroup.prod_mem _ fun i _ => ?_
    have hcase : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hcase (b.repr (Multiplicative.toAdd y) i) with hi | hi
    · simp [hi]
    · simpa [hi] using (subset_closure (Set.mem_range_self i) :
        Multiplicative.ofAdd (b i) ∈ closure (Set.range fun j => Multiplicative.ofAdd (b j)))
  have hmap : (closure (Set.range x)).map p = ⊤ := by
    rw [MonoidHom.map_closure, ← Set.range_comp]
    change closure (Set.range fun i => p (x i)) = _
    simpa only [hx] using hbgen
  have hker : p.ker = R := by
    ext z
    rw [MonoidHom.mem_ker]
    change e (QuotientGroup.mk' R z) = 1 ↔ _
    rw [← e.map_one, e.injective.eq_iff]
    exact QuotientGroup.eq_one_iff z
  have hsup := congrArg (Subgroup.comap p) hmap
  rw [comap_map_eq, comap_top, hker] at hsup
  exact frattini_nongenerating
    (top_unique (hsup ▸ sup_le_sup_left (exponentTwoLayer_top_le_frattini hG) _))

/-- A binary basis admits lifts that generate the original finite 2-group. -/
theorem exists_generators_lifting_binary_basis {G : Type*} [Group G] [Finite G] {d : ℕ}
    (hG : IsPGroup 2 G)
    (e : (G ⧸ exponentTwoLayer (⊤ : Subgroup G)) ≃* Multiplicative (Fin d → ZMod 2))
    (b : Module.Basis (Fin d) (ZMod 2) (Fin d → ZMod 2)) :
    ∃ x : Fin d → G, closure (Set.range x) = ⊤ ∧
      ∀ i, e (QuotientGroup.mk' (exponentTwoLayer (⊤ : Subgroup G)) (x i)) =
        Multiplicative.ofAdd (b i) := by
  have hp := e.surjective.comp (QuotientGroup.mk'_surjective (exponentTwoLayer (⊤ : Subgroup G)))
  choose x hx using fun i : Fin d => hp (Multiplicative.ofAdd (b i))
  exact ⟨x, closure_eq_top_of_lifts_binary_basis hG e b x hx, hx⟩

end Erdos1160

/-- info: 'Erdos1160.index_exponentTwoLayer_top_of_isPGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.index_exponentTwoLayer_top_of_isPGroup

/-- info: 'Erdos1160.exists_generators_lifting_binary_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_generators_lifting_binary_basis

/-- info: 'Erdos1160.exists_exponentTwoLayerQuotient_mulEquiv_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_exponentTwoLayerQuotient_mulEquiv_rank
