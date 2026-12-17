module

public import Erdos1160.CentralPrimeSubgroup
public import Erdos1160.PrimeTriangularPresentation
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Triangular generators for finite p-groups
-/

@[expose] public section

open Subgroup
open scoped commutatorElement

namespace Erdos1160.PrimePresentation

/-- A generating tuple with power and commutator relations in its earlier entries. -/
structure TriangularTuple (p n : ℕ) (G : Type*) [Group G] where
  generator : Fin n → G
  span_eq_top : closure (Set.range generator) = ⊤
  pow_mem : ∀ j, generator j ^ p ∈ generatorPrefix generator j.val
  comm_mem : ∀ a b : Fin n, b < a →
    ⁅generator a, generator b⁆ ∈ generatorPrefix generator b.val

private theorem generatorPrefix_full {n : ℕ} {G : Type*} [Group G] (v : Fin n → G) :
    generatorPrefix v n = closure (Set.range v) := by
  change closure (v '' {j | j.val < n}) = _
  rw [show {j : Fin n | j.val < n} = Set.univ from Set.eq_univ_of_forall Fin.isLt, Set.image_univ]

/-- A finite group of order `p^n` has a triangular tuple of length `n`. -/
theorem exists_triangularTuple {p n : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = p ^ n) : Nonempty (TriangularTuple p n G) := by
  classical
  induction n generalizing G with
  | zero =>
    have hs : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp (by simp [hG])
    refine ⟨⟨Fin.elim0, ?_, fun j => j.elim0, fun a => a.elim0⟩⟩
    apply top_unique
    intro x _
    rw [hs.elim x 1]
    exact one_mem _
  | succ n ih =>
    have hp : p.Prime := Fact.out
    have hdiv : p ∣ Nat.card (⊤ : Subgroup G) := by
      rw [Subgroup.card_top, hG, pow_succ']
      exact dvd_mul_right _ _
    obtain ⟨Z, hZ, hZc, _⟩ := exists_central_prime_le_normal
      (IsPGroup.of_card hG) (⊤ : Subgroup G) hdiv
    let : Z.Normal := Subgroup.normal_of_le_center hZc
    let q := QuotientGroup.mk' Z
    have hQ : Nat.card (G ⧸ Z) = p ^ n := by
      have h := Z.card_mul_index
      rw [hZ, hG, pow_succ', Z.index_eq_card] at h
      exact Nat.mul_left_cancel hp.pos h
    obtain ⟨t⟩ := ih hQ
    obtain ⟨z, hz⟩ := Z.isCyclic_iff_exists_zpowers_eq_top.mp (isCyclic_of_prime_card hZ)
    choose y hy using fun i : Fin n => QuotientGroup.mk'_surjective Z (t.generator i)
    let v : Fin (n + 1) → G := Fin.cons z y
    have hzZ : z ∈ Z := hz ▸ mem_zpowers z
    have hqz : q z = 1 := (QuotientGroup.eq_one_iff z).mpr hzZ
    have hmap (i : ℕ) :
        (generatorPrefix v (i + 1)).map q = generatorPrefix t.generator i := by
      change (closure (v '' {j | j.val < i + 1})).map q = closure (t.generator '' {j | j.val < i})
      rw [MonoidHom.map_closure, Set.image_image]
      have hs : (fun j => q (v j)) '' {j | j.val < i + 1} =
          insert 1 (t.generator '' {j | j.val < i}) := by
        ext w
        constructor
        · rintro ⟨j, hj, rfl⟩
          refine Fin.cases ?_ (fun k => ?_) j hj
          · intro _
            simp [v, hqz]
          · intro hk
            apply Set.mem_insert_of_mem
            change k.val + 1 < i + 1 at hk
            exact ⟨k, Nat.lt_of_succ_lt_succ hk, (hy k).symm⟩
        · intro hw
          rcases Set.mem_insert_iff.mp hw with rfl | ⟨k, hk, rfl⟩
          · exact ⟨0, by simp, hqz⟩
          · change k.val < i at hk
            exact ⟨k.succ, Nat.succ_lt_succ hk, hy k⟩
      rw [hs, closure_insert_one]
    have hprefix (i : ℕ) :
        generatorPrefix v (i + 1) = (generatorPrefix t.generator i).comap q := by
      have hker : q.ker ≤ generatorPrefix v (i + 1) := by
        rw [QuotientGroup.ker_mk', ← hz, zpowers_le]
        exact mem_generatorPrefix v 0 (by simp)
      rw [← hmap i, Subgroup.comap_map_eq_self hker]
    refine ⟨⟨v, ?_, ?_, ?_⟩⟩
    · rw [← generatorPrefix_full, hprefix, generatorPrefix_full, t.span_eq_top, Subgroup.comap_top]
    · intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · change z ^ p ∈ generatorPrefix v 0
        suffices hzpow : z ^ p = 1 by rw [hzpow]; exact one_mem _
        rw [← show orderOf z = p from (Nat.card_zpowers z).symm.trans (hz ▸ hZ)]
        exact pow_orderOf_eq_one z
      · change v i.succ ^ p ∈ generatorPrefix v (i.val + 1)
        rw [hprefix]
        change q (v i.succ ^ p) ∈ generatorPrefix t.generator i.val
        rw [map_pow, show q (v i.succ) = t.generator i from hy i]
        exact t.pow_mem i
    · intro a b hba
      refine Fin.cases ?_ (fun i => ?_) a b hba
      · intro j hj
        exact (Nat.not_lt_zero _ hj).elim
      · intro j hj
        refine Fin.cases ?_ (fun k => ?_) j hj
        · intro _
          have hcomm := (Subgroup.mem_center_iff.mp (hZc hzZ)) (v i.succ)
          have h : ⁅v i.succ, z⁆ = 1 := commutatorElement_eq_one_iff_commute.mpr hcomm
          change ⁅v i.succ, z⁆ ∈ _
          rw [h]
          exact one_mem _
        · intro hik
          change ⁅v i.succ, v k.succ⁆ ∈ generatorPrefix v (k.val + 1)
          rw [hprefix]
          change q ⁅v i.succ, v k.succ⁆ ∈ generatorPrefix t.generator k.val
          rw [map_commutatorElement, show q (v i.succ) = t.generator i from hy i,
            show q (v k.succ) = t.generator k from hy k]
          exact t.comm_mem i k (Fin.lt_def.mpr (by
            change k.val + 1 < i.val + 1 at hik
            omega))

end Erdos1160.PrimePresentation

/-- info: 'Erdos1160.PrimePresentation.exists_triangularTuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.PrimePresentation.exists_triangularTuple
