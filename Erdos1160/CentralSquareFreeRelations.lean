module

public import Erdos1160.ExponentTwoGaneaFiniteIndex
public import Mathlib.Data.Sym.Card

@[expose] public section

open Subgroup
open scoped commutatorElement

namespace Erdos1160

/-- Indices for one commutator of each distinct pair of generators. -/
abbrev CentralSquarePair (d : ℕ) := {p : Fin d × Fin d // p.1 < p.2}

theorem card_centralSquarePair_le (d : ℕ) : Nat.card (CentralSquarePair d) ≤ d.choose 2 := by
  classical
  let f (p : CentralSquarePair d) : {z : Sym2 (Fin d) // ¬z.IsDiag} :=
    ⟨s(p.1.1, p.1.2), by simpa using p.2.ne⟩
  have hf : Function.Injective f := by
    intro p q h
    have h' := Sym2.rel_iff'.mp (Sym2.exact (congrArg Subtype.val h))
    rcases h' with he | he
    · exact Subtype.ext he
    · have h₁ : p.1.1 = q.1.2 := congrArg Prod.fst he
      have h₂ : p.1.2 = q.1.1 := congrArg Prod.snd he
      have hp := p.2
      rw [h₁, h₂] at hp
      exact (not_lt_of_ge q.2.le hp).elim
  have h := Nat.card_le_card_of_injective f hf
  simpa only [Nat.card_eq_fintype_card, Sym2.card_subtype_not_diag, Fintype.card_fin] using h

/-- The first relation subgroup of the free group on `d` generators. -/
abbrev FreeExponentTwoLayer (d : ℕ) := exponentTwoLayer (⊤ : Subgroup (FreeGroup (Fin d)))

/-- The square relation associated with one generator. -/
def freeExponentTwoSquare {d : ℕ} (i : Fin d) : FreeExponentTwoLayer d :=
  ⟨(FreeGroup.of i) ^ 2, square_mem_exponentTwoLayer (mem_top _)⟩

/-- The commutator relation associated with a distinct pair of generators. -/
def freeExponentTwoCommutator {d : ℕ} (p : CentralSquarePair d) : FreeExponentTwoLayer d :=
  ⟨⁅FreeGroup.of p.1.1, FreeGroup.of p.1.2⁆,
    mem_sup_left (commutator_mem_commutator (mem_top _) (mem_top _))⟩

private def freeExponentTwoRelations (d : ℕ) : Set (FreeGroup (Fin d)) :=
  Set.range (fun i : Fin d => (freeExponentTwoSquare i : FreeGroup (Fin d))) ∪
    Set.range (fun p : CentralSquarePair d => (freeExponentTwoCommutator p : FreeGroup (Fin d)))

private theorem normalClosure_freeExponentTwoRelations (d : ℕ) :
    normalClosure (freeExponentTwoRelations d) = FreeExponentTwoLayer d := by
  let F := FreeGroup (Fin d)
  let R := FreeExponentTwoLayer d
  let N := normalClosure (freeExponentTwoRelations d)
  let q := QuotientGroup.mk' N
  have hN : N ≤ R := by
    apply normalClosure_le_normal
    rintro _ (⟨i, rfl⟩ | ⟨p, rfl⟩)
    · exact (freeExponentTwoSquare i).property
    · exact (freeExponentTwoCommutator p).property
  have hpair (i j : Fin d) : Commute (q (FreeGroup.of i)) (q (FreeGroup.of j)) := by
    have hlt (a b : Fin d) (hab : a < b) : Commute (q (FreeGroup.of a)) (q (FreeGroup.of b)) := by
      apply commutatorElement_eq_one_iff_commute.mp
      rw [← map_commutatorElement]
      change ⁅FreeGroup.of a, FreeGroup.of b⁆ ∈ q.ker
      rw [show q.ker = N from QuotientGroup.ker_mk' N]
      exact subset_normalClosure (Or.inr ⟨⟨(a, b), hab⟩, rfl⟩)
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hlt i j hij
    · exact Commute.refl _
    · exact (hlt j i hji).symm
  let T := closure (Set.range (q ∘ (FreeGroup.of : Fin d → F)))
  have hT : T = ⊤ := by
    change closure (Set.range (q ∘ (FreeGroup.of : Fin d → F))) = ⊤
    rw [Set.range_comp, ← MonoidHom.map_closure, FreeGroup.closure_range_of,
      map_top_of_surjective q (QuotientGroup.mk'_surjective N)]
  let _ : IsMulCommutative T := isMulCommutative_closure (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact hpair i j)
  have hcomm (a b : F ⧸ N) : Commute a b :=
    setLike_mul_comm (s := T) (hT.symm ▸ mem_top a) (hT.symm ▸ mem_top b)
  let sq : (F ⧸ N) →* (F ⧸ N) :=
    { toFun a := a ^ 2
      map_one' := one_pow 2
      map_mul' a b := (hcomm a b).mul_pow 2 }
  have hsq : T ≤ sq.ker := by
    change closure (Set.range (q ∘ (FreeGroup.of : Fin d → F))) ≤ sq.ker
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    change q (FreeGroup.of i) ^ 2 = 1
    rw [← map_pow]
    change (FreeGroup.of i) ^ 2 ∈ q.ker
    rw [show q.ker = N from QuotientGroup.ker_mk' N]
    exact subset_normalClosure (Or.inl ⟨i, rfl⟩)
  refine le_antisymm hN ?_
  change R ≤ N
  rw [← show q.ker = N from QuotientGroup.ker_mk' N]
  exact exponentTwoLayer_top_le_ker q (fun a b => hcomm (q a) (q b))
    (fun a => hsq (hT.symm ▸ mem_top (q a)))

/-- For homomorphisms on the free relation subgroup invariant under ambient conjugation,
the values of the individual squares and pair commutators determine the map. -/
theorem freeExponentTwoLayer_hom_ext {d : ℕ} {A : Type*} [Group A]
    {f g : FreeExponentTwoLayer d →* A}
    (hf : ∀ a : FreeGroup (Fin d), ∀ r : FreeExponentTwoLayer d,
      f ⟨a * r * a⁻¹, (inferInstance : (FreeExponentTwoLayer d).Normal).conj_mem r r.2 a⟩ = f r)
    (hg : ∀ a : FreeGroup (Fin d), ∀ r : FreeExponentTwoLayer d,
      g ⟨a * r * a⁻¹, (inferInstance : (FreeExponentTwoLayer d).Normal).conj_mem r r.2 a⟩ = g r)
    (hsq : ∀ i, f (freeExponentTwoSquare i) = g (freeExponentTwoSquare i))
    (hcomm : ∀ p, f (freeExponentTwoCommutator p) = g (freeExponentTwoCommutator p)) :
    f = g := by
  let R := FreeExponentTwoLayer d
  let W := (f.eqLocus g).map R.subtype
  let _ : W.Normal :=
    ⟨fun r hr a => by
      obtain ⟨y, hy, rfl⟩ := hr
      let z : R := ⟨a * y * a⁻¹, (inferInstance : R.Normal).conj_mem y y.2 a⟩
      exact ⟨z, (hf a y).trans (hy.trans (hg a y).symm), rfl⟩⟩
  have hw : R ≤ W := by
    change FreeExponentTwoLayer d ≤ W
    rw [← normalClosure_freeExponentTwoRelations d]
    apply normalClosure_le_normal
    rintro _ (⟨i, rfl⟩ | ⟨p, rfl⟩)
    · exact ⟨freeExponentTwoSquare i, hsq i, rfl⟩
    · exact ⟨freeExponentTwoCommutator p, hcomm p, rfl⟩
  ext r
  obtain ⟨y, hy, he⟩ := hw r.property
  exact (Subtype.ext he : y = r) ▸ hy

end Erdos1160

/-- info: 'Erdos1160.freeExponentTwoLayer_hom_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.freeExponentTwoLayer_hom_ext
