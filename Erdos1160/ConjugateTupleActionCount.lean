module

public import Erdos1160.NormalAbelianHallCount
public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Conjugacy orbits of generator images bound split group classes

After conjugating the action into a fixed Sylow subgroup of automorphisms,
record the images of a generating set in a tuple. Two such tuples in the
same coordinatewise conjugacy orbit give isomorphic semidirect products.
-/

@[expose] public section

open CategoryTheory MulAction SemidirectProduct

namespace Erdos1160

/-- A conjugacy-orbit bound on generator-image tuples bounds the number of
semidirect product classes over a fixed group of two-power order. -/
theorem fixed_hall_action_classes_le_of_conj_tuple_orbits (N P : FiniteGrp.{0})
    (n a : ℕ) {d B : ℕ} (hP : Nat.card P = 2 ^ a) (hrank : Group.rank P ≤ d)
    (S : Sylow 2 (MulAut N))
    (hS : Nat.card (orbitRel.Quotient (ConjAct S) (Fin d → S)) ≤ B) :
    gWith (fun G => ∃ φ : P →* MulAut N, Nonempty (G ≃* N ⋊[φ] P)) n ≤ B := by
  classical
  let : Finite (MulAut N) :=
    Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let (ψ : P →* S) : Finite (N ⋊[S.toSubgroup.subtype.comp ψ] P) :=
    Finite.of_equiv (N × P) SemidirectProduct.equivProd.symm
  obtain ⟨T, hT, hgen⟩ := Group.rank_spec P
  have hcard : Nat.card T = Group.rank P := by simpa [Nat.card_eq_fintype_card] using hT
  let i : T ↪ Fin d := (Finite.equivFin T).toEmbedding.trans (Fin.castLEEmb (hcard ▸ hrank))
  let encode (φ : P →* S) : Fin d → S :=
    Function.extend i (fun t : T => φ t) (fun _ => 1)
  let key (φ : P →* S) : orbitRel.Quotient (ConjAct S) (Fin d → S) := Quotient.mk _ (encode φ)
  let code (φ : P →* S) := cls (FiniteGrp.of (N ⋊[S.toSubgroup.subtype.comp φ] P))
  have hCode (φ ψ : P →* S) (h : key φ = key ψ) : code φ = code ψ := by
    have ho : orbitRel (ConjAct S) (Fin d → S) (encode φ) (encode ψ) := Quotient.exact h
    obtain ⟨s, hs⟩ := mem_orbit_iff.mp (orbitRel_apply.mp ho)
    let t : S := ConjAct.ofConjAct s
    have hφ : φ = (MulAut.conj t).toMonoidHom.comp ψ := by
      apply MonoidHom.eq_of_eqOn_dense hgen
      intro x hx
      have hx' := congrFun hs (i ⟨x, hx⟩)
      change s • encode ψ (i ⟨x, hx⟩) = encode φ (i ⟨x, hx⟩) at hx'
      simp only [encode, i.injective.extend_apply] at hx'
      exact hx'.symm
    let e : MulAut N := t
    have hcongr : S.toSubgroup.subtype.comp φ = (MulAut.congr e).toMonoidHom.comp
        ((S.toSubgroup.subtype.comp ψ).comp (MulEquiv.refl P).symm) := by
      rw [hφ]
      apply MonoidHom.ext
      intro x
      apply MulEquiv.ext
      intro y
      rfl
    apply (cls_eq_iff _ _).mpr
    change Nonempty ((N ⋊[S.toSubgroup.subtype.comp φ] P) ≃* (N ⋊[S.toSubgroup.subtype.comp ψ] P))
    rw [hcongr]
    exact ⟨(SemidirectProduct.congr' e (MulEquiv.refl P)).symm⟩
  let model (k : Set.range key) := code k.property.choose
  have hcover : classesWith (fun G => ∃ φ : P →* MulAut N, Nonempty (G ≃* N ⋊[φ] P)) n ⊆
      Set.range model := by
    rintro c ⟨G, ⟨_, φ, ⟨e⟩⟩, hcls⟩
    obtain ⟨ψ, ⟨f⟩⟩ := exists_action_in_sylow_two (IsPGroup.of_card hP) S φ
    let k : Set.range key := ⟨key ψ, ψ, rfl⟩
    refine ⟨k, (hCode k.property.choose ψ k.property.choose_spec).trans ?_⟩
    exact ((cls_eq_iff _ _).mpr ⟨(e.trans f).symm⟩).trans hcls
  calc
    _ ≤ (Set.range model).ncard := Set.ncard_le_ncard hcover (Set.finite_range model)
    _ ≤ Nat.card (Set.range key) :=
      Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := model))
    _ ≤ Nat.card (orbitRel.Quotient (ConjAct S) (Fin d → S)) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ ≤ B := hS

end Erdos1160

/-- info: 'Erdos1160.fixed_hall_action_classes_le_of_conj_tuple_orbits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.fixed_hall_action_classes_le_of_conj_tuple_orbits
