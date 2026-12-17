module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

local notation "𝔽₂" => ZMod 2

/-- Some members of a finite spanning family can be used as the coordinate vectors. -/
theorem exists_binary_spanning_pivots {I : Type*} [Finite I] {m : ℕ}
    (b : I → (Fin m → 𝔽₂)) (hb : Submodule.span 𝔽₂ (Set.range b) = ⊤) :
    ∃ (piv : Fin m ↪ I) (A : (Fin m → 𝔽₂) ≃ₗ[𝔽₂] (Fin m → 𝔽₂)),
      ∀ i, A (b (piv i)) = Pi.single i 1 := by
  classical
  obtain ⟨s, hs, hmax⟩ := exists_maximal_linearIndepOn 𝔽₂ b
  have hspan : ⊤ ≤ Submodule.span 𝔽₂ (Set.range (fun i : s => b i)) := by
    rw [← hb]
    apply Submodule.span_le.2
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ∈ s
    · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    · obtain ⟨a, ha, hai⟩ := hmax i hi
      have himage : b '' s = Set.range (fun j : s => b j) := by
        ext x
        exact ⟨fun ⟨j, hj, hjx⟩ => ⟨⟨j, hj⟩, hjx⟩, fun ⟨j, hj⟩ => ⟨j, j.property, hj⟩⟩
      rw [himage] at hai
      simpa [smul_smul, ha] using
        (Submodule.smul_mem (Submodule.span 𝔽₂ (Set.range (fun j : s => b j))) a⁻¹ hai)
  let B : Module.Basis s 𝔽₂ (Fin m → 𝔽₂) := Module.Basis.mk hs hspan
  let := Fintype.ofFinite s
  have hdim : Fintype.card s = m := by
    simpa only [Module.finrank_fin_fun] using (Module.finrank_eq_card_basis B).symm
  let e := Fintype.equivFinOfCardEq hdim
  let piv : Fin m ↪ I := ⟨fun i => (e.symm i).val, Subtype.val_injective.comp e.symm.injective⟩
  refine ⟨piv, (B.reindex e).equivFun, fun i => ?_⟩
  have hvec : B.reindex e i = b (piv i) := by
    rw [Module.Basis.reindex_apply]
    exact Module.Basis.mk_apply hs hspan _
  rw [← hvec]
  funext j
  by_cases hij : i = j
  · subst j
    simp
  · simp [Ne.symm hij]

/-- Fix the leading coordinates while making selected tails the standard basis. -/
theorem exists_binary_spanning_tail_pivots {I : Type*} [Finite I] {k r : ℕ} (hr : r ≤ k)
    (b : I → (Fin k → 𝔽₂)) (hb : Submodule.span 𝔽₂ (Set.range b) = ⊤) :
    ∃ (piv : Fin (k - r) ↪ I) (A : (Fin k → 𝔽₂) ≃ₗ[𝔽₂] (Fin k → 𝔽₂)),
      (∀ v (i : Fin r), A v (Fin.castLE hr i) = v (Fin.castLE hr i)) ∧
        ∀ i (j : Fin (k - r)),
          A (b (piv i)) (Fin.cast (Nat.add_sub_of_le hr) (Fin.natAdd r j)) = (Pi.single i (1 : 𝔽₂) : Fin (k - r) → 𝔽₂) j := by
  classical
  let e := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
  let S := (LinearEquiv.funCongrLeft 𝔽₂ 𝔽₂ e).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin (k - r)) 𝔽₂ 𝔽₂)
  have hSleft (v : Fin k → 𝔽₂) (i : Fin r) : (S v).1 i = v (Fin.castLE hr i) := by
    change v (e (Sum.inl i)) = _
    congr 1
  have hSright (v : Fin k → 𝔽₂) (j : Fin (k - r)) :
      (S v).2 j = v (Fin.cast (Nat.add_sub_of_le hr) (Fin.natAdd r j)) := rfl
  let P : (Fin k → 𝔽₂) →ₗ[𝔽₂] (Fin (k - r) → 𝔽₂) :=
    (LinearMap.snd 𝔽₂ (Fin r → 𝔽₂) (Fin (k - r) → 𝔽₂)).comp S.toLinearMap
  have hP : Function.Surjective P := by
    intro w
    obtain ⟨v, hv⟩ := S.surjective (0, w)
    exact ⟨v, congrArg Prod.snd hv⟩
  have hspan : Submodule.span 𝔽₂ (Set.range fun i => P (b i)) = ⊤ := by
    rw [Set.range_comp', ← Submodule.map_span, hb, Submodule.map_top, LinearMap.range_eq_top.2 hP]
  obtain ⟨piv, B, hB⟩ := exists_binary_spanning_pivots (fun i => P (b i)) hspan
  let A := (S.trans ((LinearEquiv.refl 𝔽₂ (Fin r → 𝔽₂)).prodCongr B)).trans S.symm
  have hA (v : Fin k → 𝔽₂) : S (A v) = ((S v).1, B ((S v).2)) := by
    change S (S.symm ((S v).1, B ((S v).2))) = _
    exact S.apply_symm_apply _
  refine ⟨piv, A, ?_, ?_⟩
  · intro v i
    rw [← hSleft (A v), ← hSleft v, hA]
  · intro i j
    rw [← hSright (A (b (piv i))) j, hA]
    exact congrFun (hB i) j

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_binary_spanning_pivots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_binary_spanning_pivots

/-- info: 'Erdos1160.Higman.exists_binary_spanning_tail_pivots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_binary_spanning_tail_pivots
