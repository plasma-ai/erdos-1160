module

public import Erdos1160.HigmanJordanDecomposition
public import Erdos1160.HigmanJordanBlockSum
public import Erdos1160.HigmanSymmetricEigenspaceTransport
public import Erdos1160.HigmanQuadraticTensorBaseChange
public import Erdos1160.HigmanBaseChangeSpectrum

@[expose] public section

set_option autoImplicit false

open scoped TensorProduct BigOperators

namespace Erdos1160.Higman

private theorem card_primaryBlock_le_finrank_eigenspace {K V ι : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] [Fintype ι]
    (A : V ≃ₗ[K] V) (a : ι → K) (n : ι → ℕ)
    (B : ∀ i, PrimaryBlock (a i) (n i) ≃ₗ[K] PrimaryBlock (a i) (n i))
    (E : V ≃ₗ[K] ∀ i, PrimaryBlock (a i) (n i))
    (hE : ∀ v, E (A v) = LinearEquiv.piCongrRight B (E v))
    (hB : ∀ i, (B i).toLinearMap = primaryBlockOperator (a i) (n i)) (q : K) :
    Nat.card {i : ι // a i = q} ≤ Module.finrank K (Module.End.eigenspace A.toLinearMap q) := by
  classical
  let Q (i : ι) := PrimaryBlock (a i) (n i)
  let H := {i : ι // a i = q}
  let b (i : ι) := primaryBlockBasis (a i) (n i + 1)
  let p : (H → K) →ₗ[K] ∀ i, Q i :=
    { toFun := fun z i => if hi : a i = q then z ⟨i, hi⟩ • b i 0 else 0
      map_add' := fun x y => by
        funext i
        by_cases hi : a i = q <;> simp [hi, add_smul]
      map_smul' := fun r x => by
        funext i
        by_cases hi : a i = q <;> simp [hi, mul_smul] }
  have hp (z : H → K) (i : H) : p z i.val = z i • b i.val 0 := dite_eq_left i.property
  have hinj : Function.Injective p := by
    intro x y h
    funext i
    have h' := congrFun h i.val
    rw [hp, hp] at h'
    have h'' := congrArg (fun v => (b i.val).repr v 0) h'
    simpa only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one] using h''
  have hmem (z : H → K) : E.symm (p z) ∈ Module.End.eigenspace A.toLinearMap q := by
    apply Module.End.mem_eigenspace_iff.mpr
    apply E.injective
    change E (A (E.symm (p z))) = E (q • E.symm (p z))
    rw [hE, map_smul, E.apply_symm_apply]
    funext i
    change B i (p z i) = q • p z i
    by_cases hi : a i = q
    · rw [hp z ⟨i, hi⟩, map_smul]
      have h₀ : B i (b i 0) = a i • b i 0 := by
        change (B i).toLinearMap (b i 0) = _
        rw [hB]
        exact (primaryBlockBasis_root_mul (a i) (n i)).1
      have h₁ : B i (b i 0) = q • b i 0 := h₀.trans (congrArg (fun r : K => r • b i 0) hi)
      rw [h₁, smul_comm]
    · have hz : p z i = 0 := dite_eq_right hi
      rw [hz, map_zero, smul_zero]
  let T := Module.End.eigenspace A.toLinearMap q
  let F := (E.symm.toLinearMap.comp p).codRestrict T hmem
  have hF : Function.Injective F := fun x y hx => (E.symm.injective.comp hinj) (congrArg Subtype.val hx)
  have h := LinearMap.finrank_le_finrank_of_injective hF
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at h
  exact h

/-- The Jordan block bound depends only on the largest eigenspace of the original operator. -/
theorem two_mul_finrank_symmetricEigenspace_le {K : Type*} [Field K] [IsAlgClosed K]
    {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (A : V ≃ₗ[K] V) (μ : K) (s : ℕ)
    (hcap : ∀ q : K, Module.finrank K (Module.End.eigenspace A.toLinearMap q) ≤ s) :
    2 * Module.finrank K (symmetricEigenspace A μ) ≤ Module.finrank K V * (s + 1) := by
  classical
  obtain ⟨ι, hι, a, n, B, E, hE, hB, ha⟩ := exists_jordanBlockProduct A
  let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  let b (i : ι) := primaryBlockBasis (a i) (n i + 1)
  let : ∀ i, Module.Finite K (PrimaryBlock (a i) (n i)) := fun i => Module.Finite.of_basis (b i)
  have hcard (q : K) : Nat.card {i : ι // a i = q} ≤ s :=
    (card_primaryBlock_le_finrank_eigenspace A a n B E hE hB q).trans (hcap q)
  have hrepr (i : ι) (j k : Fin (n i + 1)) : (b i).repr (B i (b i k)) j =
      (if j = k then a i else 0) + if k.val = j.val + 1 then 1 else 0 := by
    change (b i).repr ((B i).toLinearMap (b i k)) j = _
    rw [hB]
    exact primaryBlockOperator_repr (a i) (n i) j k
  have hsum := two_mul_finrank_symmetricEigenspace_le_jordanBlock_sum B n a b hrepr ha μ s hcard
  have hdim := E.finrank_eq
  rw [Module.finrank_pi_fintype] at hdim
  have hbdim (i : ι) : Module.finrank K (PrimaryBlock (a i) (n i)) = n i + 1 := by
    rw [Module.finrank_eq_card_basis (b i), Fintype.card_fin]
  simp only [hbdim] at hdim
  rw [finrank_symmetricEigenspace_eq_of_conjugacy A (LinearEquiv.piCongrRight B) μ E hE, hdim]
  exact hsum

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.two_mul_finrank_symmetricEigenspace_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.two_mul_finrank_symmetricEigenspace_le
