module

public import Erdos1160.OddPartThreeRestrictedSplitCount
public import Mathlib.GroupTheory.Rank

import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.TrivialThreeAction

/-!
# Rank bounds for normal Sylow-two extensions

For each kernel class, count the representatives of nontrivial actions
available at that generator rank.
-/

@[expose] public section

open CategoryTheory Finset SemidirectProduct

namespace Erdos1160

/-- A cover of the kernel classes and bounds for their nontrivial actions
give a weighted bound on the normal Sylow-two extensions. -/
theorem normal_sylow_two_nonnormal_three_classes_le_of_kernel_representatives
    {J : Type} [Fintype J] (a : ℕ) (F : J → FiniteGrp.{0} → Prop) (B : J → ℕ)
    (hF : ∀ P : FiniteGrp.{0}, Nat.card P = 2 ^ a → ∃ j, F j P)
    (hB : ∀ (j : J) (P : FiniteGrp.{0}), Nat.card P = 2 ^ a → F j P →
      ∃ A : Type, ∃ _ : Finite A,
        ∃ ψ : A → (Multiplicative (ZMod 3) →* MulAut P),
          Nat.card A ≤ B j ∧
            ∀ φ : Multiplicative (ZMod 3) →* MulAut P, φ ≠ 1 → ∃ i,
              Nonempty (P ⋊[φ] Multiplicative (ZMod 3) ≃* P ⋊[ψ i] Multiplicative (ZMod 3))) :
    gWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) (3 * 2 ^ a) ≤
      ∑ d, B d * gWith (F d) (2 ^ a) := by
  classical
  let X (d : J) := classesWith (F d) (2 ^ a)
  let (d : J) : Finite (X d) := (classesWith_finite _ _).to_subtype
  let (d : J) : Fintype (X d) := Fintype.ofFinite _
  let P (d : J) (x : X d) : FiniteGrp.{0} := x.property.choose
  have hP (d : J) (x : X d) : Nat.card (P d x) = 2 ^ a :=
    x.property.choose_spec.1.1
  have hPd (d : J) (x : X d) : F d (P d x) :=
    x.property.choose_spec.1.2
  have hcls (d : J) (x : X d) : cls (P d x) = x.val :=
    x.property.choose_spec.2
  let C := Multiplicative (ZMod 3)
  choose A hfin ψ hsize hrep using fun (d : J) (x : X d) => hB d (P d x) (hP d x) (hPd d x)
  let (d : J) (x : X d) : Finite (A d x) := hfin d x
  let (K : Type) [Group K] [Finite K] (φ : C →* MulAut K) : Finite (K ⋊[φ] C) :=
    Finite.of_equiv (K × C) SemidirectProduct.equivProd.symm
  let I := Σ d : J, Σ x : X d, A d x
  let code (i : I) := cls (FiniteGrp.of (P i.1 i.2.1 ⋊[ψ i.1 i.2.1 i.2.2] C))
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcover : classesWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G)
      (3 * 2 ^ a) ⊆ Set.range code := by
    rintro _ ⟨G, ⟨hG, ⟨P₀, hP₀⟩, hno⟩, rfl⟩
    obtain ⟨φ, ⟨e⟩⟩ := odd_part_three_split_of_normal_sylow_two P₀ hG hP₀
    let K := FiniteGrp.of P₀
    have hK : Nat.card K = 2 ^ a := (sylow_two_order_and_index_of_card_three_mul P₀ hG).1
    obtain ⟨d, hd⟩ := hF K hK
    let x : X d := ⟨cls K, K, ⟨hK, hd⟩, rfl⟩
    obtain ⟨u⟩ := (cls_eq_iff K (P d x)).mp (hcls d x).symm
    let φ' := (MulAut.congr u).toMonoidHom.comp (φ.comp (MulEquiv.refl C).symm.toMonoidHom)
    let v := SemidirectProduct.congr' (φ₁ := φ) u (MulEquiv.refl C)
    have hφ' : φ' ≠ 1 := three_action_ne_one_of_not_hasNormalThree φ' (e.trans v) hno
    obtain ⟨j, ⟨w⟩⟩ := hrep d x φ' hφ'
    exact ⟨⟨d, x, j⟩, (cls_eq_iff _ _).2 ⟨((e.trans v).trans w).symm⟩⟩
  calc
    _ ≤ (Set.range code).ncard := Set.ncard_le_ncard hcover (Set.finite_range code)
    _ ≤ Nat.card I := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = ∑ d : J, ∑ x : X d, Nat.card (A d x) := by
      simp only [I, Nat.card_sigma]
    _ ≤ ∑ d : J, ∑ _ : X d, B d := by
      apply Finset.sum_le_sum
      intro d _
      exact Finset.sum_le_sum fun x _ => hsize d x
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm,
        ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      rfl
/-- If every kernel of rank `d` needs at most `B d` nontrivial action
representatives, the rank-weighted sum bounds the corresponding extensions. -/
theorem normal_sylow_two_nonnormal_three_classes_le_of_rank_representatives
    (a : ℕ) (B : ℕ → ℕ)
    (hB : ∀ P : FiniteGrp.{0}, Nat.card P = 2 ^ a →
      ∃ A : Type, ∃ _ : Finite A,
        ∃ ψ : A → (Multiplicative (ZMod 3) →* MulAut P),
          Nat.card A ≤ B (Group.rank P) ∧
            ∀ φ : Multiplicative (ZMod 3) →* MulAut P, φ ≠ 1 → ∃ i,
              Nonempty (P ⋊[φ] Multiplicative (ZMod 3) ≃* P ⋊[ψ i] Multiplicative (ZMod 3))) :
    gWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) (3 * 2 ^ a) ≤
      ∑ d : Fin (a + 1), B d.val * gWith (fun P => Group.rank P = d.val) (2 ^ a) := by
  refine normal_sylow_two_nonnormal_three_classes_le_of_kernel_representatives
    a (fun (d : Fin (a + 1)) P => Group.rank P = d.val) (fun d => B d.val) ?_ ?_
  · intro P hP
    exact ⟨⟨Group.rank P, Nat.lt_succ_of_le (rank_le_of_card_two_pow P hP)⟩, rfl⟩
  · intro d P hP hd
    rw [← hd]
    exact hB P hP

end Erdos1160

/-- info: 'Erdos1160.normal_sylow_two_nonnormal_three_classes_le_of_rank_representatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_nonnormal_three_classes_le_of_rank_representatives
