module

public import Erdos1160.NormalPrime
public import Erdos1160.OddPartThreeSplitCount

import Erdos1160.TrivialThreeAction

@[expose] public section

open CategoryTheory Finset SemidirectProduct

namespace Erdos1160

open scoped Classical in
/-- Count split extensions with no normal Sylow three-subgroup. Each kernel
class is allowed at most `B` representatives, with an extra allowance of `E`
for the class of `Q`. -/
theorem normal_sylow_two_nonnormal_three_classes_le_of_representatives (a B E : ℕ)
    (Q : FiniteGrp.{0})
    (hB : ∀ P : FiniteGrp.{0}, Nat.card P = 2 ^ a →
      ∃ A : Type, ∃ _ : Finite A,
        ∃ ψ : A → (Multiplicative (ZMod 3) →* MulAut P),
          Nat.card A ≤ B + (if cls P = cls Q then E else 0) ∧
            ∀ φ : Multiplicative (ZMod 3) →* MulAut P, φ ≠ 1 → ∃ i,
              Nonempty (P ⋊[φ] Multiplicative (ZMod 3) ≃* P ⋊[ψ i] Multiplicative (ZMod 3))) :
    gWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalPrime 3 G) (3 * 2 ^ a) ≤
      B * g (2 ^ a) + E := by
  classical
  let X := cls '' {G : FiniteGrp.{0} | Nat.card G = 2 ^ a}
  let : Fintype X := (classes_finite (2 ^ a)).fintype
  let P (x : X) : FiniteGrp.{0} := x.property.choose
  have hp (x : X) : Nat.card (P x) = 2 ^ a := x.property.choose_spec.1
  have hcls (x : X) : cls (P x) = x.val := x.property.choose_spec.2
  let C := Multiplicative (ZMod 3)
  choose A hfin ψ hsize hrep using fun x : X => hB (P x) (hp x)
  let (x : X) : Finite (A x) := hfin x
  let (K : Type) [Group K] [Finite K] (φ : C →* MulAut K) : Finite (K ⋊[φ] C) :=
    Finite.of_equiv (K × C) SemidirectProduct.equivProd.symm
  let F (s : Σ x : X, A x) := cls (FiniteGrp.of (P s.1 ⋊[ψ s.1 s.2] C))
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hsub : classesWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalPrime 3 G)
      (3 * 2 ^ a) ⊆ Set.range F := by
    rintro _ ⟨G, ⟨hG, ⟨P₀, hP₀⟩, hno⟩, rfl⟩
    obtain ⟨φ, ⟨e⟩⟩ := odd_part_three_split_of_normal_sylow_two P₀ hG hP₀
    let P' := FiniteGrp.of P₀
    have hP' : Nat.card P' = 2 ^ a := (sylow_two_order_and_index_of_card_three_mul P₀ hG).1
    let x : X := ⟨cls P', P', hP', rfl⟩
    obtain ⟨u⟩ := (cls_eq_iff P' (P x)).mp (hcls x).symm
    let φ' := (MulAut.congr u).toMonoidHom.comp (φ.comp (MulEquiv.refl C).symm.toMonoidHom)
    let v := SemidirectProduct.congr' (φ₁ := φ) u (MulEquiv.refl C)
    have hφ' : φ' ≠ 1 := three_action_ne_one_of_not_hasNormalThree φ' (e.trans v) hno
    obtain ⟨i, ⟨w⟩⟩ := hrep x φ' hφ'
    exact ⟨⟨x, i⟩, (cls_eq_iff _ _).2 ⟨((e.trans v).trans w).symm⟩⟩
  have hcard : Fintype.card X = g (2 ^ a) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    rfl
  have hbonus : (∑ x : X, if cls (P x) = cls Q then E else 0) ≤ E := by
    simp only [hcls]
    by_cases hQ : cls Q ∈ X
    · let q : X := ⟨cls Q, hQ⟩
      rw [Finset.sum_eq_single q]
      · simp [q]
      · intro x _ hne
        have hx : x.val ≠ cls Q := fun h => hne (Subtype.ext h)
        simp [hx]
      · simp
    · rw [Finset.sum_eq_zero]
      · exact Nat.zero_le E
      · intro x _
        have hx : x.val ≠ cls Q := fun h => hQ (h ▸ x.property)
        simp [hx]
  calc
    gWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalPrime 3 G) (3 * 2 ^ a) ≤ (Set.range F).ncard :=
      Set.ncard_le_ncard hsub (Set.finite_range F)
    _ ≤ Nat.card (Σ x : X, A x) := by
      rw [← Set.image_univ, ← Set.ncard_univ]
      exact Set.ncard_image_le
    _ = ∑ x : X, Nat.card (A x) := Nat.card_sigma
    _ ≤ ∑ x : X, (B + if cls (P x) = cls Q then E else 0) :=
      Finset.sum_le_sum fun x _ => hsize x
    _ = B * g (2 ^ a) + ∑ x : X, if cls (P x) = cls Q then E else 0 := by
      rw [Finset.sum_add_distrib]
      simp [hcard, mul_comm]
    _ ≤ B * g (2 ^ a) + E := Nat.add_le_add_left hbonus _

end Erdos1160

/-- info: 'Erdos1160.normal_sylow_two_nonnormal_three_classes_le_of_representatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_nonnormal_three_classes_le_of_representatives
