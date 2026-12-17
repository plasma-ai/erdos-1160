module

public import Erdos1160.FrattiniSylowThree
public import Erdos1160.OddPartThreeRestrictedSplitCount
public import Erdos1160.PrimeActionConjugacy
public import Erdos1160.PrimeSubgroupCount

import Erdos1160.TrivialThreeAction
import Mathlib.Data.Nat.Choose.Factorization

/-!
# Normal Sylow-two groups of order ninety-six

Frattini ranks at most three give one possible nontrivial extension per
kernel class. Ranks four and five contribute at most four extensions per
kernel class.
-/

@[expose] public section

open CategoryTheory Finset SemidirectProduct

namespace Erdos1160

open scoped Classical in
/-- Count split extensions with no normal Sylow three-subgroup. Each kernel
class is allowed at most `B` representatives, with an extra allowance of `E`
for kernel classes satisfying `bonus`. -/
theorem normal_sylow_two_nonnormal_three_classes_le_of_weighted_representatives (a B E : ℕ)
    (bonus : FiniteGrp.{0} → Prop)
    (hB : ∀ P : FiniteGrp.{0}, Nat.card P = 2 ^ a →
      ∃ A : Type, ∃ _ : Finite A,
        ∃ ψ : A → (Multiplicative (ZMod 3) →* MulAut P),
          Nat.card A ≤ B + (if bonus P then E else 0) ∧
            ∀ φ : Multiplicative (ZMod 3) →* MulAut P, φ ≠ 1 → ∃ i,
              Nonempty (P ⋊[φ] Multiplicative (ZMod 3) ≃* P ⋊[ψ i] Multiplicative (ZMod 3))) :
    gWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalPrime 3 G) (3 * 2 ^ a) ≤
      B * g (2 ^ a) + E * gWith bonus (2 ^ a) := by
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
  let Y := {x : X // bonus (P x)}
  have hY : Nat.card Y ≤ gWith bonus (2 ^ a) := by
    let f (y : Y) : classesWith bonus (2 ^ a) :=
      ⟨y.1.val, ⟨P y.1, ⟨hp y.1, y.property⟩, hcls y.1⟩⟩
    let : Finite (classesWith bonus (2 ^ a)) := (classesWith_finite bonus (2 ^ a)).to_subtype
    apply Nat.card_le_card_of_injective f
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : classesWith bonus (2 ^ a) => z.val) h
  have hbonus : (∑ x : X, if bonus (P x) then E else 0) ≤ E * gWith bonus (2 ^ a) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.mul_le_mul_left _ hY
  calc
    gWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalPrime 3 G) (3 * 2 ^ a) ≤ (Set.range F).ncard :=
      Set.ncard_le_ncard hsub (Set.finite_range F)
    _ ≤ Nat.card (Σ x : X, A x) := by
      rw [← Set.image_univ, ← Set.ncard_univ]
      exact Set.ncard_image_le
    _ = ∑ x : X, Nat.card (A x) := Nat.card_sigma
    _ ≤ ∑ x : X, (B + if bonus (P x) then E else 0) :=
      Finset.sum_le_sum fun x _ => hsize x
    _ = B * g (2 ^ a) + ∑ x : X, if bonus (P x) then E else 0 := by
      rw [Finset.sum_add_distrib]
      simp [hcard, mul_comm]
    _ ≤ B * g (2 ^ a) + E * gWith bonus (2 ^ a) := Nat.add_le_add_left hbonus _

open scoped Classical in
private theorem order_thirty_two_sylow_three_part_le {P : FiniteGrp.{0}}
    (hcard : Nat.card P = 2 ^ 5) (S : Sylow 3 (MulAut P)) :
    Nat.card S ≤ 3 + (if 4 ≤ Group.rank P then 6 else 0) := by
  classical
  have hP : IsPGroup 2 P := IsPGroup.of_card hcard
  have hdvd := (frattini P).card_quotient_dvd_card
  rw [card_frattini_quotient_two_pow_rank hP, hcard] at hdvd
  have hrank : Group.rank P ≤ 5 := (Nat.pow_dvd_pow_iff_le_right Nat.prime_two.one_lt).mp hdvd
  have hvaluation : (Group.rank P / 2).factorial.factorization 3 = 0 :=
    Nat.factorization_factorial_eq_zero_of_lt (by omega)
  have hSylow := card_sylow_three_mulAut_dvd_three_pow_frattini hP S
  rw [hvaluation, add_zero] at hSylow
  have hSylowLe : Nat.card S ≤ 3 ^ (Group.rank P / 2) := Nat.le_of_dvd (by positivity) hSylow
  by_cases h : 4 ≤ Group.rank P
  · simp only [h, ↓reduceIte]
    exact hSylowLe.trans (Nat.pow_le_pow_right (by decide) (show Group.rank P / 2 ≤ 2 by omega))
  · simp only [h, ↓reduceIte]
    exact hSylowLe.trans (Nat.pow_le_pow_right (by decide) (show Group.rank P / 2 ≤ 1 by omega))

/-- At order ninety-six the nontrivial normal Sylow-two family is bounded
by the order-thirty-two count and a bonus for the high-rank kernel classes. -/
theorem normal_sylow_two_nonnormal_three_ninety_six_classes_le :
    gWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 96 ≤
      g 32 + 3 * gWith (fun P => 4 ≤ Group.rank P) 32 := by
  classical
  have h := normal_sylow_two_nonnormal_three_classes_le_of_weighted_representatives
    5 1 3 (fun P => 4 ≤ Group.rank P) ?_
  · simpa only [one_mul, Nat.reducePow, Nat.reduceMul] using h
  · intro P hP
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let S : Sylow 3 (MulAut P) := default
    let : Finite (MulAut P) :=
      Finite.of_injective (fun e : MulAut P => (e : P → P)) DFunLike.coe_injective
    let : Finite (Subgroup S.toSubgroup) :=
      Finite.of_injective (fun H : Subgroup S.toSubgroup => (H : Set S.toSubgroup)) SetLike.coe_injective
    let C := CyclicPrime 3
    have hC : Nat.card C = 3 := by simp [C]
    obtain ⟨ψ, hψ⟩ := exists_nontrivial_prime_action_representatives_in_sylow hC S
    let A := {H : Subgroup S.toSubgroup // Nat.card H = 3}
    refine ⟨A, inferInstance, ψ, ?_, hψ⟩
    have hcount : 2 * Nat.card A + 1 ≤ Nat.card S := three_subgroups_card_bound (G := S.toSubgroup)
    have hcard := order_thirty_two_sylow_three_part_le hP S
    by_cases h : 4 ≤ Group.rank P <;> simp only [h, ↓reduceIte] at hcard ⊢ <;> omega

/-- info: 'Erdos1160.normal_sylow_two_nonnormal_three_ninety_six_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normal_sylow_two_nonnormal_three_ninety_six_classes_le

end Erdos1160
