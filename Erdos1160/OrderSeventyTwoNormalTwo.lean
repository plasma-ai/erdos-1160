module

public import Erdos1160.OddPartThreeSplitCount
import all Erdos1160.OrderTwicePrimeSquare
import Erdos1160.EightAutomorphismOrder
import Erdos1160.OrderEight
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# Order seventy-two with normal Sylow two

The normal Sylow subgroup of order eight has a complement of order nine.
Conjugate the image of its action into a fixed Sylow three subgroup of the
automorphism group, which has order at most three. One or two generator
images then determine the action, according to the type of the complement.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory MulAction
open scoped Pointwise

namespace Erdos1160

private abbrev CyclicNine := Multiplicative (ZMod 9)
private abbrev ElementaryNine := Multiplicative (ZMod 3 × ZMod 3)

private theorem cyclic_nine_card : Nat.card CyclicNine = 9 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private theorem elementary_nine_card : Nat.card ElementaryNine = 9 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]

private theorem card_cyclic_nine_hom_le (T : Type) [Group T] [Finite T] :
    Nat.card (CyclicNine →* T) ≤ Nat.card T := by
  obtain ⟨x, hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic CyclicNine)
  refine Nat.card_le_card_of_injective (fun φ : CyclicNine →* T => φ x) ?_
  intro φ ψ h
  exact (MonoidHom.eq_iff_eq_on_generator (fun y => by rw [hx]; exact Subgroup.mem_top y) φ ψ).mpr h

private theorem card_elementary_nine_hom_le (T : Type) [Group T] [Finite T] :
    Nat.card (ElementaryNine →* T) ≤ (Nat.card T) ^ 2 := by
  let x : ElementaryNine := Multiplicative.ofAdd ((1 : ZMod 3), 0)
  let y : ElementaryNine := Multiplicative.ofAdd ((0 : ZMod 3), 1)
  have hgen : ∀ z : ElementaryNine, ∃ a b : Fin 3, z = x ^ a.val * y ^ b.val := by
    decide +kernel
  rw [pow_two, ← Nat.card_prod]
  refine Nat.card_le_card_of_injective (fun φ : ElementaryNine →* T => (φ x, φ y)) ?_
  intro φ ψ h
  have hx : φ x = ψ x := congrArg Prod.fst h
  have hy : φ y = ψ y := congrArg Prod.snd h
  apply MonoidHom.ext
  intro z
  obtain ⟨a, b, rfl⟩ := hgen z
  simp only [map_mul, map_pow, hx, hy]

private theorem semidirect_of_action_in_sylow {G C P : Type} [Group G] [Group C] [Group P]
    [Finite P] [Fact (Nat.Prime 3)] (hC : IsPGroup 3 C)
    {φ : C →* MulAut P} (S : Sylow 3 (MulAut P)) (e : G ≃* P ⋊[φ] C) :
    ∃ ψ : C →* S, Nonempty (G ≃* P ⋊[S.toSubgroup.subtype.comp ψ] C) := by
  let : Finite (MulAut P) := Finite.of_injective
    (fun e : MulAut P => (e : P → P)) DFunLike.coe_injective
  obtain ⟨R, hR⟩ := (hC.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective).exists_le_sylow
  obtain ⟨a, ha⟩ := exists_smul_eq (MulAut P) R S
  have hMap := congrArg (fun T : Sylow 3 (MulAut P) => (T : Subgroup (MulAut P))) ha
  rw [Sylow.coe_subgroup_smul] at hMap
  let ψ : C →* S := ((MulAut.conj a).toMonoidHom.comp φ).codRestrict S.toSubgroup fun x => by
    rw [← hMap]
    exact Subgroup.mem_map.mpr ⟨φ x, hR ⟨x, rfl⟩, rfl⟩
  exact ⟨ψ, ⟨e.trans (SemidirectProduct.congr' a (MulEquiv.refl C))⟩⟩

/-- At most sixty groups of order seventy-two have a normal Sylow two subgroup. -/
theorem g_seventy_two_normal_sylow_two_le_sixty : gWith HasNormalSylowTwo 72 ≤ 60 := by
  classical
  let X := cls '' {G : FiniteGrp.{0} | Nat.card G = 8}
  let : Fintype X := (classes_finite 8).fintype
  let P (x : X) : FiniteGrp.{0} := x.property.choose
  have hP (x : X) : Nat.card (P x) = 8 := x.property.choose_spec.1
  have hcls (x : X) : cls (P x) = x.val := x.property.choose_spec.2
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let (x : X) : Finite (MulAut (P x)) := Finite.of_injective
    (fun e : MulAut (P x) => (e : P x → P x)) DFunLike.coe_injective
  let S (x : X) : Sylow 3 (MulAut (P x)) := Classical.choice inferInstance
  let A (x : X) := (CyclicNine →* S x) ⊕ (ElementaryNine →* S x)
  let (x : X) (C : Type) [Group C] [Finite C] : Finite (C →* S x) := Finite.of_injective
    (fun φ : C →* S x => (φ : C → S x)) DFunLike.coe_injective
  let (K C : Type) [Group K] [Group C] [Finite K] [Finite C]
      (φ : C →* MulAut K) : Finite (K ⋊[φ] C) :=
    Finite.of_equiv (K × C) SemidirectProduct.equivProd.symm
  let model (x : X) : A x → FiniteGrp.{0}
    | Sum.inl φ => FiniteGrp.of ((P x) ⋊[(S x).toSubgroup.subtype.comp φ] CyclicNine)
    | Sum.inr φ => FiniteGrp.of ((P x) ⋊[(S x).toSubgroup.subtype.comp φ] ElementaryNine)
  let F (s : Σ x : X, A x) := cls (model s.1 s.2)
  have hcover : classesWith HasNormalSylowTwo 72 ⊆ Set.range F := by
    rintro _ ⟨G, ⟨hG, P₀, hP₀⟩, rfl⟩
    let : (P₀ : Subgroup G).Normal := hP₀
    obtain ⟨hcard, hindex⟩ := sylow_card_index_of_card_eq_prime_pow_mul P₀
      (a := 3) (k := 9) hG (by decide)
    have hcop : Nat.Coprime (Nat.card P₀) P₀.index := by rw [hcard, hindex]; decide
    obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime hcop
    have hcardQ : Nat.card Q = 9 := hQ.symm.index_eq_card.symm.trans hindex
    let P' := FiniteGrp.of P₀
    let x : X := ⟨cls P', P', hcard, rfl⟩
    obtain ⟨u⟩ := (cls_eq_iff P' (P x)).mp (hcls x).symm
    let e := (SemidirectProduct.mulEquivSubgroup hQ).symm
    rcases order_prime_square_models Nat.prime_three (FiniteGrp.of Q) hcardQ with hC | hE
    · obtain ⟨v⟩ := hC
      obtain ⟨ψ, ⟨t⟩⟩ := semidirect_of_action_in_sylow
        (IsPGroup.of_card (n := 2) cyclic_nine_card) (S x) (e.trans (SemidirectProduct.congr' u v))
      exact ⟨⟨x, Sum.inl ψ⟩, (cls_eq_iff _ _).2 ⟨t.symm⟩⟩
    · obtain ⟨v⟩ := hE
      obtain ⟨ψ, ⟨t⟩⟩ := semidirect_of_action_in_sylow
        (IsPGroup.of_card (n := 2) elementary_nine_card) (S x)
        (e.trans (SemidirectProduct.congr' u v))
      exact ⟨⟨x, Sum.inr ψ⟩, (cls_eq_iff _ _).2 ⟨t.symm⟩⟩
  have hsize : Fintype.card X = g 8 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    rfl
  have hA (x : X) : Nat.card (A x) ≤ 12 := by
    have hS := card_three_automorphism_group_order_eight (A := S x) (S x).isPGroup' (hP x)
    rw [Nat.card_sum]
    exact Nat.add_le_add ((card_cyclic_nine_hom_le (S x)).trans hS)
      ((card_elementary_nine_hom_le (S x)).trans (Nat.pow_le_pow_left hS 2))
  calc
    _ ≤ (Set.range F).ncard := Set.ncard_le_ncard hcover (Set.finite_range F)
    _ ≤ Nat.card (Σ x : X, A x) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = ∑ x : X, Nat.card (A x) := Nat.card_sigma
    _ ≤ ∑ _ : X, 12 := Finset.sum_le_sum fun x _ => hA x
    _ = 12 * g 8 := by simp [hsize, mul_comm]
    _ ≤ 60 := Nat.mul_le_mul_left 12 g_eight_le_five

/-- info: 'Erdos1160.g_seventy_two_normal_sylow_two_le_sixty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_seventy_two_normal_sylow_two_le_sixty

end Erdos1160
