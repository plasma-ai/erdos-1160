module

public import Erdos1160.OrderOneHundredEightNormalCount
import all Erdos1160.OrderOneHundredEightNormalBound
import Erdos1160.OrderEightActionCount
import Erdos1160.OrderEightEncoding
import Erdos1160.TernarySylowTwoMatrices
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# The normal Sylow three case at order two hundred sixteen

Schur-Zassenhaus splits a normal order-twenty-seven subgroup over one of
five groups of order eight. For each kernel, the action may be conjugated
into a Sylow two subgroup of its automorphism group. The elementary
abelian kernel is the only class of Frattini dimension three.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160

private theorem sylow_action_bounds_order_twenty_seven {P : Type*} [Group P] [Finite P]
    (hP : Nat.card P = 27) (S : Sylow 2 (MulAut P)) :
    (Nat.card S ≤ 32 ∧ Nat.card {x : S // x ^ 2 = 1} ≤ 12) ∧
      (¬ Nonempty (P ≃* Multiplicative (Fin 3 → ZMod 3)) →
        Nat.card S ≤ 16 ∧ Nat.card {x : S // x ^ 2 = 1} ≤ 6) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3 : IsPGroup 3 P := IsPGroup.of_card (n := 3) hP
  obtain ⟨d, ⟨e⟩⟩ := frattini_ternary_coordinates h3
  obtain ⟨hd, he⟩ := order_twenty_seven_frattini_dimension hP e
  obtain ⟨T, f, hf⟩ := frattini_sylow_two_gl_embedding h3 S e
  by_cases ds : d ≤ 1
  · let g := (T : Subgroup (Matrix.GeneralLinearGroup (Fin d) (ZMod 3))).subtype.comp f
    have hg : Function.Injective g := Subtype.val_injective.comp hf
    have hc := card_ternary_gl_le_two_of_dim_le_one d ds
    have hs : Nat.card {x : Matrix.GeneralLinearGroup (Fin d) (ZMod 3) // x ^ 2 = 1} ≤ 2 :=
      (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans hc
    have hc' := (Nat.card_le_card_of_injective g hg).trans hc
    have hs' := (card_square_one_le_of_injective g hg).trans hs
    exact ⟨⟨hc'.trans (by decide), hs'.trans (by decide)⟩,
      fun _ => ⟨hc'.trans (by decide), hs'.trans (by decide)⟩⟩
  have h23 : d = 2 ∨ d = 3 := by omega
  rcases h23 with hd | hd
  · subst d
    obtain ⟨T', hc, hs⟩ := exists_sylow_two_ternary_two
    let u := T.equiv T'
    let g := u.toMonoidHom.comp f
    have hg := u.injective.comp hf
    have hc' := (Nat.card_le_card_of_injective g hg).trans hc.le
    have hs' := (card_square_one_le_of_injective g hg).trans hs.le
    exact ⟨⟨hc'.trans (by decide), hs'.trans (by decide)⟩, fun _ => ⟨hc', hs'⟩⟩
  · subst d
    obtain ⟨T', hc, hs⟩ := exists_sylow_two_ternary_three
    let u := T.equiv T'
    let g := u.toMonoidHom.comp f
    have hg := u.injective.comp hf
    refine ⟨⟨(Nat.card_le_card_of_injective g hg).trans hc.le,
      (card_square_one_le_of_injective g hg).trans hs.le⟩, ?_⟩
    exact fun hne => (hne (he rfl)).elim

/-- At most 6,272 classes of groups of order 216 have a normal subgroup of order 27. -/
theorem g_two_hundred_sixteen_normal_three_le :
    gWith HasNormalOrderTwentySeven 216 ≤ 6272 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let X := cls '' {G : FiniteGrp.{0} | Nat.card G = 27}
  let : Fintype X := (classes_finite 27).fintype
  let P (x : X) : FiniteGrp.{0} := x.property.choose
  have hp (x : X) : Nat.card (P x) = 27 := x.property.choose_spec.1
  have hcls (x : X) : cls (P x) = x.val := x.property.choose_spec.2
  let y : X := ⟨cls elementaryTernaryTwentySeven, elementaryTernaryTwentySeven,
    elementaryTernaryTwentySeven_card, rfl⟩
  have hy (x : X) : Nonempty (P x ≃* elementaryTernaryTwentySeven) ↔ x = y := by
    rw [← cls_eq_iff, hcls x]
    change x.val = y.val ↔ x = y
    exact Subtype.ext_iff.symm
  let (x : X) : Finite (MulAut (P x)) :=
    Finite.of_injective (fun e : MulAut (P x) => (e : P x → P x)) DFunLike.coe_injective
  let S (x : X) : Sylow 2 (MulAut (P x)) := default
  let T (x : X) := (S x : Subgroup (MulAut (P x)))
  let (x : X) (i : Fin 5) : Finite (OrderEightParent i →* T x) := Finite.of_injective
    (fun φ : OrderEightParent i →* T x => (φ : OrderEightParent i → T x)) DFunLike.coe_injective
  let A (x : X) := Σ i : Fin 5, OrderEightParent i →* T x
  let (x : X) : Finite (A x) := by dsimp [A]; infer_instance
  let (x : X) (i : Fin 5) (φ : OrderEightParent i →* MulAut (P x)) :
      Finite (P x ⋊[φ] OrderEightParent i) :=
    Finite.of_equiv (P x × OrderEightParent i) SemidirectProduct.equivProd.symm
  let F (s : Σ x : X, A x) :=
    cls (FiniteGrp.of (P s.1 ⋊[(T s.1).subtype.comp s.2.2] OrderEightParent s.2.1))
  have hsub : classesWith HasNormalOrderTwentySeven 216 ⊆ Set.range F := by
    rintro _ ⟨G, ⟨hG, N, hN, hcard⟩, rfl⟩
    let : N.Normal := hN
    have hindex : N.index = 8 := by
      have h := N.card_mul_index
      rw [hcard, hG] at h
      omega
    have hcop : Nat.Coprime (Nat.card N) N.index := by rw [hcard, hindex]; decide
    obtain ⟨K, hK⟩ := Subgroup.exists_right_complement'_of_coprime hcop
    have hKcard : Nat.card K = 8 := hK.symm.index_eq_card.symm.trans hindex
    obtain ⟨i, ⟨v⟩⟩ := order_eight_encoded_models K hKcard
    let x : X := ⟨cls (FiniteGrp.of N), FiniteGrp.of N, hcard, rfl⟩
    obtain ⟨u⟩ := (cls_eq_iff (FiniteGrp.of N) (P x)).mp (hcls x).symm
    have hSplit : ∃ φ : OrderEightParent i →* MulAut (P x),
        Nonempty (G ≃* P x ⋊[φ] OrderEightParent i) :=
      ⟨_, ⟨(SemidirectProduct.mulEquivSubgroup hK).symm.trans (SemidirectProduct.congr' u v)⟩⟩
    obtain ⟨φ, ⟨e⟩⟩ := hSplit
    have h2 : IsPGroup 2 (OrderEightParent i) := IsPGroup.of_card (n := 3) (by
      change Nat.card (Fin 8) = 2 ^ 3
      rw [Nat.card_fin]
      decide)
    obtain ⟨ψ, ⟨w⟩⟩ := semidirect_has_sylow_action h2 (S x) φ
    exact ⟨⟨x, i, ψ⟩, (cls_eq_iff _ _).mpr ⟨(e.trans w).symm⟩⟩
  have hSize (x : X) : Nat.card (A x) ≤ 680 + if x = y then 2872 else 0 := by
    have h := sylow_action_bounds_order_twenty_seven (hp x) (S x)
    change Nat.card (Σ i : Fin 5, OrderEightParent i →* T x) ≤ _
    rw [Nat.card_sigma]
    by_cases hx : x = y
    · rw [ite_eq_left hx]
      exact card_order_eight_model_homs_sum_le h.1.1 h.1.2
    · simp only [ite_eq_right hx, add_zero]
      have hs := h.2 (fun he => hx ((hy x).mp he))
      exact card_order_eight_model_homs_sum_le hs.1 hs.2
  have hCard : Fintype.card X = 5 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact g_twenty_seven
  calc
    gWith HasNormalOrderTwentySeven 216 ≤ (Set.range F).ncard :=
      Set.ncard_le_ncard hsub (Set.finite_range F)
    _ ≤ Nat.card (Σ x : X, A x) :=
      Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = ∑ x : X, Nat.card (A x) := Nat.card_sigma
    _ ≤ ∑ x : X, (680 + if x = y then 2872 else 0) := Finset.sum_le_sum fun x _ => hSize x
    _ = 6272 := by simp [Finset.sum_add_distrib, hCard]

end Erdos1160

/-- info: 'Erdos1160.g_two_hundred_sixteen_normal_three_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_two_hundred_sixteen_normal_three_le
