module

public import Erdos1160.Classes
import Erdos1160.FrattiniCoprimeSylow
import Erdos1160.OrderEightActionCount
import Erdos1160.OrderEightEncoding
import Erdos1160.PrimeCubeCount
import Erdos1160.PrimeSquareSylowSplitCount
import Erdos1160.QuinaryFrattini
import Erdos1160.RestrictedKernelCount
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Groups of order 1000

The normal Sylow subgroup of order 125 splits over a group of order
eight. The elementary abelian kernel is the only class whose Frattini
quotient can have dimension three.
-/

@[expose] public section

open CategoryTheory
open scoped BigOperators

namespace Erdos1160

private abbrev ElementaryFiveCube : FiniteGrp.{0} :=
  FiniteGrp.of (Multiplicative (Fin 3 → ZMod 5))

private def HasOrderEightComplement (N G : FiniteGrp.{0}) : Prop :=
  ∃ Q : FiniteGrp.{0}, Nat.card Q = 8 ∧ HasSplitPresentation N Q G

private theorem card_sylow_two_mulAut_non_elementary_five_cube_le
    (N : FiniteGrp.{0}) (hN : Nat.card N = 125)
    (hne : ¬ Nonempty (N ≃* ElementaryFiveCube)) (S : Sylow 2 (MulAut N)) :
    Nat.card S ≤ 32 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP : IsPGroup 5 N := IsPGroup.of_card (n := 3) hN
  obtain ⟨d, ⟨e⟩⟩ := frattini_prime_coordinates hP
  have hdiv := prime_frattini_dimension_dvd_card e
  rw [hN] at hdiv
  have hd3 : d ≤ 3 :=
    (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 5)).mp hdiv
  have hd : d ≤ 2 := by
    by_contra! h
    have he : d = 3 := by omega
    subst d
    have hquot : Nat.card (N ⧸ frattini N) = 125 := by
      rw [Nat.card_congr e.toEquiv]
      change Nat.card (Fin 3 → ZMod 5) = 125
      rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
      decide
    let f := QuotientGroup.mk' (frattini N)
    have hf := (Nat.bijective_iff_surjective_and_card f).mpr
      ⟨QuotientGroup.mk'_surjective _, hN.trans hquot.symm⟩
    exact hne ⟨(MulEquiv.ofBijective f hf).trans e⟩
  obtain ⟨T, f, hf⟩ := frattini_sylow_gl_embedding (by decide : 5 ≠ 2) hP S e
  refine (Nat.card_le_card_of_injective f hf).trans ?_
  rw [T.card_eq_multiplicity, Matrix.card_GL_field (𝔽 := ZMod 5), ZMod.card]
  interval_cases d <;> decide +kernel

private theorem gWith_orderEightComplement_le (N : FiniteGrp.{0}) {B : ℕ}
    (S : Sylow 2 (MulAut N)) (hS : Nat.card S ≤ B) :
    gWith (HasOrderEightComplement N) 1000 ≤ B + 2 * B * B + B ^ 2 + B ^ 3 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let T := (S : Subgroup (MulAut N))
  let (i : Fin 5) : Finite (OrderEightParent i →* T) := Finite.of_injective
    (fun φ : OrderEightParent i →* T => (φ : OrderEightParent i → T)) DFunLike.coe_injective
  let (i : Fin 5) (φ : OrderEightParent i →* MulAut N) :
      Finite (N ⋊[φ] OrderEightParent i) :=
    Finite.of_equiv (N × OrderEightParent i) SemidirectProduct.equivProd.symm
  let F (s : Σ i : Fin 5, OrderEightParent i →* T) :=
    cls (FiniteGrp.of (N ⋊[T.subtype.comp s.2] OrderEightParent s.1))
  have hsub : classesWith (HasOrderEightComplement N) 1000 ⊆ Set.range F := by
    rintro _ ⟨G, ⟨_, Q, hQ, φ, ⟨e⟩⟩, rfl⟩
    obtain ⟨i, ⟨v⟩⟩ := order_eight_encoded_models Q hQ
    let φ' := (MulAut.congr (MulEquiv.refl N)).toMonoidHom.comp
      (φ.comp v.symm.toMonoidHom)
    let w := SemidirectProduct.congr' (φ₁ := φ) (MulEquiv.refl N) v
    have h2 : IsPGroup 2 (OrderEightParent i) := IsPGroup.of_card (n := 3) (by
      change Nat.card (Fin 8) = 2 ^ 3
      rw [Nat.card_fin]
      decide)
    obtain ⟨ψ, ⟨u⟩⟩ := exists_sylow_action_representatives h2 S φ'
    exact ⟨⟨i, ψ⟩, (cls_eq_iff _ _).mpr ⟨(e.trans (w.trans u)).symm⟩⟩
  have hTwo : Nat.card {x : T // x ^ 2 = 1} ≤ B :=
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans hS
  calc
    _ ≤ (Set.range F).ncard := Set.ncard_le_ncard hsub (Set.finite_range F)
    _ ≤ Nat.card (Σ i : Fin 5, OrderEightParent i →* T) :=
      Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = ∑ i : Fin 5, Nat.card (OrderEightParent i →* T) := Nat.card_sigma
    _ ≤ _ := card_order_eight_model_homs_sum_le hS hTwo

/-- At most 6809792 isomorphism classes have order 1000. -/
theorem g_one_thousand_le_6809792 : g 1000 ≤ 6809792 := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let R (N : FiniteGrp.{0}) := ¬ Nonempty (N ≃* ElementaryFiveCube)
  let A := classesWith (HasOrderEightComplement ElementaryFiveCube) 1000
  let B := classesWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 125 ∧
    R N ∧ HasOrderEightComplement N E) 1000
  have hcount (d : ℕ) (hd : d ∣ 8) (hm : d ≡ 1 [MOD 5]) : d = 1 := by
    have h : ∀ d : Fin 9, d.val ∣ 8 → d.val ≡ 1 [MOD 5] → d.val = 1 := by
      decide +kernel
    exact h ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide : 0 < 8) hd)⟩ hd hm
  have hcover : cls '' {E : FiniteGrp.{0} | Nat.card E = 1000} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨N, hN, Q, hQ, h⟩ :=
      split_of_card_prime_pow_mul_of_unique_sylow_count (p := 5) (a := 3)
        (m := 8) (by decide) hcount G hG
    by_cases he : Nonempty (N ≃* ElementaryFiveCube)
    · obtain ⟨e⟩ := he
      obtain ⟨φ, ⟨v⟩⟩ := h
      exact Or.inl ⟨G, ⟨hG, Q, hQ, _, ⟨v.trans
        (SemidirectProduct.congr' e (MulEquiv.refl Q))⟩⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, N, hN, he, Q, hQ, h⟩, rfl⟩
  have hE : Nat.card ElementaryFiveCube = 125 := by
    change Nat.card (Fin 3 → ZMod 5) = 125
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
    decide
  let S₀ : Sylow 2 (MulAut ElementaryFiveCube) := default
  have hA : A.ncard ≤ 2146432 :=
    gWith_orderEightComplement_le ElementaryFiveCube S₀
      (card_sylow_two_mulAut_order_one_hundred_twenty_five_le hE S₀)
  have hb := gWith_by_restricted_kernel_le R HasOrderEightComplement 125 1000 35872
    (by
      rintro N N' E e ⟨Q, hQ, φ, ⟨v⟩⟩
      exact ⟨Q, hQ, _, ⟨v.trans (SemidirectProduct.congr' e.symm (MulEquiv.refl Q))⟩⟩)
    (by
      intro N hN hne
      let S : Sylow 2 (MulAut N) := default
      exact gWith_orderEightComplement_le N S
        (card_sylow_two_mulAut_non_elementary_five_cube_le N hN hne S))
  have hR : gWith R 125 ≤ 130 :=
    (Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite 125)).trans
      g_one_hundred_twenty_five_le
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le A B
    _ ≤ 6809792 := Nat.add_le_add hA (hb.trans (Nat.mul_le_mul_right _ hR))

/-- info: 'Erdos1160.g_one_thousand_le_6809792' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_one_thousand_le_6809792

end Erdos1160
