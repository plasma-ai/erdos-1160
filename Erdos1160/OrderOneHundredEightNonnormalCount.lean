module

public import Erdos1160.OrderOneHundredEightNormalKlein
public import Erdos1160.OrderTwentySeven
public import Erdos1160.KleinOddActionBound
import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open CategoryTheory

private abbrev Klein := Multiplicative (ZMod 2 × ZMod 2)

private theorem nonnormal_three_models_108 (G : FiniteGrp.{0}) (hG : Nat.card G = 108)
    (hN : ¬ ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 27) :
    ∃ P : FiniteGrp.{0}, Nat.card P = 27 ∧
      ∃ φ : P →* MulAut Klein, Nonempty (G ≃* Klein ⋊[φ] P) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 G := Classical.choice inferInstance
  have hP : Nat.card P = 27 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 4) hG (by decide)).1
  obtain ⟨N, hNnormal, hNcard, ⟨eN⟩⟩ := order_one_hundred_eight_normal_klein_of_nonnormal_three hG hN
  let : N.Normal := hNnormal
  have hcomp : N.IsComplement' (P : Subgroup G) :=
    Subgroup.isComplement'_of_coprime (by rw [hNcard, hP, hG]) (by rw [hNcard, hP]; decide)
  let e := (SemidirectProduct.mulEquivSubgroup hcomp).symm
  refine ⟨FiniteGrp.of P, hP, ?_⟩
  change ∃ φ : P →* MulAut Klein, Nonempty (G ≃* Klein ⋊[φ] P)
  exact ⟨_, ⟨e.trans (SemidirectProduct.congr' eN (MulEquiv.refl P))⟩⟩

/-- A bound on actions on the Klein four group bounds the nonnormal Sylow three classes of order 108. -/
theorem gWith_order_one_hundred_eight_nonnormal_three_le_of_action_count
    (B : ℕ) (hB : ∀ P : FiniteGrp.{0}, Nat.card P = 27 → Nat.card (P →* MulAut (Multiplicative (ZMod 2 × ZMod 2))) ≤ B) :
    gWith (fun G : FiniteGrp.{0} => ¬ ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 27) 108 ≤ B * 5 := by
  classical
  let X := cls '' {G : FiniteGrp.{0} | Nat.card G = 27}
  let : Fintype X := (classes_finite 27).fintype
  let P (x : X) : FiniteGrp.{0} := x.property.choose
  have hp (x : X) : Nat.card (P x) = 27 := x.property.choose_spec.1
  have hcls (x : X) : cls (P x) = x.val := x.property.choose_spec.2
  let : Finite (MulAut Klein) := Finite.of_injective
    (fun e : MulAut Klein => (e : Klein → Klein)) DFunLike.coe_injective
  let A (x : X) := P x →* MulAut Klein
  let (x : X) : Finite (A x) := Finite.of_injective
    (fun φ : A x => (φ : P x → MulAut Klein)) DFunLike.coe_injective
  let (D : Type) [Group D] [Finite D] (φ : D →* MulAut Klein) : Finite (Klein ⋊[φ] D) :=
    Finite.of_equiv (Klein × D) SemidirectProduct.equivProd.symm
  let F (s : Σ x : X, A x) := cls (FiniteGrp.of (Klein ⋊[s.2] P s.1))
  have hsub : classesWith (fun G : FiniteGrp.{0} =>
      ¬ ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 27) 108 ⊆ Set.range F := by
    rintro _ ⟨G, ⟨hG, hN⟩, rfl⟩
    obtain ⟨P', hP', φ, ⟨e⟩⟩ := nonnormal_three_models_108 G hG hN
    let x : X := ⟨cls P', P', hP', rfl⟩
    obtain ⟨u⟩ := (cls_eq_iff P' (P x)).mp (hcls x).symm
    let v := SemidirectProduct.congr' (φ₁ := φ) (MulEquiv.refl Klein) u
    exact ⟨⟨x, _⟩, (cls_eq_iff _ _).2 ⟨(e.trans v).symm⟩⟩
  have hcard : Fintype.card X = g 27 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    rfl
  calc
    _ ≤ (Set.range F).ncard := Set.ncard_le_ncard hsub (Set.finite_range F)
    _ ≤ Nat.card (Σ x : X, A x) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = ∑ x : X, Nat.card (A x) := Nat.card_sigma
    _ ≤ ∑ _ : X, B := Finset.sum_le_sum fun x _ => hB (P x) (hp x)
    _ = B * g 27 := by simp [hcard, mul_comm]
    _ ≤ B * 5 := Nat.mul_le_mul_left _ g_twenty_seven_le_five

/-- info: 'Erdos1160.gWith_order_one_hundred_eight_nonnormal_three_le_of_action_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gWith_order_one_hundred_eight_nonnormal_three_le_of_action_count

/-- At most 135 group classes of order 108 have a nonnormal Sylow three subgroup. -/
theorem gWith_order_one_hundred_eight_nonnormal_three_le :
    gWith (fun G : FiniteGrp.{0} => ¬ ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 27) 108 ≤ 135 :=
  gWith_order_one_hundred_eight_nonnormal_three_le_of_action_count 27
    (fun _ hP => card_klein_four_actions_of_order_twenty_seven_le hP)

/-- info: 'Erdos1160.gWith_order_one_hundred_eight_nonnormal_three_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gWith_order_one_hundred_eight_nonnormal_three_le

end Erdos1160
