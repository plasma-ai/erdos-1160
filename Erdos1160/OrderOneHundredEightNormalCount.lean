module

public import Erdos1160.OrderOneHundredEightActions
public import Erdos1160.OrderOneHundredEightNormalThree
public import Erdos1160.OrderTwentySeven

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160

/-- The finite groups with a normal subgroup of order twenty-seven. -/
def HasNormalOrderTwentySeven (G : FiniteGrp.{0}) : Prop :=
  ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 27

/-- The elementary abelian kernel of order twenty-seven. -/
def elementaryTernaryTwentySeven : FiniteGrp.{0} :=
  FiniteGrp.of (Multiplicative (Fin 3 → ZMod 3))

theorem elementaryTernaryTwentySeven_card : Nat.card elementaryTernaryTwentySeven = 27 := by
  change Nat.card (Fin 3 → ZMod 3) = 27
  rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  decide

/-- Bound the models with a normal subgroup of order twenty-seven using one
Sylow subgroup of the automorphism group for each kernel class. -/
theorem gWith_normal_order_twenty_seven_le_of_sylow
    (hB : ∀ P : FiniteGrp.{0}, Nat.card P = 27 →
      ∃ S : Sylow 2 (MulAut P),
        Nat.card S + Nat.card {x : S // x ^ 2 = 1} ^ 2 ≤ 176 ∧
          (¬ Nonempty (P ≃* elementaryTernaryTwentySeven) →
            Nat.card S + Nat.card {x : S // x ^ 2 = 1} ^ 2 ≤ 52)) :
    gWith HasNormalOrderTwentySeven 108 ≤ 384 := by
  classical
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
  choose S hS using fun x : X => hB (P x) (hp x)
  let T (x : X) := (S x : Subgroup (MulAut (P x)))
  let C := Multiplicative (ZMod 4)
  let K := Multiplicative (ZMod 2 × ZMod 2)
  have hC : IsPGroup 2 C := IsPGroup.of_card (n := 2) (by simp [C])
  have hK : IsPGroup 2 K := IsPGroup.of_card (n := 2) (by simp [K])
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let (x : X) : Finite (MulAut (P x)) :=
    Finite.of_injective (fun e : MulAut (P x) => (e : P x → P x)) DFunLike.coe_injective
  let (x : X) : Finite (C →* T x) := Finite.of_injective
    (fun φ : C →* T x => (φ : C → T x)) DFunLike.coe_injective
  let (x : X) : Finite (K →* T x) := Finite.of_injective
    (fun φ : K →* T x => (φ : K → T x)) DFunLike.coe_injective
  let A (x : X) := (C →* T x) ⊕ (K →* T x)
  let (x : X) : Finite (A x) := by dsimp [A]; infer_instance
  let (H : Type) [Group H] [Finite H] (x : X) (φ : H →* MulAut (P x)) : Finite (P x ⋊[φ] H) :=
    Finite.of_equiv (P x × H) SemidirectProduct.equivProd.symm
  let F (s : Σ x : X, A x) := match s.2 with
    | .inl φ => cls (FiniteGrp.of (P s.1 ⋊[(T s.1).subtype.comp φ] C))
    | .inr φ => cls (FiniteGrp.of (P s.1 ⋊[(T s.1).subtype.comp φ] K))
  have hsub : classesWith HasNormalOrderTwentySeven 108 ⊆ Set.range F := by
    rintro _ ⟨G, ⟨hG, N, hN, hcard⟩, rfl⟩
    let : N.Normal := hN
    obtain ⟨P', hP', hsplit⟩ := order_one_hundred_eight_normal_three_split G hG N hcard
    let x : X := ⟨cls P', P', hP', rfl⟩
    obtain ⟨u⟩ := (cls_eq_iff P' (P x)).mp (hcls x).symm
    rcases hsplit with ⟨φ, ⟨e⟩⟩ | ⟨φ, ⟨e⟩⟩
    · let φ' := (MulAut.congr u).toMonoidHom.comp (φ.comp (MulEquiv.refl C).symm.toMonoidHom)
      let v := SemidirectProduct.congr' (φ₁ := φ) u (MulEquiv.refl C)
      obtain ⟨i, ⟨w⟩⟩ := semidirect_has_sylow_action hC (S x) φ'
      exact ⟨⟨x, Sum.inl i⟩, (cls_eq_iff _ _).2 ⟨(e.trans (v.trans w)).symm⟩⟩
    · let φ' := (MulAut.congr u).toMonoidHom.comp (φ.comp (MulEquiv.refl K).symm.toMonoidHom)
      let v := SemidirectProduct.congr' (φ₁ := φ) u (MulEquiv.refl K)
      obtain ⟨i, ⟨w⟩⟩ := semidirect_has_sylow_action hK (S x) φ'
      exact ⟨⟨x, Sum.inr i⟩, (cls_eq_iff _ _).2 ⟨(e.trans (v.trans w)).symm⟩⟩
  have hsize (x : X) : Nat.card (A x) ≤ 52 + if x = y then 124 else 0 := by
    have h : Nat.card (A x) ≤ Nat.card (T x) + Nat.card {t : T x // t ^ 2 = 1} ^ 2 := by
      change Nat.card ((C →* T x) ⊕ (K →* T x)) ≤ _
      rw [Nat.card_sum]
      exact Nat.add_le_add card_cyclicFour_actions_le card_kleinFour_actions_le
    by_cases hx : x = y
    · simpa only [ite_eq_left hx] using h.trans (hS x).1
    · simp only [ite_eq_right hx, add_zero]
      exact h.trans ((hS x).2 (fun he => hx ((hy x).mp he)))
  have hcard : Fintype.card X = 5 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact g_twenty_seven
  calc
    gWith HasNormalOrderTwentySeven 108 ≤ (Set.range F).ncard :=
      Set.ncard_le_ncard hsub (Set.finite_range F)
    _ ≤ Nat.card (Σ x : X, A x) := by
      rw [← Set.image_univ, ← Set.ncard_univ]
      exact Set.ncard_image_le
    _ = ∑ x : X, Nat.card (A x) := Nat.card_sigma
    _ ≤ ∑ x : X, (52 + if x = y then 124 else 0) := Finset.sum_le_sum fun x _ => hsize x
    _ = 384 := by simp [Finset.sum_add_distrib, hcard]

end Erdos1160

/-- info: 'Erdos1160.gWith_normal_order_twenty_seven_le_of_sylow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_normal_order_twenty_seven_le_of_sylow
