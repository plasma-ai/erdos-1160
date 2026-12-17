module

public import Erdos1160.EightAutomorphismOrder
public import Erdos1160.OddPartThreeSplitCount
public import Erdos1160.PrimeActionConjugacy

@[expose] public section

open CategoryTheory SemidirectProduct

namespace Erdos1160

/-- Groups of order twenty-four with a normal Sylow two-subgroup admit at most
two extension classes for each isomorphism class of Sylow two-subgroup. -/
theorem normal_sylow_two_twentyfour_classes_le : gWith HasNormalSylowTwo 24 ≤ 2 * g 8 := by
  classical
  let X := cls '' {G : FiniteGrp.{0} | Nat.card G = 8}
  let : Fintype X := (classes_finite 8).fintype
  let P (x : X) : FiniteGrp.{0} := x.property.choose
  have hp (x : X) : Nat.card (P x) = 8 := x.property.choose_spec.1
  have hcls (x : X) : cls (P x) = x.val := x.property.choose_spec.2
  let C := Multiplicative (ZMod 3)
  have hactions (x : X) :=
    exists_three_action_representatives (P x) (nine_not_dvd_card_mulAut_order_eight (hp x))
  let ψ (x : X) := (hactions x).choose
  let (K : Type) [Group K] [Finite K] (φ : C →* MulAut K) : Finite (K ⋊[φ] C) :=
    Finite.of_equiv (K × C) SemidirectProduct.equivProd.symm
  let F (s : X × Bool) := cls (FiniteGrp.of (P s.1 ⋊[(if s.2 then ψ s.1 else 1)] C))
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hsub : classesWith HasNormalSylowTwo 24 ⊆ Set.range F := by
    rintro _ ⟨G, ⟨hG, P₀, hP₀⟩, rfl⟩
    obtain ⟨φ, ⟨e⟩⟩ := odd_part_three_split_of_normal_sylow_two (a := 3) P₀ hG hP₀
    let P' := FiniteGrp.of P₀
    have hP' : Nat.card P' = 8 :=
      (sylow_two_order_and_index_of_card_three_mul (a := 3) P₀ hG).1
    let x : X := ⟨cls P', P', hP', rfl⟩
    obtain ⟨u⟩ := (cls_eq_iff P' (P x)).mp (hcls x).symm
    let v := SemidirectProduct.congr' (φ₁ := φ) u (MulEquiv.refl C)
    let φ' : C →* MulAut (P x) := (MulAut.congr u).toMonoidHom.comp (φ.comp (MulEquiv.refl C).symm)
    obtain ⟨b, ⟨w⟩⟩ := (hactions x).choose_spec φ'
    exact ⟨⟨x, b⟩, (cls_eq_iff _ _).2 ⟨((e.trans v).trans w).symm⟩⟩
  calc
    gWith HasNormalSylowTwo 24 ≤ (Set.range F).ncard :=
      Set.ncard_le_ncard hsub (Set.finite_range F)
    _ ≤ Nat.card (X × Bool) := by
      rw [← Set.image_univ, ← Set.ncard_univ]
      exact Set.ncard_image_le
    _ = 2 * g 8 := by
      rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm,
        Nat.card_coe_set_eq]
      rfl

end Erdos1160

/-- info: 'Erdos1160.normal_sylow_two_twentyfour_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_twentyfour_classes_le
