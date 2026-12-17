module

public import Erdos1160.OrderTwoHundredSixteenNormalSharp
import all Erdos1160.OrderTwoHundredSixteenNormalSharp
import all Erdos1160.OrderOneHundredEightNormalBound
import all Erdos1160.OrderEightSemidihedralActions
import all Erdos1160.OrderEightSemidihedralProductActions
import all Erdos1160.TernarySylowTwoOrderEightHoms
import all Erdos1160.TernarySylowTwoMatrices
import all Erdos1160.TernarySylowTwoBlocks

/-!
# Source-normalized action covers for the order-twenty-seven kernels
-/

@[expose] public section

open CategoryTheory
open scoped MatrixGroups

namespace Erdos1160

private theorem order_eight_action_models_of_order_twenty_seven {P : Type} [Group P] [Finite P]
    (hP : Nat.card P = 27) (S : Sylow 2 (MulAut P)) :
    ∃ (I : Type) (_ : Finite I) (model : I → FiniteGrp.{0}),
      Nat.card I ≤ 272 ∧
      (¬ Nonempty (P ≃* Multiplicative (Fin 3 → ZMod 3)) → Nat.card I ≤ 65) ∧
      ∀ i (φ : OrderEightParent i →* S),
        ∃ j, Nonempty ((P ⋊[S.toSubgroup.subtype.comp φ] OrderEightParent i) ≃* model j) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Finite (MulAut P) :=
    Finite.of_injective (fun e : MulAut P => (e : P → P)) DFunLike.coe_injective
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
    have hh := card_order_eight_model_homs_sum_le hc' hs'
    let (i : Fin 5) : Finite (OrderEightParent i →* S) :=
      Finite.of_injective (fun u : OrderEightParent i →* S => (u : OrderEightParent i → S))
        DFunLike.coe_injective
    let (i : Fin 5) (u : OrderEightParent i →* S) :
        Finite (P ⋊[S.toSubgroup.subtype.comp u] OrderEightParent i) :=
      Finite.of_equiv (P × OrderEightParent i) SemidirectProduct.equivProd.symm
    let I := Σ i : Fin 5, OrderEightParent i →* S
    let model (s : I) := FiniteGrp.of (P ⋊[S.toSubgroup.subtype.comp s.2] OrderEightParent s.1)
    have hI : Nat.card I ≤ 65 := by
      rw [Nat.card_sigma]
      exact hh.trans (by decide)
    exact ⟨I, inferInstance, model, hI.trans (by decide), fun _ => hI,
      fun i a => ⟨⟨i, a⟩, ⟨MulEquiv.refl _⟩⟩⟩
  rcases (show d = 2 ∨ d = 3 by omega) with hd | hd
  · subst d
    obtain ⟨U, hU⟩ := twoSubgroup_sylow
    let u := (T.equiv U).trans (MulEquiv.subgroupCongr hU.symm)
    obtain ⟨I, hI, model, hcard, hcover⟩ := exists_semidihedral_order_eight_action_models
      S.toSubgroup.subtype (u.toMonoidHom.comp f) (u.injective.comp hf)
    exact ⟨I, hI, model, hcard.trans (by decide), fun _ => hcard, hcover⟩
  · subst d
    obtain ⟨U, hU⟩ := threeSubgroup_sylow
    let u := (T.equiv U).trans ((MulEquiv.subgroupCongr hU.symm).trans
      (threeEquiv ternaryTwoSubgroup).symm)
    obtain ⟨I, hI, model, hcard, hcover⟩ := exists_semidihedral_product_order_eight_action_models
      S.toSubgroup.subtype (u.toMonoidHom.comp f) (u.injective.comp hf)
    exact ⟨I, hI, model, hcard, fun hn => (hn (he rfl)).elim, hcover⟩

end Erdos1160
