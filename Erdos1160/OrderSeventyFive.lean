module

public import Erdos1160.Classes
import all Erdos1160.OrderTwicePrimeSquare
import Erdos1160.PrimeActionConjugacy
import Erdos1160.SylowCore
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# An upper bound for groups of order seventy-five

The Sylow five subgroup is normal. Its cyclic type admits only the trivial
order-three action, and the elementary abelian type has 480 automorphisms.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private abbrev C3 := Multiplicative (ZMod 3)
private abbrev C25 := Multiplicative (ZMod 25)
private abbrev E25 := Multiplicative (ZMod 5 × ZMod 5)

private theorem card_mulAut_elementary_twenty_five : Nat.card (MulAut E25) = 480 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let V := Fin 2 → ZMod 5
  let W := ZMod 5 × ZMod 5
  let e : AddAut V ≃ (V ≃ₗ[ZMod 5] V) :=
    { toFun := fun f => { f with map_smul' := (f.toAddMonoidHom.toZModLinearMap 5).map_smul }
      invFun := LinearEquiv.toAddEquiv
      left_inv := fun f => AddEquiv.ext fun _ => rfl
      right_inv := fun f => LinearEquiv.ext fun _ => rfl }
  let eV : V ≃+ W := (LinearEquiv.finTwoArrow (ZMod 5) (ZMod 5)).toAddEquiv
  let eAut : AddAut W ≃ AddAut V :=
    { toFun := fun f => (eV.trans f).trans eV.symm
      invFun := fun f => (eV.symm.trans f).trans eV
      left_inv := fun f => AddEquiv.ext fun _ => by simp
      right_inv := fun f => AddEquiv.ext fun _ => by simp }
  let m : Matrix.GeneralLinearGroup (Fin 2) (ZMod 5) ≃* (V ≃ₗ[ZMod 5] V) :=
    Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)
  calc
    Nat.card (MulAut E25) = Nat.card (AddAut W) := Nat.card_congr AddEquiv.toMultiplicative.symm
    _ = Nat.card (AddAut V) := Nat.card_congr eAut
    _ = Nat.card (V ≃ₗ[ZMod 5] V) := Nat.card_congr e
    _ = Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 5)) := Nat.card_congr m.toEquiv.symm
    _ = 480 := by
      rw [Matrix.card_GL_field (𝔽 := ZMod 5), ZMod.card]
      norm_num [Finset.prod_range_succ]

private theorem order_seventy_five_models (G : Type) [Group G] [Finite G] (hG : Nat.card G = 75) :
    Nonempty (G ≃* C25 ⋊[(1 : C3 →* MulAut C25)] C3) ∨
      ∃ φ : C3 →* MulAut E25, Nonempty (G ≃* E25 ⋊[φ] C3) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 G := Classical.choice inferInstance
  let Q : Sylow 3 G := Classical.choice inferInstance
  obtain ⟨hP, hPindex⟩ :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 3) hG (by decide)
  have hnum := Nat.le_of_dvd (by decide : 0 < 3) (hPindex ▸ P.card_dvd_index)
  have hmod := card_sylow_modEq_one 5 G
  change Nat.card (Sylow 5 G) % 5 = 1 % 5 at hmod
  let : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp (by omega)
  let : (P : Subgroup G).Normal := P.normal_of_subsingleton
  have hQ : Nat.card Q = 3 := by
    simpa only [pow_one] using
      (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 25) hG (by decide)).1
  have hc : (P : Subgroup G).IsComplement' (Q : Subgroup G) :=
    Subgroup.isComplement'_of_coprime (by rw [hP, hQ, hG]; decide) (by rw [hP, hQ]; decide)
  have hC3 : Nat.card C3 = 3 := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let u : Q ≃* C3 := mulEquivOfPrimeCardEq hQ hC3
  let v := (SemidirectProduct.mulEquivSubgroup hc).symm
  rcases order_prime_square_models Nat.prime_five (FiniteGrp.of P) hP with h | h <;> obtain ⟨e⟩ := h
  · let w := v.trans (SemidirectProduct.congr' e u)
    have hAuto : Nat.card (MulAut C25) = 20 := by
      rw [IsCyclic.card_mulAut, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
      decide
    have hall (φ : C3 →* MulAut C25) : φ = 1 :=
      prime_action_eq_one_of_not_dvd hC3 (by rw [hAuto]; decide) φ
    refine Or.inl ⟨w.trans (SemidirectProduct.congr (MulEquiv.refl _) (MulEquiv.refl _) ?_)⟩
    intro x
    ext y
    simp [hall, MulEquiv.trans_apply]
  · exact Or.inr ⟨_, ⟨v.trans (SemidirectProduct.congr' e u)⟩⟩

/-- At most 481 classes of groups have order seventy-five. -/
theorem g_seventy_five_le_four_hundred_eighty_one : g 75 ≤ 481 := by
  classical
  let : Finite (MulAut E25) := Finite.of_injective
    (fun e : MulAut E25 => (e : E25 → E25)) DFunLike.coe_injective
  let : Finite (C3 →* MulAut E25) := Finite.of_injective
    (fun f : C3 →* MulAut E25 => (f : C3 → MulAut E25)) DFunLike.coe_injective
  let (N : Type) [Group N] [Finite N] (φ : C3 →* MulAut N) : Finite (N ⋊[φ] C3) :=
    Finite.of_equiv (N × C3) SemidirectProduct.equivProd.symm
  let model : Unit ⊕ (C3 →* MulAut E25) → FiniteGrp.{0} :=
    Sum.elim (fun _ => FiniteGrp.of (C25 ⋊[(1 : C3 →* MulAut C25)] C3))
      (fun φ => FiniteGrp.of (E25 ⋊[φ] C3))
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 75} ⊆ Set.range (cls ∘ model) := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order_seventy_five_models G hG with h | ⟨φ, h⟩
    · exact ⟨Sum.inl (), ((cls_eq_iff G _).2 h).symm⟩
    · exact ⟨Sum.inr φ, ((cls_eq_iff G _).2 h).symm⟩
  have hφ : Nat.card (C3 →* MulAut E25) ≤ 480 := by
    obtain ⟨x, hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic C3)
    rw [← card_mulAut_elementary_twenty_five]
    exact Nat.card_le_card_of_injective (fun f : C3 →* MulAut E25 => f x) fun f g he =>
      (MonoidHom.eq_iff_eq_on_generator (fun y => by rw [hx]; exact Subgroup.mem_top y) f g).mpr he
  change (cls '' {G : FiniteGrp.{0} | Nat.card G = 75}).ncard ≤ 481
  calc
    _ ≤ (Set.range (cls ∘ model)).ncard := Set.ncard_le_ncard hcover (Set.finite_range _)
    _ ≤ Nat.card (Unit ⊕ (C3 →* MulAut E25)) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ ≤ 481 := by rw [Nat.card_sum, Nat.card_unique]; omega

/-- info: 'Erdos1160.g_seventy_five_le_four_hundred_eighty_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_seventy_five_le_four_hundred_eighty_one

end Erdos1160
