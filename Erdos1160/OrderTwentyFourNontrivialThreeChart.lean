module

public import Erdos1160.OrderTwentyFourNormalTwoActions
import all Erdos1160.OrderTwentyFourNormalTwoActions
import Erdos1160.EightAutomorphismOrder
import Erdos1160.OrderEightPrimeActions
import Erdos1160.TrivialThreeAction
import all Erdos1160.OrderOneTwentyNormalFiveNormalTwo

/-!
# Action models with nonnormal Sylow three at order 24
-/

@[expose] public section

namespace Erdos1160

/-- The order-eight parents admitting nontrivial actions of order three. -/
abbrev OrderEightNontrivialThreeParent := {i : Fin 5 // i = 2 ∨ i = 4}

/-- The nonnormal Sylow three condition selects only the nontrivial
order-three action on the normal Sylow two subgroup. -/
theorem exists_models_order_twenty_four_nontrivial_three_chart (K : Type) [Group K] [Finite K]
    (I : Fin 5 → Type) [∀ i, Finite (I i)]
    (rep : ∀ i, I i → OrderEightParent i →* MulAut K)
    (hRep : ∀ i (φ : OrderEightParent i →* MulAut K),
      ∃ r : I i, ∃ e : MulAut K, (MulAut.congr e).toMonoidHom.comp φ = rep i r) :
    ∃ (M : Type) (_ : Finite M) (model : M → FiniteGrp.{0}),
      Nat.card M ≤ Nat.card (Σ i : OrderEightNontrivialThreeParent, I i.val) * Nat.card {a : MulAut K // a ^ 3 = 1} ∧
        ∀ (H : Type) [Group H] [Finite H], Nat.card H = 24 →
          (∃ P : Subgroup H, P.Normal ∧ Nat.card P = 8) →
            (¬ ∃ Q : Subgroup H, Q.Normal ∧ Nat.card Q = 3) →
            ∀ φ : H →* MulAut K, ∃ i, Nonempty ((K ⋊[φ] H) ≃* model i) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Finite (MulAut K) := Finite.of_injective
    (fun a : MulAut K => (a : K → K)) DFunLike.coe_injective
  have hThree : Nat.card Three = 3 := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  choose β hβ using fun i : Fin 5 => exists_prime_action_representatives (p := 3) hThree
    (nine_not_dvd_card_mulAut_order_eight (P := OrderEightParent i) (by change Nat.card (Fin 8) = 8; simp))
  let Src (i : Fin 5) := OrderEightParent i ⋊[β i] Three
  let (i : Fin 5) : Finite (Src i) :=
    Finite.of_equiv (OrderEightParent i × Three) SemidirectProduct.equivProd.symm
  let (i : Fin 5) (φ : Src i →* MulAut K) : Finite (K ⋊[φ] (Src i)) :=
    Finite.of_equiv (K × Src i) SemidirectProduct.equivProd.symm
  let Cube := {a : MulAut K // a ^ 3 = 1}
  let M := (Σ i : OrderEightNontrivialThreeParent, I i.val) × Cube
  let Spec (i : Fin 5) (r : I i) (a : Cube) (f : Src i →* MulAut K) : Prop :=
    f.comp SemidirectProduct.inl = rep i r ∧ f (SemidirectProduct.inr threeGenerator) = a.val
  let decode (i : Fin 5) (r : I i) (a : Cube) : Src i →* MulAut K :=
    if h : ∃ f, Spec i r a f then h.choose else 1
  let model (s : M) := FiniteGrp.of (K ⋊[decode s.1.1.val s.1.2 s.2] (Src s.1.1.val))
  have hDecode (i : Fin 5) (r : I i) (a : Cube) (f : Src i →* MulAut K)
      (hf : Spec i r a f) : decode i r a = f := by
    have h : ∃ g, Spec i r a g := ⟨f, hf⟩
    change (if h' : ∃ g, Spec i r a g then h'.choose else 1) = f
    rw [dite_eq_left h]
    have hg := h.choose_spec
    apply SemidirectProduct.hom_ext (hg.1.trans hf.1.symm)
    apply MonoidHom.ext
    intro x
    obtain ⟨j, rfl⟩ := three_generator_cover x
    simp only [MonoidHom.comp_apply, map_pow, hg.2, hf.2]
  refine ⟨M, inferInstance, model, ?_, ?_⟩
  · simp [M, Cube, Nat.card_prod]
  intro H _ _ hH hP hno φ
  obtain ⟨P, hPnormal, hPcard⟩ := hP
  let : P.Normal := hPnormal
  obtain ⟨i, ψ, ⟨e₁⟩⟩ := order_twenty_four_normal_eight_split H hH P hPcard
  have hi := order_eight_parent_supports_nontrivial_three_action i ψ
    (three_action_ne_one_of_not_hasNormalThree (G := FiniteGrp.of H) ψ e₁ hno)
  obtain ⟨b, ⟨e₂⟩⟩ := hβ i ψ
  have hb : b = true := by
    by_contra hb
    have he : b = false := by cases b <;> simp_all
    subst b
    let u : H ≃* (OrderEightParent i × Three) :=
      (e₁.trans e₂).trans SemidirectProduct.mulEquivProd
    let π := (MonoidHom.fst (OrderEightParent i) Three).comp u.toMonoidHom
    have hπ : Function.Surjective π := by
      intro x
      obtain ⟨y, hy⟩ := u.surjective (x, 1)
      exact ⟨y, congrArg Prod.fst hy⟩
    have hcard := Subgroup.card_ker_mul_card_range π
    rw [MonoidHom.range_eq_top.mpr hπ, Subgroup.card_top, hH] at hcard
    change Nat.card π.ker * Nat.card (Fin 8) = 24 at hcard
    rw [Nat.card_fin] at hcard
    exact hno ⟨π.ker, inferInstance, by omega⟩
  subst b
  let eH : H ≃* Src i := e₁.trans e₂
  let φ' : Src i →* MulAut K := φ.comp eH.symm.toMonoidHom
  obtain ⟨r, e, he⟩ := hRep i (φ'.comp SemidirectProduct.inl)
  let φ'' : Src i →* MulAut K := (MulAut.congr e).toMonoidHom.comp φ'
  let a : Cube := ⟨φ'' (SemidirectProduct.inr threeGenerator), by
    rw [← map_pow, ← map_pow, show threeGenerator ^ 3 = 1 by decide +kernel, map_one, map_one]⟩
  have hSpec : Spec i r a φ'' := ⟨by simpa only [φ'', MonoidHom.comp_assoc] using he, rfl⟩
  refine ⟨⟨⟨⟨i, hi⟩, r⟩, a⟩, ?_⟩
  change Nonempty ((K ⋊[φ] H) ≃* (K ⋊[decode i r a] (Src i)))
  rw [hDecode i r a φ'' hSpec]
  exact ⟨SemidirectProduct.congr' e eH⟩

end Erdos1160

/--
info: 'Erdos1160.exists_models_order_twenty_four_nontrivial_three_chart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_models_order_twenty_four_nontrivial_three_chart
