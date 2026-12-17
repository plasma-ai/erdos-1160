module

public import Erdos1160.Classes
public import Erdos1160.OrderEightEncoding
public import Mathlib.GroupTheory.SemidirectProduct
import Erdos1160.EightAutomorphismOrder
import Erdos1160.OrderEightPrimeActions
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# Actions of groups of order twenty-four with normal Sylow two

A group in this family splits as an order-eight group by a cyclic group
of order three. Each action is determined by its restriction to the
order-eight subgroup and the image of the cyclic generator.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

private abbrev Three := Multiplicative (ZMod 3)
private def threeGenerator : Three := Multiplicative.ofAdd 1

private theorem three_generator_cover : ∀ x : Three, ∃ j : Fin 3, x = threeGenerator ^ j.val := by
  decide +kernel

private theorem order_twenty_four_normal_eight_split (H : Type) [Group H] [Finite H]
    (hH : Nat.card H = 24) (P : Subgroup H) [P.Normal] (hP : Nat.card P = 8) :
    ∃ (i : Fin 5) (ψ : Three →* MulAut (OrderEightParent i)),
      Nonempty (H ≃* OrderEightParent i ⋊[ψ] Three) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hIndex : P.index = 3 := by
    have h := P.card_mul_index
    rw [hP, hH] at h
    omega
  have hcop : Nat.Coprime (Nat.card P) P.index := by rw [hP, hIndex]; decide
  obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  have hQcard : Nat.card Q = 3 := hQ.symm.index_eq_card.symm.trans hIndex
  have hThree : Nat.card Three = 3 := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  obtain ⟨i, ⟨eP⟩⟩ := order_eight_encoded_models P hP
  let eQ := mulEquivOfPrimeCardEq hQcard hThree
  exact ⟨i, _, ⟨(SemidirectProduct.mulEquivSubgroup hQ).symm.trans
    (SemidirectProduct.congr' eP eQ)⟩⟩

/-- A conjugacy chart for restrictions to the order-eight subgroup gives
an action chart for the whole order-twenty-four group. -/
theorem exists_models_order_twenty_four_normal_eight_actions (K : Type) [Group K] [Finite K]
    (I : Fin 5 → Type) [∀ i, Finite (I i)]
    (rep : ∀ i, I i → OrderEightParent i →* MulAut K)
    (hRep : ∀ i (φ : OrderEightParent i →* MulAut K),
      ∃ r : I i, ∃ e : MulAut K, (MulAut.congr e).toMonoidHom.comp φ = rep i r) :
    ∃ (M : Type) (_ : Finite M) (model : M → FiniteGrp.{0}),
      Nat.card M ≤ Nat.card (Σ i, I i) * 2 * Nat.card {a : MulAut K // a ^ 3 = 1} ∧
        ∀ (H : Type) [Group H] [Finite H], Nat.card H = 24 →
          (∃ P : Subgroup H, P.Normal ∧ Nat.card P = 8) →
            ∀ φ : H →* MulAut K, ∃ i, Nonempty ((K ⋊[φ] H) ≃* model i) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Finite (MulAut K) := Finite.of_injective
    (fun a : MulAut K => (a : K → K)) DFunLike.coe_injective
  have hThree : Nat.card Three = 3 := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  choose β hβ using fun i : Fin 5 => exists_prime_action_representatives (p := 3) hThree
    (nine_not_dvd_card_mulAut_order_eight (P := OrderEightParent i) (by change Nat.card (Fin 8) = 8; simp))
  let δ (i : Fin 5) (b : Bool) := if b then β i else 1
  let Src (i : Fin 5) (b : Bool) := OrderEightParent i ⋊[δ i b] Three
  let (i : Fin 5) (b : Bool) : Finite (Src i b) :=
    Finite.of_equiv (OrderEightParent i × Three) SemidirectProduct.equivProd.symm
  let (i : Fin 5) (b : Bool) (φ : Src i b →* MulAut K) : Finite (K ⋊[φ] (Src i b)) :=
    Finite.of_equiv (K × Src i b) SemidirectProduct.equivProd.symm
  let Cube := {a : MulAut K // a ^ 3 = 1}
  let M := (Σ i, I i) × Bool × Cube
  let Spec (i : Fin 5) (r : I i) (b : Bool) (a : Cube) (f : Src i b →* MulAut K) : Prop :=
    f.comp SemidirectProduct.inl = rep i r ∧ f (SemidirectProduct.inr threeGenerator) = a.val
  let decode (i : Fin 5) (r : I i) (b : Bool) (a : Cube) : Src i b →* MulAut K :=
    if h : ∃ f, Spec i r b a f then h.choose else 1
  let model (s : M) := FiniteGrp.of (K ⋊[decode s.1.1 s.1.2 s.2.1 s.2.2] (Src s.1.1 s.2.1))
  have hDecode (i : Fin 5) (r : I i) (b : Bool) (a : Cube) (f : Src i b →* MulAut K)
      (hf : Spec i r b a f) : decode i r b a = f := by
    have h : ∃ g, Spec i r b a g := ⟨f, hf⟩
    change (if h' : ∃ g, Spec i r b a g then h'.choose else 1) = f
    rw [dite_eq_left h]
    have hg := h.choose_spec
    apply SemidirectProduct.hom_ext (hg.1.trans hf.1.symm)
    apply MonoidHom.ext
    intro x
    obtain ⟨j, rfl⟩ := three_generator_cover x
    simp only [MonoidHom.comp_apply, map_pow, hg.2, hf.2]
  refine ⟨M, inferInstance, model, ?_, ?_⟩
  · simp [M, Cube, Nat.card_prod, Nat.mul_assoc]
  intro H _ _ hH hP φ
  obtain ⟨P, hPnormal, hPcard⟩ := hP
  let : P.Normal := hPnormal
  obtain ⟨i, ψ, ⟨e₁⟩⟩ := order_twenty_four_normal_eight_split H hH P hPcard
  obtain ⟨b, ⟨e₂⟩⟩ := hβ i ψ
  let eH : H ≃* Src i b := e₁.trans e₂
  let φ' : Src i b →* MulAut K := φ.comp eH.symm.toMonoidHom
  obtain ⟨r, e, he⟩ := hRep i (φ'.comp SemidirectProduct.inl)
  let φ'' : Src i b →* MulAut K := (MulAut.congr e).toMonoidHom.comp φ'
  let a : Cube := ⟨φ'' (SemidirectProduct.inr threeGenerator), by
    rw [← map_pow, ← map_pow, show threeGenerator ^ 3 = 1 by decide +kernel, map_one, map_one]⟩
  have hSpec : Spec i r b a φ'' := ⟨by simpa only [φ'', MonoidHom.comp_assoc] using he, rfl⟩
  refine ⟨⟨⟨i, r⟩, b, a⟩, ?_⟩
  change Nonempty ((K ⋊[φ] H) ≃* (K ⋊[decode i r b a] (Src i b)))
  rw [hDecode i r b a φ'' hSpec]
  exact ⟨SemidirectProduct.congr' e eH⟩

end Erdos1160

/-- info: 'Erdos1160.exists_models_order_twenty_four_normal_eight_actions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_models_order_twenty_four_normal_eight_actions
