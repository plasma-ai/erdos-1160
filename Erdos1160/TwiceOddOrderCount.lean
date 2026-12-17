module

public import Erdos1160.Classes
public import Mathlib.GroupTheory.Sylow
import Erdos1160.OrderOneHundredEightActions
import Erdos1160.OrderTwoActions
import Erdos1160.SylowCore
import Mathlib.GroupTheory.Transfer

/-!
# Counting groups of twice odd order

Burnside transfer gives a normal odd-order complement to a Sylow two
subgroup. Each split extension is represented by an action of order at
most two in a chosen Sylow two subgroup of the kernel automorphism group.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160

private abbrev Two := Multiplicative (ZMod 2)

private theorem twice_odd_split {G : Type*} [Group G] [Finite G] {k : ℕ}
    (hk : ¬ 2 ∣ k) (hG : Nat.card G = 2 * k) :
    ∃ T : Subgroup G, Nat.card T = k ∧
      ∃ φ : Two →* MulAut T, Nonempty (G ≃* T ⋊[φ] Two) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := Classical.choice inferInstance
  obtain ⟨hP, hIndex⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) hG hk
  have hCyclic : IsCyclic P := isCyclic_of_prime_card hP
  have hMin : (Nat.card G).minFac = 2 :=
    (Nat.minFac_eq_two_iff _).mpr (hG ▸ dvd_mul_right 2 k)
  let T := (MonoidHom.transferSylow P (hCyclic.normalizer_le_centralizer hMin)).ker
  have hT : T.IsComplement' (P : Subgroup G) := hCyclic.isComplement' hMin
  have hTwo : Nat.card Two = 2 := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let u := mulEquivOfPrimeCardEq hP hTwo
  exact ⟨T, hT.index_eq_card.symm.trans hIndex, _,
    ⟨(SemidirectProduct.mulEquivSubgroup hT).symm.trans
      (SemidirectProduct.congr' (MulEquiv.refl T) u)⟩⟩

private theorem card_order_two_homs_le {A : Type*} [Group A] [Finite A] :
    Nat.card (Two →* A) ≤ Nat.card {a : A // a ^ 2 = 1} := by
  let e (φ : Two →* A) : {a : A // a ^ 2 = 1} :=
    ⟨φ orderTwoGenerator, by rw [pow_two, ← map_mul, orderTwoGenerator_mul_self, map_one]⟩
  apply Nat.card_le_card_of_injective e
  intro φ ψ h
  have hGen : φ orderTwoGenerator = ψ orderTwoGenerator := congrArg Subtype.val h
  apply MonoidHom.ext
  intro x
  rcases eq_one_or_orderTwoGenerator x with rfl | rfl
  · simp
  · exact hGen

/-- A uniform budget per odd kernel class plus the extra budget for at most
one exceptional class bounds the number of groups of twice the kernel order. -/
theorem g_two_mul_odd_le_of_sylow_with_exception {k B E : ℕ}
    (hk : ¬ 2 ∣ k) (K₀ : FiniteGrp.{0}) (hK₀ : Nat.card K₀ = k)
    (hB : ∀ K : FiniteGrp.{0}, Nat.card K = k → ∃ S : Sylow 2 (MulAut K),
      Nat.card {a : S // a ^ 2 = 1} ≤ B + E ∧
        (¬ Nonempty (K ≃* K₀) → Nat.card {a : S // a ^ 2 = 1} ≤ B)) :
    g (2 * k) ≤ B * g k + E := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hTwo : IsPGroup 2 Two := IsPGroup.of_card (n := 1) (by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, pow_one])
  let X := cls '' {K : FiniteGrp.{0} | Nat.card K = k}
  let : Fintype X := (classes_finite k).fintype
  let K (x : X) : FiniteGrp.{0} := x.property.choose
  have hK (x : X) : Nat.card (K x) = k := x.property.choose_spec.1
  have hCls (x : X) : cls (K x) = x.val := x.property.choose_spec.2
  let x₀ : X := ⟨cls K₀, K₀, hK₀, rfl⟩
  have hExceptional (x : X) : Nonempty (K x ≃* K₀) ↔ x = x₀ := by
    rw [← cls_eq_iff, hCls x]
    change x.val = x₀.val ↔ x = x₀
    exact Subtype.ext_iff.symm
  choose S hS using fun x : X => hB (K x) (hK x)
  let T (x : X) := (S x : Subgroup (MulAut (K x)))
  let (x : X) : Finite (MulAut (K x)) := Finite.of_injective
    (fun a : MulAut (K x) => (a : K x → K x)) DFunLike.coe_injective
  let (x : X) : Finite (Two →* T x) := Finite.of_injective
    (fun φ : Two →* T x => (φ : Two → T x)) DFunLike.coe_injective
  let (x : X) (φ : Two →* MulAut (K x)) : Finite (K x ⋊[φ] Two) :=
    Finite.of_equiv (K x × Two) SemidirectProduct.equivProd.symm
  let F (s : Σ x : X, Two →* T x) := cls (FiniteGrp.of (K s.1 ⋊[(T s.1).subtype.comp s.2] Two))
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 2 * k} ⊆ Set.range F := by
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨P, hP, φ, ⟨e⟩⟩ := twice_odd_split hk hG
    let P' := FiniteGrp.of P
    let x : X := ⟨cls P', P', hP, rfl⟩
    obtain ⟨u⟩ := (cls_eq_iff P' (K x)).mp (hCls x).symm
    let φ' := (MulAut.congr u).toMonoidHom.comp (φ.comp (MulEquiv.refl Two).symm.toMonoidHom)
    let v := SemidirectProduct.congr' (φ₁ := φ) u (MulEquiv.refl Two)
    obtain ⟨i, ⟨w⟩⟩ := semidirect_has_sylow_action hTwo (S x) φ'
    exact ⟨⟨x, i⟩, (cls_eq_iff _ _).mpr ⟨(e.trans (v.trans w)).symm⟩⟩
  have hSize (x : X) : Nat.card (Two →* T x) ≤ B + if x = x₀ then E else 0 := by
    have h : Nat.card (Two →* T x) ≤ Nat.card {a : T x // a ^ 2 = 1} := card_order_two_homs_le
    by_cases hx : x = x₀
    · rw [ite_eq_left hx]
      exact h.trans (hS x).1
    · simp only [ite_eq_right hx, add_zero]
      exact h.trans ((hS x).2 (fun he => hx ((hExceptional x).mp he)))
  have hCard : Fintype.card X = g k := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    rfl
  calc
    g (2 * k) ≤ (Set.range F).ncard := Set.ncard_le_ncard hcover (Set.finite_range _)
    _ ≤ Nat.card (Σ x : X, Two →* T x) :=
      Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = ∑ x : X, Nat.card (Two →* T x) := Nat.card_sigma
    _ ≤ ∑ x : X, (B + if x = x₀ then E else 0) := Finset.sum_le_sum fun x _ => hSize x
    _ = B * g k + E := by simp [Finset.sum_add_distrib, hCard, Nat.mul_comm]

end Erdos1160

/-- info: 'Erdos1160.g_two_mul_odd_le_of_sylow_with_exception' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_two_mul_odd_le_of_sylow_with_exception
