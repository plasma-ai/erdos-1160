module

public import Erdos1160.OrderFourAndSix
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Sylow

@[expose] public section

set_option autoImplicit false

open MulAction
open scoped Pointwise

namespace Erdos1160

/-- Any prime-power action is isomorphic to an action into a chosen Sylow subgroup
of the automorphism group. -/
theorem semidirect_has_sylow_action {p : ℕ} [Fact p.Prime] {N H : Type*}
    [Group N] [Finite N] [Group H] (hH : IsPGroup p H) (S : Sylow p (MulAut N))
    (φ : H →* MulAut N) :
    ∃ ψ : H →* (S : Subgroup (MulAut N)),
      Nonempty (N ⋊[φ] H ≃* N ⋊[((S : Subgroup (MulAut N)).subtype.comp ψ)] H) := by
  let : Finite (MulAut N) := Finite.of_injective (fun f : MulAut N => (f : N → N)) DFunLike.coe_injective
  have hQ : IsPGroup p φ.range := hH.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  obtain ⟨T, hT⟩ := hQ.exists_le_sylow
  obtain ⟨u, hu⟩ := exists_smul_eq (MulAut N) T S
  let φ' := (MulAut.congr u).toMonoidHom.comp φ
  have hφ (x : H) : φ' x ∈ (S : Subgroup (MulAut N)) := by
    have hx : φ x ∈ (T : Subgroup (MulAut N)) := hT ⟨x, rfl⟩
    change MulAut.conj u (φ x) ∈ (S : Subgroup (MulAut N))
    rw [← hu, Sylow.coe_subgroup_smul]
    exact Subgroup.smul_mem_pointwise_smul (φ x) (MulAut.conj u) _ hx
  let ψ := φ'.codRestrict (S : Subgroup (MulAut N)) hφ
  exact ⟨ψ, ⟨SemidirectProduct.congr' (φ₁ := φ) u (MulEquiv.refl H)⟩⟩

private def cyclicFourGenerator : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1

private theorem cyclicFourGenerator_cover :
    ∀ x : Multiplicative (ZMod 4), ∃ i : Fin 4, x = cyclicFourGenerator ^ i.val := by
  decide +kernel

/-- A cyclic four action is determined by one generator image. -/
theorem card_cyclicFour_actions_le {S : Type*} [Group S] [Finite S] :
    Nat.card (Multiplicative (ZMod 4) →* S) ≤ Nat.card S := by
  apply Nat.card_le_card_of_injective (fun f => f cyclicFourGenerator)
  intro f g h
  apply MonoidHom.ext
  intro x
  obtain ⟨i, rfl⟩ := cyclicFourGenerator_cover x
  change f cyclicFourGenerator = g cyclicFourGenerator at h
  rw [map_pow, map_pow, h]

private def kleinFourFirst : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (1, 0)
private def kleinFourSecond : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (0, 1)

private theorem klein_four_cover :
    ∀ x : Multiplicative (ZMod 2 × ZMod 2),
      x = 1 ∨ x = kleinFourFirst ∨ x = kleinFourSecond ∨ x = kleinFourFirst * kleinFourSecond := by
  decide +kernel

private theorem klein_four_first_sq : kleinFourFirst ^ 2 = 1 := by decide +kernel
private theorem klein_four_second_sq : kleinFourSecond ^ 2 = 1 := by decide +kernel

/-- The two generator images of a Klein four action each have square one. -/
theorem card_kleinFour_actions_le {S : Type*} [Group S] [Finite S] :
    Nat.card (Multiplicative (ZMod 2 × ZMod 2) →* S) ≤ Nat.card {x : S // x ^ 2 = 1} ^ 2 := by
  let I := {x : S // x ^ 2 = 1}
  let e (f : Multiplicative (ZMod 2 × ZMod 2) →* S) : I × I :=
    (⟨f kleinFourFirst, by rw [← map_pow, klein_four_first_sq, map_one]⟩,
      ⟨f kleinFourSecond, by rw [← map_pow, klein_four_second_sq, map_one]⟩)
  have he : Function.Injective e := by
    intro f g h
    have hfst : f kleinFourFirst = g kleinFourFirst := congrArg (fun z : I × I => z.1.val) h
    have hsnd : f kleinFourSecond = g kleinFourSecond := congrArg (fun z : I × I => z.2.val) h
    apply MonoidHom.ext
    intro x
    rcases klein_four_cover x with rfl | rfl | rfl | rfl
    · rw [map_one, map_one]
    · exact hfst
    · exact hsnd
    · rw [map_mul, map_mul, hfst, hsnd]
  have h := Nat.card_le_card_of_injective e he
  rwa [Nat.card_prod, ← pow_two] at h

end Erdos1160

/-- info: 'Erdos1160.semidirect_has_sylow_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.semidirect_has_sylow_action
