module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Actions of groups of order nine on the Klein four group

An automorphism of the Klein four group acts faithfully on its three
nonidentity elements. The image of an odd-order group acts by even
permutations, leaving at most three choices for each generator.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

private abbrev Klein := Multiplicative (ZMod 2 × ZMod 2)
private abbrev Nonidentity := {x : Klein // x ≠ 1}
private abbrev CyclicNine := Multiplicative (ZMod 9)
private abbrev ElementaryNine := Multiplicative (ZMod 3 × ZMod 3)

private def kleinPerm : MulAut Klein →* Equiv.Perm Nonidentity where
  toFun e := e.toEquiv.subtypeEquiv fun x => by
    change x ≠ 1 ↔ e x ≠ 1
    have hx : e x = 1 ↔ x = 1 := by
      simpa only [map_one] using (e.injective.eq_iff : e x = e 1 ↔ x = 1)
    exact not_congr hx.symm
  map_one' := Equiv.ext fun _ => Subtype.ext rfl
  map_mul' _ _ := Equiv.ext fun _ => Subtype.ext rfl

private theorem kleinPerm_injective : Function.Injective kleinPerm := by
  intro e f h
  apply MulEquiv.ext
  intro x
  by_cases hx : x = 1
  · simp [hx]
  · exact congrArg (fun σ : Equiv.Perm Nonidentity => (σ ⟨x, hx⟩).val) h

private theorem card_alternating_nonidentity : Nat.card (alternatingGroup Nonidentity) = 3 := by
  have hcard : Fintype.card Nonidentity = 3 := by decide +kernel
  rw [← Nat.card_eq_fintype_card] at hcard
  have : Nontrivial Nonidentity := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  rw [nat_card_alternatingGroup, hcard]
  decide

private noncomputable def actionValue {G : Type} [Group G] (hG : Nat.card G = 9)
    (φ : G →* MulAut Klein) (x : G) : alternatingGroup Nonidentity := by
  refine ⟨kleinPerm (φ x), Equiv.Perm.mem_alternatingGroup.mpr ?_⟩
  let f := Equiv.Perm.sign.comp (kleinPerm.comp φ)
  change f x = 1
  apply orderOf_eq_one_iff.mp
  have h9 : orderOf (f x) ∣ 9 := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [← hG, ← map_pow, pow_card_eq_one', map_one]
  have h2 : orderOf (f x) ∣ 2 := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_units_int] using orderOf_dvd_natCard (f x)
  exact Nat.dvd_one.mp (Nat.dvd_gcd h9 h2)

private theorem actionValue_eq_iff {G : Type} [Group G] (hG : Nat.card G = 9)
    (φ ψ : G →* MulAut Klein) (x : G) :
    actionValue hG φ x = actionValue hG ψ x ↔ φ x = ψ x := by
  constructor
  · intro h
    exact kleinPerm_injective (congrArg Subtype.val h)
  · intro h
    exact Subtype.ext (congrArg kleinPerm h)

/-- A cyclic group of order nine has at most three actions on the Klein four group. -/
theorem card_klein_four_actions_of_cyclic_nine_le_three :
    Nat.card (Multiplicative (ZMod 9) →* MulAut (Multiplicative (ZMod 2 × ZMod 2))) ≤ 3 := by
  have hC : Nat.card CyclicNine = 9 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  obtain ⟨x, hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic CyclicNine)
  rw [← card_alternating_nonidentity]
  refine Nat.card_le_card_of_injective (fun φ : CyclicNine →* MulAut Klein => actionValue hC φ x) ?_
  intro φ ψ h
  exact (MonoidHom.eq_iff_eq_on_generator (fun y => by rw [hx]; exact Subgroup.mem_top y) φ ψ).mpr
    ((actionValue_eq_iff hC φ ψ x).mp h)

/-- An elementary abelian group of order nine has at most nine actions on the Klein four group. -/
theorem card_klein_four_actions_of_elementary_nine_le_nine :
    Nat.card (Multiplicative (ZMod 3 × ZMod 3) →* MulAut (Multiplicative (ZMod 2 × ZMod 2))) ≤ 9 := by
  let x : ElementaryNine := Multiplicative.ofAdd ((1 : ZMod 3), 0)
  let y : ElementaryNine := Multiplicative.ofAdd ((0 : ZMod 3), 1)
  have hgen : ∀ z : ElementaryNine, ∃ a b : Fin 3, z = x ^ a.val * y ^ b.val := by
    decide +kernel
  have hN : Nat.card ElementaryNine = 9 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
  calc
    _ ≤ Nat.card (alternatingGroup Nonidentity × alternatingGroup Nonidentity) := by
      refine Nat.card_le_card_of_injective
        (fun φ : ElementaryNine →* MulAut Klein => (actionValue hN φ x, actionValue hN φ y)) ?_
      intro φ ψ h
      have hx := (actionValue_eq_iff hN φ ψ x).mp (congrArg Prod.fst h)
      have hy := (actionValue_eq_iff hN φ ψ y).mp (congrArg Prod.snd h)
      apply MonoidHom.ext
      intro z
      obtain ⟨a, b, rfl⟩ := hgen z
      simp only [map_mul, map_pow, hx, hy]
    _ = 9 := by rw [Nat.card_prod, card_alternating_nonidentity]

/-- info: 'Erdos1160.card_klein_four_actions_of_cyclic_nine_le_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_klein_four_actions_of_cyclic_nine_le_three

/-- info: 'Erdos1160.card_klein_four_actions_of_elementary_nine_le_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_klein_four_actions_of_elementary_nine_le_nine

end Erdos1160
