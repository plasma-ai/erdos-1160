module

public import Erdos1160.NoncentralThirdLayerFourStructure

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160

/-- A chosen lift outside the fourth layer gives a binary conjugation
character on a noncentral subgroup of order four and two-bit coordinates on
the subgroup. -/
theorem exists_noncentralCardFour_action {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] (hK : Nat.card K = 4)
    (hL : Nat.card (exponentTwoLayer K) = 2) (hnc : ¬ K ≤ center G) :
    let L := exponentTwoLayer K
    ∃ (z : K) (l : L) (a : G →* Multiplicative (ZMod 2)),
      (z : G) ∉ L ∧ l ≠ 1 ∧ Function.Surjective a ∧ exponentTwoLayer (⊤ : Subgroup G) ≤ a.ker ∧
      (∀ g : G, ⁅(z : G), g⁆ = (l : G) ^ (a g).toAdd.val) ∧
      (∀ g : G, a g = 1 ↔ ∀ k : K, Commute (k : G) g) ∧
      (∀ k : K, ∃ b c : ZMod 2, (k : G) = (l : G) ^ b.val * (z : G) ^ c.val) := by
  dsimp only
  let L := exponentTwoLayer K
  let B := Multiplicative (ZMod 2)
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hB : Nat.card B = 2 := Nat.card_zmod 2
  let e : L ≃* B := mulEquivOfPrimeCardEq hL hB
  let l := e.symm (Multiplicative.ofAdd (1 : ZMod 2))
  have hbne : (Multiplicative.ofAdd (1 : ZMod 2) : B) ≠ 1 := by decide
  have hl : l ≠ 1 := fun h => hbne (e.symm.injective (h.trans e.symm.map_one.symm))
  have hBin (b : B) : b = 1 ∨ b = Multiplicative.ofAdd (1 : ZMod 2) := by
    by_cases h : b = 1
    · exact Or.inl h
    obtain ⟨_, _, hu⟩ := (Nat.card_eq_two_iff' (1 : B)).mp hB
    exact Or.inr ((hu b h).trans (hu _ hbne).symm)
  have hpow (b : B) : e.symm b = l ^ b.toAdd.val := by
    rcases hBin b with hb | hb
    · subst b
      change e.symm 1 = l ^ 0
      rw [map_one, pow_zero]
    · subst b
      have hb : (Multiplicative.ofAdd (1 : ZMod 2)).toAdd.val = 1 := by decide
      rw [hb, pow_one]
  have hcent := normal_card_two_le_center L hL
  have hex : ∃ x : G, x ∈ K ∧ x ∉ center G := by
    by_contra! h
    exact hnc h
  obtain ⟨x, hx, hxnc⟩ := hex
  let z : K := ⟨x, hx⟩
  have hzL : (z : G) ∉ L := fun h => hxnc (hcent h)
  let q := QuotientGroup.mk' L
  have hker : q.ker = L := QuotientGroup.ker_mk' L
  have hqK := card_map_exponentTwoLayer_quotient_of_card_four K hK hL
  let zQ : K.map q := ⟨q z, mem_map_of_mem q z.property⟩
  have hzQ : zQ ≠ 1 := by
    intro h
    apply hzL
    rw [← hker]
    exact congrArg Subtype.val h
  have hdec (k : K) : (k : G) ∈ L ∨ (k : G) * (z : G)⁻¹ ∈ L := by
    let kQ : K.map q := ⟨q k, mem_map_of_mem q k.property⟩
    obtain ⟨_, _, hu⟩ := (Nat.card_eq_two_iff' (1 : K.map q)).mp hqK
    by_cases hk : kQ = 1
    · left
      rw [← hker]
      exact congrArg Subtype.val hk
    · right
      rw [← hker]
      change q ((k : G) * (z : G)⁻¹) = 1
      rw [map_mul, map_inv, show q k = q z from congrArg Subtype.val ((hu kQ hk).trans (hu zQ hzQ).symm),
        mul_inv_cancel]
  have hKL : ⁅K, ⊤⁆ ≤ L := le_sup_left
  let f : G →* L := (centralCommutatorRight hcent hKL z).codRestrict L
    (fun g => hKL (commutator_mem_commutator z.property (mem_top g)))
  let a := e.toMonoidHom.comp f
  have hza (g : G) : a g = 1 ↔ Commute (z : G) g := by
    constructor
    · intro h
      exact commutatorElement_eq_one_iff_commute.mp
        (congrArg Subtype.val (e.injective (h.trans e.map_one.symm)))
    · intro h
      change e (f g) = 1
      rw [← e.map_one]
      exact congrArg e (Subtype.ext h.commutator_eq)
  have hnontriv : ∃ g, a g ≠ 1 := by
    by_contra! h
    apply hxnc
    exact mem_center_iff.mpr fun g => ((hza g).mp (h g)).symm.eq
  obtain ⟨g₀, hg₀⟩ := hnontriv
  have hsurj : Function.Surjective a := by
    intro b
    obtain ⟨_, _, hu⟩ := (Nat.card_eq_two_iff' (1 : B)).mp hB
    by_cases hb : b = 1
    · exact ⟨1, a.map_one.trans hb.symm⟩
    · exact ⟨g₀, (hu (a g₀) hg₀).trans (hu b hb).symm⟩
  have hkill := exponentTwoLayer_top_le_ker a (fun x y => Commute.all (a x) (a y))
    (fun g => (congrArg (fun n : ℕ => a g ^ n) hB.symm).trans pow_card_eq_one')
  refine ⟨z, l, a, hzL, hl, hsurj, hkill, ?_, ?_, ?_⟩
  · intro g
    exact congrArg Subtype.val ((e.symm_apply_apply (f g)).symm.trans (hpow (a g)))
  · intro g
    rw [hza]
    constructor
    · intro hz k
      rcases hdec k with hk | hk
      · exact (mem_center_iff.mp (hcent hk) g).symm
      · have hkz : Commute ((k : G) * (z : G)⁻¹) g := (mem_center_iff.mp (hcent hk) g).symm
        simpa only [mul_assoc, inv_mul_cancel, mul_one] using hkz.mul_left hz
    · exact fun h => h z
  · intro k
    have hu (u : L) : (l : G) ^ (e u).toAdd.val = u :=
      congrArg Subtype.val ((hpow (e u)).symm.trans (e.symm_apply_apply u))
    rcases hdec k with hk | hk
    · exact ⟨(e ⟨k, hk⟩).toAdd, 0, by simpa using (hu ⟨k, hk⟩).symm⟩
    · refine ⟨(e ⟨(k : G) * (z : G)⁻¹, hk⟩).toAdd, 1, ?_⟩
      have hval : (1 : ZMod 2).val = 1 := by decide
      rw [hu, hval, pow_one]
      simp

end Erdos1160

/-- info: 'Erdos1160.exists_noncentralCardFour_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_noncentralCardFour_action
