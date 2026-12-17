module

public import Erdos1160.HigmanNoncentralThirdLayerFourProjection
public import Erdos1160.NoncentralThirdLayerFourAction

import Erdos1160.ThirdLayerWordLifts

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

open CyclicChartAttachment

private theorem bitWord_two_entries {G : Type*} [Group G] (z : Fin 2 → G) (b c : ZMod 2) :
    bitWord z ![b, c] = z 1 ^ c.val * z 0 ^ b.val := by
  change (1 * z 1 ^ c.val) * z 0 ^ b.val = _
  simp only [one_mul]

set_option maxHeartbeats 600000 in
private theorem exists_noncentralCardFour_bottom_basis {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] (hK : Nat.card K = 4)
    (hL : Nat.card (exponentTwoLayer K) = 2) (hnc : ¬ K ≤ center G)
    (p : K →* Multiplicative (ZMod 2))
    (hp : ∀ u : K, p u = 1 ↔ (u : G) ∈ exponentTwoLayer K) :
    ∃ (z : Fin 2 → K) (a : G →* Multiplicative (ZMod 2)),
      Function.Bijective (bitWord z) ∧ p (z 0) = 1 ∧ p (z 1) = Multiplicative.ofAdd 1 ∧
      (z 0 : G) ∈ center G ∧ (z 0 : G) ≠ 1 ∧ (z 0 : G) ^ 2 = 1 ∧
      ((z 1 : G) ^ 2 ∈ exponentTwoLayer K) ∧
      (∀ u ∈ exponentTwoLayer K, ∃ b : ZMod 2, u = (z 0 : G) ^ b.val) ∧
      Function.Surjective a ∧ SecondLayer G ≤ a.ker ∧
      (∀ g : G, ⁅(z 1 : G), g⁆ = (z 0 : G) ^ (a g).toAdd.val) ∧
      (∀ g : G, a g = 1 ↔ ∀ u : K, Commute (u : G) g) := by
  let L := exponentTwoLayer K
  have hcent := normal_card_two_le_center L hL
  obtain ⟨u, l, a, hu, hl, ha, haK, haction, haCentral, hword⟩ :=
    exists_noncentralCardFour_action K hK hL hnc
  let z : Fin 2 → K := ![⟨l, exponentTwoLayer_le K l.property⟩, u]
  have hz0 : (z 0 : G) = l := rfl
  have hz1 : (z 1 : G) = u := rfl
  have hl₂ : (l : G) ^ 2 = 1 := by
    have h : l ^ 2 = 1 := (congrArg (fun t : ℕ => l ^ t) hL).symm.trans pow_card_eq_one'
    exact congrArg Subtype.val h
  have hZsurj : Function.Surjective (bitWord z) := by
    as_aux_lemma =>
      intro k
      obtain ⟨b, c, he⟩ := hword k
      refine ⟨![b, c], Subtype.ext ?_⟩
      change K.subtype (bitWord z ![b, c]) = (k : G)
      rw [map_bitWord_hom, bitWord_two_entries]
      change (z 1 : G) ^ c.val * (z 0 : G) ^ b.val = (k : G)
      have hcomm : Commute (u : G) (l : G) := mem_center_iff.mp (hcent l.property) (u : G)
      rw [hz0, hz1, (hcomm.pow_pow c.val b.val).eq]
      exact he.symm
  have hzcard : Nat.card (Fin 2 → ZMod 2) ≤ Nat.card K := by
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod, hK]
    decide
  have hzL (t : G) (ht : t ∈ L) : ∃ b : ZMod 2, t = (z 0 : G) ^ b.val := by
    as_aux_lemma =>
      let v : L := ⟨t, ht⟩
      obtain ⟨_, _, hunique⟩ := (Nat.card_eq_two_iff' (1 : L)).mp hL
      by_cases hv : v = 1
      · have hv' : t = 1 := congrArg (fun r : L => (r : G)) hv
        exact ⟨0, by simpa only [ZMod.val_zero, pow_zero] using hv'⟩
      · have hv' : t = (l : G) := congrArg (fun r : L => (r : G))
          ((hunique v hv).trans (hunique l hl).symm)
        exact ⟨1, by simpa only [hz0, show (1 : ZMod 2).val = 1 by decide, pow_one] using hv'⟩
  have hpu : p u = Multiplicative.ofAdd 1 := by
    as_aux_lemma =>
      rcases zmod_two_cases (p u).toAdd with h | h
      · exact (hu ((hp u).mp (Multiplicative.toAdd.injective h))).elim
      · exact Multiplicative.toAdd.injective h
  exact ⟨z, a, hZsurj.bijective_of_nat_card_le hzcard, (hp _).mpr l.property,
    hpu, hcent l.property, (fun h => hl (Subtype.ext h)), hl₂, square_mem_exponentTwoLayer u.property,
    hzL, ha, haK, haction, haCentral⟩

/-- The two bottom coordinates start with the conjugation-invariant involution. -/
theorem exists_noncentralFour_bottom_basis {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup 2 G) (hK : Nat.card (ThirdLayer G) = 4) (hnc : ¬ ThirdLayer G ≤ center G)
    (p : ThirdLayer G →* Multiplicative (ZMod 2))
    (hp : ∀ u : ThirdLayer G, p u = 1 ↔ (u : G) ∈ FourthLayer G) :
    ∃ (z : Fin 2 → ThirdLayer G) (a : G →* Multiplicative (ZMod 2)),
      Function.Bijective (bitWord z) ∧ p (z 0) = 1 ∧ p (z 1) = Multiplicative.ofAdd 1 ∧
      (z 0 : G) ∈ center G ∧ (z 0 : G) ≠ 1 ∧ (z 0 : G) ^ 2 = 1 ∧
      ((z 1 : G) ^ 2 ∈ FourthLayer G) ∧
      (∀ u ∈ FourthLayer G, ∃ b : ZMod 2, u = (z 0 : G) ^ b.val) ∧
      Function.Surjective a ∧ SecondLayer G ≤ a.ker ∧
      (∀ g : G, ⁅(z 1 : G), g⁆ = (z 0 : G) ^ (a g).toAdd.val) ∧
      (∀ g : G, a g = 1 ↔ ∀ u : ThirdLayer G, Commute (u : G) g) :=
  exists_noncentralCardFour_bottom_basis (ThirdLayer G) hK
    (exponentTwoLayer_card_two_of_noncentral_card_four hG (ThirdLayer G) hK hnc) hnc p hp

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_noncentralFour_bottom_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_noncentralFour_bottom_basis
