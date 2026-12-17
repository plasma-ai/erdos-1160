module

public import Erdos1160.NormalPrime
public import Erdos1160.SplitActionCount
import Erdos1160.SylowCore
import Mathlib.GroupTheory.Transfer

/-!
# The Sylow-eleven split at order three hundred ninety-six

There are one or twelve Sylow eleven subgroups. In the second case, the
normalizer has order thirty-three, so its action on the eleven subgroup
is trivial. Transfer gives a normal complement of order thirty-six.
-/

@[expose] public section

namespace Erdos1160

private theorem card_eleven : Nat.card (CyclicPrime 11) = 11 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- A group of order 396 has a normal subgroup of order eleven or splits over
a normal subgroup of order thirty-six with a cyclic complement. -/
theorem order_three_hundred_ninety_six_normal_or_split (G : FiniteGrp.{0})
    (hG : Nat.card G = 396) :
    HasNormalPrime 11 G ∨ ∃ N : FiniteGrp.{0}, Nat.card N = 36 ∧
      HasSplitPresentation N (FiniteGrp.of (CyclicPrime 11)) G := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let P : Sylow 11 G := default
  have hP : Nat.card P = 11 ∧ P.index = 36 :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 36) hG (by decide)
  have hd : Nat.card (Sylow 11 G) ∣ 36 := hP.2 ▸ P.card_dvd_index
  have hle := Nat.le_of_dvd (by decide : 0 < 36) hd
  have hm := card_sylow_modEq_one 11 G
  change Nat.card (Sylow 11 G) % 11 = 1 % 11 at hm
  have hc : Nat.card (Sylow 11 G) = 1 ∨ Nat.card (Sylow 11 G) = 12 := by
    have h : Nat.card (Sylow 11 G) = 1 ∨ Nat.card (Sylow 11 G) = 12 ∨
        Nat.card (Sylow 11 G) = 23 ∨ Nat.card (Sylow 11 G) = 34 := by omega
    rcases h with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact ((by decide : ¬ 23 ∣ 36) (h ▸ hd)).elim
    · exact ((by decide : ¬ 34 ∣ 36) (h ▸ hd)).elim
  rcases hc with h | h
  · let : Subsingleton (Sylow 11 G) := Finite.card_le_one_iff_subsingleton.mp h.le
    exact Or.inl ⟨P, P.normal_of_subsingleton, hP.1⟩
  · let H := Subgroup.normalizer (P : Set G)
    have hidx : H.index = 12 := P.card_eq_index_normalizer.symm.trans h
    have hH : Nat.card H = 33 := by
      have hh := H.card_mul_index
      rw [hidx, hG] at hh
      omega
    let : IsCyclic P := isCyclic_of_prime_card hP.1
    let f := (P : Subgroup G).normalizerMonoidHom
    have hAut : Nat.card (MulAut P) = 10 := by rw [IsCyclic.card_mulAut, hP.1]; decide
    have hRange : Nat.card f.range = 1 := Nat.dvd_one.mp
      (Nat.dvd_gcd (hH ▸ Subgroup.card_range_dvd f) (hAut ▸ f.range.card_subgroup_dvd_card))
    have hf : f.ker = ⊤ := Subgroup.index_eq_one.mp ((Subgroup.index_ker f).trans hRange)
    have hcentral : H ≤ Subgroup.centralizer (P : Set G) := by
      intro x hx
      have hs : (⟨x, hx⟩ : H) ∈ f.ker := hf.symm ▸ Subgroup.mem_top _
      change (⟨x, hx⟩ : H) ∈ (P : Subgroup G).normalizerMonoidHom.ker at hs
      rw [Subgroup.normalizerMonoidHom_ker] at hs
      exact hs
    let N := (MonoidHom.transferSylow P hcentral).ker
    have hcomp : N.IsComplement' (P : Subgroup G) :=
      MonoidHom.ker_transferSylow_isComplement' P hcentral
    have hN : Nat.card N = 36 := hcomp.index_eq_card.symm.trans hP.2
    let eP := mulEquivOfPrimeCardEq hP.1 card_eleven
    let e := (SemidirectProduct.mulEquivSubgroup hcomp).symm.trans
      (SemidirectProduct.congr' (MulEquiv.refl N) eP)
    exact Or.inr ⟨FiniteGrp.of N, hN, _, ⟨e⟩⟩

/--
info: 'Erdos1160.order_three_hundred_ninety_six_normal_or_split' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms order_three_hundred_ninety_six_normal_or_split

end Erdos1160
