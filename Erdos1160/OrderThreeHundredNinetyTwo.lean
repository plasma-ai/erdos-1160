module

public import Erdos1160.PrimeSquareSylowTransfer
import Erdos1160.OrderEight
import Erdos1160.OrderEightPrimeActions
import Erdos1160.OrderOneHundredFortySeven
import Erdos1160.PrimeSquareAutOrder

/-!
# Groups of order three hundred ninety-two

The Sylow seven subgroup is normal or self-normalizing. The two possibilities
give split presentations with normal kernel of order 49 or 8, respectively.
In each case the complement actions are counted inside a Sylow subgroup of
the kernel automorphism group.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private theorem card_sylow_seven_mulAut_eight_le {N : Type*} [Group N] [Finite N]
    [Fact (Nat.Prime 7)] (hN : Nat.card N = 8) (S : Sylow 7 (MulAut N)) : Nat.card S ≤ 7 := by
  obtain ⟨a, ha⟩ := S.isPGroup'.exists_card_eq
  have hd := (S : Subgroup (MulAut N)).card_subgroup_dvd_card
  have ha' : a ≤ 1 := by
    by_contra! h
    have hpow : (7 : ℕ) ^ 2 ∣ 7 ^ a := pow_dvd_pow 7 (by omega)
    exact forty_nine_not_dvd_card_mulAut_order_eight hN (hpow.trans (ha ▸ hd))
  rw [ha, ← pow_one 7]
  exact Nat.pow_le_pow_right (by decide) ha'

/-- The two split families give at most 328170 isomorphism classes at order 392. -/
theorem g_three_hundred_ninety_two_le : g 392 ≤ 328170 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let Family (k m : ℕ) (G : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = k ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = m ∧ True ∧ HasSplitPresentation N Q G
  let X := classesWith (Family 49 8) 392
  let Y := classesWith (Family 8 49) 392
  have hcount (d : ℕ) (hd : d ∣ 8) (hm : d ≡ 1 [MOD 7]) : d = 1 ∨ d = 8 := by
    have hle := Nat.le_of_dvd (by decide : 0 < 8) hd
    change d % 7 = 1 % 7 at hm
    omega
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 392} ⊆ X ∪ Y := by
    rintro _ ⟨G, hG, rfl⟩
    rcases split_prime_sq_mul_of_sylow_count_eq_one_or_index (p := 7)
        (by decide : Nat.Coprime 7 8) hcount G hG with ⟨N, Q, hN, hQ, h⟩ | ⟨N, Q, hN, hQ, h⟩
    · exact Or.inl ⟨G, ⟨hG, N, hN, Q, hQ, trivial, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, N, hN, Q, hQ, trivial, h⟩, rfl⟩
  have hX : X.ncard ≤ g 49 * (g 8 * 32 ^ 3) := by
    apply gWith_split_le_of_kernel_and_complement_bounds 49 8 392 (32 ^ 3) (fun _ => True)
      (fun _ _ _ _ => trivial)
    intro N Q hN hQ _
    let : Finite (MulAut N) := Finite.of_injective
      (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
    let S : Sylow 2 (MulAut N) := default
    exact gWith_split_le_of_sylow_aut N Q 392 32 3 (IsPGroup.of_card (n := 3) hQ)
      (rank_le_of_card_two_pow Q hQ) S (card_sylow_two_mulAut_forty_nine_le hN S) (by decide)
  have hY : Y.ncard ≤ g 8 * (g 49 * 7 ^ 2) := by
    apply gWith_split_le_of_kernel_and_complement_bounds 8 49 392 (7 ^ 2) (fun _ => True)
      (fun _ _ _ _ => trivial)
    intro N Q hN hQ _
    let : Finite (MulAut N) := Finite.of_injective
      (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
    let S : Sylow 7 (MulAut N) := default
    exact gWith_split_le_of_sylow_aut N Q 392 7 2 (IsPGroup.of_card (n := 2) hQ)
      (rank_le_two_of_card_prime_sq Nat.prime_seven hQ) S
      (card_sylow_seven_mulAut_eight_le hN S) (by decide)
  have hg49 : g 49 = 2 := g_prime_sq Nat.prime_seven
  rw [hg49] at hX hY
  have hXbound := hX.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (32 ^ 3) g_eight_le_five))
  have hYbound := hY.trans (Nat.mul_le_mul_right (2 * 7 ^ 2) g_eight_le_five)
  have hfin : (X ∪ Y).Finite :=
    (classesWith_finite (Family 49 8) 392).union (classesWith_finite (Family 8 49) 392)
  exact (Set.ncard_le_ncard hcover hfin).trans
    ((Set.ncard_union_le X Y).trans (Nat.add_le_add hXbound hYbound))

/-- info: 'Erdos1160.g_three_hundred_ninety_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_three_hundred_ninety_two_le

end Erdos1160
