module

public import Erdos1160.OrderThreeHundredNinetyTwo
import all Erdos1160.OrderThreeHundredNinetyTwo
import Erdos1160.OrderEight
import Erdos1160.OrderEightPrimeActions
import Erdos1160.OrderEightRank
import Erdos1160.OrderOneHundredFortySeven
import Erdos1160.PrimeSquareAutOrder

/-!
# Groups of order three hundred ninety-two

The rank-three complement is elementary abelian. Its action family
is counted once, and the other complements have at most two generators.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- Separate the elementary abelian complement in the normal Sylow seven family. -/
theorem g_three_hundred_ninety_two_le_of_complement_rank : g 392 ≤ 76266 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let E8 := FiniteGrp.of (Multiplicative (Fin 3 → ZMod 2))
  let Family (k m : ℕ) (R : FiniteGrp.{0} → Prop) (G : FiniteGrp.{0}) :=
    ∃ N : FiniteGrp.{0}, Nat.card N = k ∧
      ∃ Q : FiniteGrp.{0}, Nat.card Q = m ∧ R Q ∧ HasSplitPresentation N Q G
  let X := classesWith (Family 49 8 (fun Q => Group.rank Q ≤ 2)) 392
  let Y := classesWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 49 ∧ HasSplitPresentation N E8 E) 392
  let Z := classesWith (Family 8 49 (fun _ => True)) 392
  have hE8 : Nat.card E8 = 8 := by
    change Nat.card (Fin 3 → ZMod 2) = 8
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
    rfl
  have hcount (d : ℕ) (hd : d ∣ 8) (hm : d ≡ 1 [MOD 7]) : d = 1 ∨ d = 8 := by
    have hle := Nat.le_of_dvd (by decide : 0 < 8) hd
    change d % 7 = 1 % 7 at hm
    omega
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 392} ⊆ (X ∪ Y) ∪ Z := by
    rintro _ ⟨G, hG, rfl⟩
    rcases split_prime_sq_mul_of_sylow_count_eq_one_or_index (p := 7)
        (by decide : Nat.Coprime 7 8) hcount G hG with ⟨N, Q, hN, hQ, h⟩ | ⟨N, Q, hN, hQ, h⟩
    · rcases rank_le_two_or_mulEquiv_elementary_eight Q hQ with hr | he
      · exact Or.inl (Or.inl ⟨G, ⟨hG, N, hN, Q, hQ, hr, h⟩, rfl⟩)
      obtain ⟨e⟩ := he
      obtain ⟨φ, ⟨u⟩⟩ := h
      let f : Q ≃* E8 := e
      exact Or.inl (Or.inr ⟨G, ⟨hG, N, hN, _, ⟨u.trans
        (SemidirectProduct.congr' (MulEquiv.refl N) f)⟩⟩, rfl⟩)
    · exact Or.inr ⟨G, ⟨hG, N, hN, Q, hQ, trivial, h⟩, rfl⟩
  have hX : X.ncard ≤ g 49 * (g 8 * 32 ^ 2) := by
    apply gWith_split_le_of_kernel_and_complement_bounds 49 8 392 (32 ^ 2) (fun Q => Group.rank Q ≤ 2)
    · intro Q Q' e hr
      exact (Group.rank_congr e).trans_le hr
    · intro N Q hN hQ hr
      let : Finite (MulAut N) := Finite.of_injective
        (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
      let S : Sylow 2 (MulAut N) := default
      exact gWith_split_le_of_sylow_aut N Q 392 32 2 (IsPGroup.of_card (n := 3) hQ) hr S
        (card_sylow_two_mulAut_forty_nine_le hN S) (by decide)
  have hY : Y.ncard ≤ g 49 * 32 ^ 3 := by
    apply gWith_split_le_of_fixed_complement_bound E8 49 392 (32 ^ 3)
    intro N hN
    let : Finite (MulAut N) := Finite.of_injective
      (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
    let S : Sylow 2 (MulAut N) := default
    exact gWith_split_le_of_sylow_aut N E8 392 32 3 (IsPGroup.of_card (n := 3) hE8)
      (rank_le_of_card_two_pow E8 hE8) S (card_sylow_two_mulAut_forty_nine_le hN S) (by decide)
  have hZ : Z.ncard ≤ g 8 * (g 49 * 7 ^ 2) := by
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
  rw [hg49] at hX hY hZ
  have hXbound := hX.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (32 ^ 2) g_eight_le_five))
  have hZbound := hZ.trans (Nat.mul_le_mul_right (2 * 7 ^ 2) g_eight_le_five)
  have hfin : ((X ∪ Y) ∪ Z).Finite :=
    ((classesWith_finite _ _).union (classesWith_finite _ _)).union (classesWith_finite _ _)
  calc
    _ ≤ ((X ∪ Y) ∪ Z).ncard := Set.ncard_le_ncard hcover hfin
    _ ≤ (X.ncard + Y.ncard) + Z.ncard := (Set.ncard_union_le _ _).trans
      (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
    _ ≤ 76266 := Nat.add_le_add (Nat.add_le_add hXbound hY) hZbound

/--
info: 'Erdos1160.g_three_hundred_ninety_two_le_of_complement_rank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g_three_hundred_ninety_two_le_of_complement_rank

end Erdos1160
