module

public import Erdos1160.Classes
import Erdos1160.CharacteristicAutomorphismKernel
import Erdos1160.FiniteOddPrimePowerSplitCounts
import all Erdos1160.OrderThreeHundredTwentyFourActions
import Erdos1160.QuinaryFrattini
import Erdos1160.SylowCore
import Erdos1160.TwiceOddOrderCount

/-!
# Groups of orders 750 and 810

A characteristic Sylow subgroup of the odd kernel bounds the two-part of
its automorphism group using the Sylow action and the prime-order quotient.
-/

@[expose] public section

namespace Erdos1160

private theorem g_two_mul_prime_pow_mul_prime_le
    {p q a A : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hcop : ¬ p ∣ q) (hodd : Odd (p ^ a * q))
    (hcount : ∀ d : ℕ, d ∣ q → d ≡ 1 [MOD p] → d = 1)
    (hcap : ∀ (P : FiniteGrp.{0}), Nat.card P = p ^ a → ∀ S : Sylow 2 (MulAut P),
      Nat.card {x : S // x ^ 2 = 1} ≤ A) :
    g (2 * (p ^ a * q)) ≤ A * (q - 1) * g (p ^ a * q) := by
  let K₀ := FiniteGrp.of (Multiplicative (ZMod (p ^ a * q)))
  have hK₀ : Nat.card K₀ = p ^ a * q := by
    change Nat.card (Multiplicative (ZMod (p ^ a * q))) = p ^ a * q
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have h := g_two_mul_odd_le_of_sylow_with_exception (B := A * (q - 1)) (E := 0)
    hodd.not_two_dvd_nat K₀ hK₀ (fun K hK => by
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      let S : Sylow 2 (MulAut K) := default
      let P : Sylow p K := default
      obtain ⟨hP, hidx⟩ := sylow_card_index_of_card_eq_prime_pow_mul P hK hcop
      have hSylow : Nat.card (Sylow p K) = 1 :=
        hcount _ (hidx ▸ P.card_dvd_index) (card_sylow_modEq_one (p := p) (G := K))
      let : Subsingleton (Sylow p K) := Finite.card_le_one_iff_subsingleton.mp hSylow.le
      let : (P : Subgroup K).Characteristic := P.characteristic_of_subsingleton
      have hPodd : Odd (Nat.card P) := (hK ▸ hodd).of_dvd_nat P.card_subgroup_dvd_card
      obtain ⟨U, V, f, hf⟩ := exists_sylow_two_mulAut_embedding (P : Subgroup K) hPodd S
      let N := FiniteGrp.of P
      have hU : Nat.card {x : U // x ^ 2 = 1} ≤ A := hcap N hP U
      let Q := K ⧸ (P : Subgroup K)
      have hQ : Nat.card Q = q := P.index_eq_card.symm.trans hidx
      let : IsCyclic Q := isCyclic_of_prime_card hQ
      let : Finite (MulAut Q) := Finite.of_injective
        (fun e : MulAut Q => (e : Q → Q)) DFunLike.coe_injective
      have hAut : Nat.card (MulAut Q) = q - 1 := by
        rw [IsCyclic.card_mulAut, hQ, Nat.totient_prime (Fact.out : q.Prime)]
      have hV : Nat.card V ≤ q - 1 := (Nat.card_le_card_of_injective
        (Subtype.val : V → MulAut Q) Subtype.val_injective).trans_eq hAut
      let j (x : {x : S // x ^ 2 = 1}) : {y : U // y ^ 2 = 1} × V :=
        (⟨(f x.val).1, by
          have hx : f x.val ^ 2 = 1 := by rw [← map_pow, x.property, map_one]
          exact congrArg Prod.fst hx⟩, (f x.val).2)
      have hj : Function.Injective j := by
        intro x y hxy
        refine Subtype.ext (hf (Prod.ext ?_ ?_))
        · exact congrArg (fun z : {y : U // y ^ 2 = 1} × V => z.1.val) hxy
        · exact congrArg (fun z : {y : U // y ^ 2 = 1} × V => z.2) hxy
      have hS : Nat.card {x : S // x ^ 2 = 1} ≤ A * (q - 1) := calc
        _ ≤ Nat.card ({y : U // y ^ 2 = 1} × V) := Nat.card_le_card_of_injective j hj
        _ = Nat.card {y : U // y ^ 2 = 1} * Nat.card V := Nat.card_prod _ _
        _ ≤ _ := Nat.mul_le_mul hU hV
      exact ⟨S, hS.trans_eq (Nat.add_zero _).symm, fun _ => hS⟩)
  simpa only [Nat.add_zero] using h

/-- At most 99,840 isomorphism classes have order 750. -/
theorem g_seven_hundred_fifty_le : g 750 ≤ 99840 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcount (d : ℕ) (hd : d ∣ 3) (hm : d ≡ 1 [MOD 5]) : d = 1 := by
    have hle := Nat.le_of_dvd (by decide : 0 < 3) hd
    change d % 5 = 1 % 5 at hm
    omega
  have h := g_two_mul_prime_pow_mul_prime_le (p := 5) (q := 3) (a := 3) (A := 128)
    (by decide) (by decide) hcount
    (fun _ hP S => (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
      (card_sylow_two_mulAut_order_one_hundred_twenty_five_le hP S))
  exact h.trans (Nat.mul_le_mul_left 256 g_three_hundred_seventy_five_le)

/-- At most 480,480 isomorphism classes have order 810. -/
theorem g_eight_hundred_ten_le : g 810 ≤ 480480 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hcount (d : ℕ) (hd : d ∣ 5) (hm : d ≡ 1 [MOD 3]) : d = 1 := by
    rcases (Nat.dvd_prime Nat.prime_five).mp hd with rfl | rfl
    · rfl
    · exact (by decide : ¬ 5 ≡ 1 [MOD 3]) hm |>.elim
  have h := g_two_mul_prime_pow_mul_prime_le (p := 3) (q := 5) (a := 4) (A := 52)
    (by decide) (by decide) hcount (fun P hP S => card_square_one_sylow_two_order_eighty_one_le P hP S)
  exact h.trans (Nat.mul_le_mul_left 208 g_four_hundred_five_le)

end Erdos1160

/-- info: 'Erdos1160.g_seven_hundred_fifty_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_seven_hundred_fifty_le

/-- info: 'Erdos1160.g_eight_hundred_ten_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_eight_hundred_ten_le
