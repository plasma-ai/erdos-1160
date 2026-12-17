module

public import Erdos1160.Classes
import Erdos1160.OrderTwelve
import Erdos1160.PrimeSquareSylowSplitCount
import Erdos1160.PrimeTimesSmaller
import Erdos1160.SylowActionCount

/-!
# Upper-half orders with a normal prime-square kernel and a mixed complement

For a normal Sylow subgroup of prime-square order, fix the image of one
Sylow subgroup in the complement before counting the action coordinates.
-/

@[expose] public section

open CategoryTheory SemidirectProduct

namespace Erdos1160

private theorem g_prime_square_mul_le_of_sylow_normalized_actions
    {p q m : ℕ} [Fact q.Prime] (hp : p.Prime) (hm : 0 < m) (hcop : p.Coprime m)
    (hcount : ∀ d : Fin (m + 1), d.val ∣ m → d.val ≡ 1 [MOD p] → d.val = 1) :
    let A := (p ^ 2 - 1) * (p ^ 2 - p)
    g (p ^ 2 * m) ≤ 2 * (g m *
      ((q ^ A.factorization q) ^ m.factorization q *
        A ^ (∑ r ∈ m.primeFactors.erase q, m.factorization r))) := by
  let : Fact p.Prime := ⟨hp⟩
  let A := (p ^ 2 - 1) * (p ^ 2 - p)
  let B := (q ^ A.factorization q) ^ m.factorization q *
    A ^ (∑ r ∈ m.primeFactors.erase q, m.factorization r)
  let n := p ^ 2 * m
  let X := classesWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = p ^ 2 ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = m ∧ True ∧ HasSplitPresentation N Q E) n
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = n} ⊆ X := by
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨N, hN, Q, hQ, hs⟩ := split_of_card_prime_pow_mul_of_unique_sylow_count hcop
      (fun d hd hmod => hcount ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd hm hd)⟩ hd hmod) G hG
    exact ⟨G, ⟨hG, N, hN, Q, hQ, trivial, hs⟩, rfl⟩
  have hbound (N Q : FiniteGrp.{0}) (hN : Nat.card N = p ^ 2) (hQ : Nat.card Q = m) :
      gWith (HasSplitPresentation N Q) n ≤ B := by
    let : Finite (MulAut N) := Finite.of_injective
      (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
    let P : Sylow q Q := default
    let T : Sylow q (MulAut N) := default
    let I := {φ : Q →* MulAut N // ∀ x : P, φ x ∈ T}
    let : Finite I := Finite.of_injective (fun φ : I => (φ.1 : Q → MulAut N))
      (fun f g h => Subtype.ext (DFunLike.coe_injective h))
    refine gWith_split_le_of_representatives N Q n B ⟨I, inferInstance, Subtype.val, ?_, ?_⟩
    · have hT := Nat.le_of_dvd (Nat.pow_pos (Fact.out : q.Prime).pos)
        (card_sylow_mulAut_prime_square_dvd hp hN T)
      have hAut : Nat.card (MulAut N) ≤ A := by
        have hlt : p < p ^ 2 := by
          simpa only [pow_one] using Nat.pow_lt_pow_right hp.one_lt (by decide : 1 < 2)
        exact Nat.le_of_dvd
          (Nat.mul_pos (Nat.sub_pos_of_lt (hp.one_lt.trans hlt)) (Nat.sub_pos_of_lt hlt))
          (card_mulAut_prime_square_dvd hp hN)
      have h := card_sylow_normalized_actions_le P T
      rw [hQ] at h
      exact h.trans (Nat.mul_le_mul (Nat.pow_le_pow_left hT _) (Nat.pow_le_pow_left hAut _))
    · intro φ
      obtain ⟨a, ha⟩ := exists_conj_normalized_sylow_action P T φ
      let ψ := (MulAut.conj a).toMonoidHom.comp φ
      exact ⟨⟨ψ, ha⟩, ⟨SemidirectProduct.congr' a (MulEquiv.refl Q)⟩⟩
  have hX := gWith_split_le_of_kernel_and_complement_bounds
    (p ^ 2) m n B (fun _ => True) (fun _ _ _ _ => trivial)
    (fun N Q hN hQ _ => hbound N Q hN hQ)
  change (cls '' {G : FiniteGrp.{0} | Nat.card G = n}).ncard ≤ 2 * (g m * B)
  simpa only [g_prime_sq hp] using (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans hX

private theorem g_prime_square_mul_le_of_complement_count
    {p q m C U : ℕ} [Fact q.Prime] (hp : p.Prime) (hm : 0 < m) (hcop : p.Coprime m)
    (hcount : ∀ d : Fin (m + 1), d.val ∣ m → d.val ≡ 1 [MOD p] → d.val = 1)
    (hC : g m ≤ C)
    (hU : let A := (p ^ 2 - 1) * (p ^ 2 - p)
      2 * (C * ((q ^ A.factorization q) ^ m.factorization q *
        A ^ (∑ r ∈ m.primeFactors.erase q, m.factorization r))) ≤ U) :
    g (p ^ 2 * m) ≤ U :=
  (g_prime_square_mul_le_of_sylow_normalized_actions (q := q) hp hm hcop hcount).trans
    ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hC)).trans hU)

/-- The count at order 1210 uses its normal Sylow eleven subgroup. -/
theorem g_order1210_le : g 1210 ≤ 844800 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact g_prime_square_mul_le_of_complement_count (p := 11) (q := 2) (m := 10)
    (by decide) (by decide) (by decide) (by decide +kernel)
    (g_twice_prime_le_two Nat.prime_five (by decide)) (by decide +kernel)

/-- The count at order 1274 uses its normal Sylow seven subgroup. -/
theorem g_order1274_le : g 1274 ≤ 258048 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact g_prime_square_mul_le_of_complement_count (p := 7) (q := 2) (m := 26)
    (by decide) (by decide) (by decide) (by decide +kernel)
    (g_twice_prime_le_two (by decide : Nat.Prime 13) (by decide)) (by decide +kernel)

/-- The count at order 1690 uses its normal Sylow thirteen subgroup. -/
theorem g_order1690_le : g 1690 ≤ 3354624 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact g_prime_square_mul_le_of_complement_count (p := 13) (q := 2) (m := 10)
    (by decide) (by decide) (by decide) (by decide +kernel)
    (g_twice_prime_le_two Nat.prime_five (by decide)) (by decide +kernel)

/-- The count at order 1694 uses its normal Sylow eleven subgroup. -/
theorem g_order1694_le : g 1694 ≤ 844800 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact g_prime_square_mul_le_of_complement_count (p := 11) (q := 2) (m := 14)
    (by decide) (by decide) (by decide) (by decide +kernel)
    (g_twice_prime_le_two Nat.prime_seven (by decide)) (by decide +kernel)

/-- The count at order 1734 uses its normal Sylow seventeen subgroup. -/
theorem g_order1734_le : g 1734 ≤ 160432128 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact g_prime_square_mul_le_of_complement_count (p := 17) (q := 2) (m := 6)
    (by decide) (by decide) (by decide) (by decide +kernel)
    (g_twice_prime_le_two Nat.prime_three (by decide)) (by decide +kernel)

/-- The count at order 1815 uses its normal Sylow eleven subgroup. -/
theorem g_order1815_le : g 1815 ≤ 79200 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact g_prime_square_mul_le_of_complement_count (p := 11) (q := 3) (m := 15)
    (by decide) (by decide) (by decide) (by decide +kernel)
    g_fifteen.le (by decide +kernel)

/-- The count at order 2028 uses its normal Sylow thirteen subgroup. -/
theorem g_order2028_le : g 2028 ≤ 375717888 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact g_prime_square_mul_le_of_complement_count (p := 13) (q := 2) (m := 12)
    (by decide) (by decide) (by decide) (by decide +kernel)
    g_twelve_le_seven (by decide +kernel)

/-- These upper-half orders have a forced prime-square Sylow subgroup and
a complement whose order has distinct prime factors. -/
def cumulativeElevenMixedPrimeSquareOrders : Finset ℕ :=
  {1210, 1274, 1690, 1694, 1734, 1815, 2028}

/-- The total count for the seven mixed-complement orders is at most 541531488. -/
theorem cumulativeElevenMixedPrimeSquareOrders_sum_le :
    ∑ n ∈ cumulativeElevenMixedPrimeSquareOrders, g n ≤ 541531488 := by
  norm_num [cumulativeElevenMixedPrimeSquareOrders, Finset.sum_insert]
  have h1210 := g_order1210_le
  have h1274 := g_order1274_le
  have h1690 := g_order1690_le
  have h1694 := g_order1694_le
  have h1734 := g_order1734_le
  have h1815 := g_order1815_le
  have h2028 := g_order2028_le
  omega

/-- info: 'Erdos1160.cumulativeElevenMixedPrimeSquareOrders_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cumulativeElevenMixedPrimeSquareOrders_sum_le

end Erdos1160
