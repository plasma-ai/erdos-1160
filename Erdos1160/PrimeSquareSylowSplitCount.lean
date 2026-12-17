module

public import Erdos1160.SplitActionCount
public import Erdos1160.OrderOneHundredFortySeven
public import Erdos1160.PrimeSquareAutOrder
import Erdos1160.SylowCore
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# Counting groups with a normal Sylow subgroup of prime-square order

The Sylow congruence forces normality when only one divisor of the index
is congruent to one. The coprime complement then splits, and actions
are counted through a Sylow subgroup of the automorphism group.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- A unique admissible Sylow count yields a split extension with a kernel
of the given prime-power order and a complement of the given coprime order. -/
theorem split_of_card_prime_pow_mul_of_unique_sylow_count
    {p a m : ℕ} [Fact p.Prime] (hcop : p.Coprime m)
    (hcount : ∀ d : ℕ, d ∣ m → d ≡ 1 [MOD p] → d = 1)
    (G : FiniteGrp.{0}) (hG : Nat.card G = p ^ a * m) :
    ∃ N : FiniteGrp.{0}, Nat.card N = p ^ a ∧
      ∃ Q : FiniteGrp.{0}, Nat.card Q = m ∧ HasSplitPresentation N Q G := by
  let P : Sylow p G := default
  have hp : p.Prime := Fact.out
  obtain ⟨hP, hindex⟩ :=
    sylow_card_index_of_card_eq_prime_pow_mul P hG (hp.coprime_iff_not_dvd.mp hcop)
  have hs := hcount (Nat.card (Sylow p G)) (hindex ▸ P.card_dvd_index)
    (card_sylow_modEq_one p G)
  let : Subsingleton (Sylow p G) := Finite.card_le_one_iff_subsingleton.mp hs.le
  let : (P : Subgroup G).Normal := P.normal_of_subsingleton
  have hNcop : Nat.Coprime (Nat.card P) P.index := by
    rw [hP, hindex]
    exact hcop.pow_left a
  obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime hNcop
  have hQcard : Nat.card Q = m := hQ.symm.index_eq_card.symm.trans hindex
  have hsplit : ∃ φ : Q →* MulAut P, Nonempty (G ≃* P ⋊[φ] Q) :=
    ⟨_, ⟨(SemidirectProduct.mulEquivSubgroup hQ).symm⟩⟩
  exact ⟨FiniteGrp.of P, hP, FiniteGrp.of Q, hQcard, hsplit⟩

/-- For two distinct prime squares, unique Sylow count and a uniform bound on the
complement-prime Sylow subgroup of the kernel automorphism group give a group count. -/
theorem g_prime_sq_mul_prime_sq_le_of_sylow_aut
    {p q b : ℕ} [Fact p.Prime] [Fact q.Prime] (hcop : p.Coprime (q ^ 2)) (hb : 0 < b)
    (hcount : ∀ d : ℕ, d ∣ q ^ 2 → d ≡ 1 [MOD p] → d = 1)
    (hcap : ∀ N : FiniteGrp.{0}, Nat.card N = p ^ 2 → ∀ S : Sylow q (MulAut N), Nat.card S ≤ b) :
    g (p ^ 2 * q ^ 2) ≤ 4 * b ^ 2 := by
  let n := p ^ 2 * q ^ 2
  let X := classesWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = p ^ 2 ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = q ^ 2 ∧ True ∧ HasSplitPresentation N Q E) n
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = n} ⊆ X := by
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨N, hN, Q, hQ, h⟩ := split_of_card_prime_pow_mul_of_unique_sylow_count hcop hcount G hG
    exact ⟨G, ⟨hG, N, hN, Q, hQ, trivial, h⟩, rfl⟩
  have hbound (N Q : FiniteGrp.{0}) (hN : Nat.card N = p ^ 2) (hQ : Nat.card Q = q ^ 2) :
      gWith (HasSplitPresentation N Q) n ≤ b ^ 2 := by
    let : Finite (MulAut N) := Finite.of_injective
      (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
    let S : Sylow q (MulAut N) := default
    exact gWith_split_le_of_sylow_aut N Q n b 2 (IsPGroup.of_card hQ)
      (rank_le_two_of_card_prime_sq (Fact.out : q.Prime) hQ) S (hcap N hN S) hb
  have hX := gWith_split_le_of_kernel_and_complement_bounds
    (p ^ 2) (q ^ 2) n (b ^ 2) (fun _ => True) (fun _ _ _ _ => trivial)
    (fun N Q hN hQ _ => hbound N Q hN hQ)
  change (cls '' {G : FiniteGrp.{0} | Nat.card G = n}).ncard ≤ _
  simpa only [g_prime_sq (Fact.out : p.Prime), g_prime_sq (Fact.out : q.Prime), ← Nat.mul_assoc]
    using (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans hX

/-- At most 4096 isomorphism classes have order 196. -/
theorem g_one_hundred_ninety_six_le : g 196 ≤ 4096 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply g_prime_sq_mul_prime_sq_le_of_sylow_aut (p := 7) (q := 2) (b := 32)
    (by decide) (by decide) _ (fun _ hN S => card_sylow_two_mulAut_forty_nine_le hN S)
  intro d hd hm
  have hle := Nat.le_of_dvd (by decide : 0 < 2 ^ 2) hd
  change d % 7 = 1 % 7 at hm
  omega

/-- At most 36 isomorphism classes have order 225. -/
theorem g_two_hundred_twenty_five_le : g 225 ≤ 36 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply g_prime_sq_mul_prime_sq_le_of_sylow_aut (p := 5) (q := 3) (b := 3)
    (by decide) (by decide) _ (fun _ hN S => card_sylow_three_mulAut_twenty_five_le hN S)
  intro d hd hm
  have hle := Nat.le_of_dvd (by decide : 0 < 3 ^ 2) hd
  change d % 5 = 1 % 5 at hm
  have hc : d = 1 ∨ d = 6 := by omega
  rcases hc with rfl | rfl
  · rfl
  · exact ((by decide : ¬ 6 ∣ 3 ^ 2) hd).elim

/-- info: 'Erdos1160.g_one_hundred_ninety_six_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_one_hundred_ninety_six_le

/-- info: 'Erdos1160.g_two_hundred_twenty_five_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_two_hundred_twenty_five_le

end Erdos1160
