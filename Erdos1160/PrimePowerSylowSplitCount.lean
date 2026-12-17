module

public import Erdos1160.PrimeSquareSylowSplitCount
import Erdos1160.DihedralBinaryKernelCount

/-!
# Split extensions by a prime-power complement

A unique admissible Sylow count forces a split extension. The complement
acts through a fixed Sylow subgroup of the automorphism group of the
kernel. The number of generators of the complement bounds the number
of such actions.
-/

@[expose] public section

namespace Erdos1160

/-- A bound on the relevant Sylow subgroup of each kernel automorphism group
gives a group count when the Sylow kernel is forced to be normal. -/
theorem g_prime_pow_mul_prime_pow_le_of_sylow_aut
    {p q a b B : ℕ} [Fact p.Prime] [Fact q.Prime] (hcop : p.Coprime (q ^ b)) (hB : 0 < B)
    (hcount : ∀ d : ℕ, d ∣ q ^ b → d ≡ 1 [MOD p] → d = 1)
    (hcap : ∀ N : FiniteGrp.{0}, Nat.card N = p ^ a →
      ∀ S : Sylow q (MulAut N), Nat.card S ≤ B) :
    g (p ^ a * q ^ b) ≤ g (p ^ a) * (g (q ^ b) * B ^ b) := by
  let n := p ^ a * q ^ b
  let X := classesWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = p ^ a ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = q ^ b ∧ True ∧ HasSplitPresentation N Q E) n
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = n} ⊆ X := by
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨N, hN, Q, hQ, h⟩ := split_of_card_prime_pow_mul_of_unique_sylow_count hcop hcount G hG
    exact ⟨G, ⟨hG, N, hN, Q, hQ, trivial, h⟩, rfl⟩
  have hbound (N Q : FiniteGrp.{0}) (hN : Nat.card N = p ^ a) (hQ : Nat.card Q = q ^ b) :
      gWith (HasSplitPresentation N Q) n ≤ B ^ b := by
    let : Finite (MulAut N) := Finite.of_injective
      (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
    let S : Sylow q (MulAut N) := default
    exact gWith_split_le_of_sylow_aut N Q n B b (IsPGroup.of_card hQ)
      (rank_le_of_card_prime_pow Q (Fact.out : q.Prime) hQ) S (hcap N hN S) hB
  have hX := gWith_split_le_of_kernel_and_complement_bounds
    (p ^ a) (q ^ b) n (B ^ b) (fun _ => True) (fun _ _ _ _ => trivial)
    (fun N Q hN hQ _ => hbound N Q hN hQ)
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans hX

/--
info: 'Erdos1160.g_prime_pow_mul_prime_pow_le_of_sylow_aut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g_prime_pow_mul_prime_pow_le_of_sylow_aut

end Erdos1160
