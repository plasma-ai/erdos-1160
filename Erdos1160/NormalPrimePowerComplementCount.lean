module

public import Erdos1160.PrimeSquareSylowSplitCount

import Erdos1160.DihedralBinaryKernelCount
import all Erdos1160.FullIndexPrimeSylowCount

/-!
# Counting normal prime-power Sylow kernels with a coprime complement

The images of generators of the complement determine the split action.
The prime factor length of its order bounds the number of generators.
-/

@[expose] public section

namespace Erdos1160

/-- A forced normal Sylow subgroup gives a count by kernel classes,
complement classes, and generator images. -/
theorem g_prime_pow_mul_le_of_unique_sylow_count
    {p a m : ℕ} [Fact p.Prime] (hcop : p.Coprime m)
    (hcount : ∀ d : ℕ, d ∣ m → d ≡ 1 [MOD p] → d = 1) :
    g (p ^ a * m) ≤ g (p ^ a) * (g m * (p ^ a) ^ (a * m.primeFactorsList.length)) := by
  let n := p ^ a * m
  let B := (p ^ a) ^ (a * m.primeFactorsList.length)
  let R (E : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = p ^ a ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = m ∧ True ∧ HasSplitPresentation N Q E
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = n} ⊆ classesWith R n := by
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨N, hN, Q, hQ, hsplit⟩ :=
      split_of_card_prime_pow_mul_of_unique_sylow_count hcop hcount G hG
    exact ⟨G, ⟨hG, N, hN, Q, hQ, trivial, hsplit⟩, rfl⟩
  have hB (N Q : FiniteGrp.{0}) (hN : Nat.card N = p ^ a) (hQ : Nat.card Q = m) :
      gWith (HasSplitPresentation N Q) n ≤ B := by
    let : Finite (MulAut N) := Finite.of_injective
      (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
    let : Finite (Q →* MulAut N) := Finite.of_injective
      (fun f : Q →* MulAut N => (f : Q → MulAut N)) DFunLike.coe_injective
    have hp : p.Prime := Fact.out
    have hNr : Group.rank N ≤ a := rank_le_of_card_prime_pow N hp hN
    have hQr : Group.rank Q ≤ m.primeFactorsList.length := hQ ▸ rank_le_prime_factor_length Q
    have hAut : Nat.card (MulAut N) ≤ (p ^ a) ^ a := by
      have h := card_mulAut_le_card_pow_rank N
      rw [hN] at h
      exact h.trans (Nat.pow_le_pow_right (Nat.pow_pos hp.pos) hNr)
    apply gWith_split_le_of_representatives N Q n B
    refine ⟨Q →* MulAut N, inferInstance, id, ?_, fun f => ⟨f, ⟨MulEquiv.refl _⟩⟩⟩
    calc
      _ ≤ Nat.card (MulAut N) ^ Group.rank Q := card_monoidHom_le_card_pow_rank
      _ ≤ Nat.card (MulAut N) ^ m.primeFactorsList.length := Nat.pow_le_pow_right Nat.card_pos hQr
      _ ≤ ((p ^ a) ^ a) ^ m.primeFactorsList.length := Nat.pow_le_pow_left hAut _
      _ = B := (pow_mul (p ^ a) a m.primeFactorsList.length).symm
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans
    (gWith_split_le_of_kernel_and_complement_bounds (p ^ a) m n B
      (fun _ => True) (fun _ _ _ _ => trivial) (fun N Q hN hQ _ => hB N Q hN hQ))

end Erdos1160

/--
info: 'Erdos1160.g_prime_pow_mul_le_of_unique_sylow_count' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_prime_pow_mul_le_of_unique_sylow_count
