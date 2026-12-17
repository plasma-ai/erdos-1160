module

public import Erdos1160.GeneratorTupleQuotientCover
public import Erdos1160.SylowCore

import all Erdos1160.FullIndexPrimeSylowCount

/-!
# Core-free quotient counts from coset actions
-/

@[expose] public section

namespace Erdos1160

local instance binaryCoreFreeQuotientCountPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- A trivial binary Sylow core gives a faithful action on the odd number
of Sylow cosets. A padded generating tuple counts its possible images. -/
theorem gWith_binary_core_free_le_factorial_pow {u q : ℕ} (hq : Odd q) :
    gWith (fun Q => ∀ P : Sylow 2 Q, P.normalCore = ⊥) (2 ^ u * q) ≤
      q.factorial ^ (u + q.primeFactorsList.length) := by
  refine le_trans ?_ (gWith_of_embeds_perm_rank_le q (2 ^ u * q) (u + q.primeFactorsList.length))
  apply Set.ncard_le_ncard _ (classesWith_finite _ _)
  rintro c ⟨Q, ⟨hQ, hcore⟩, hcls⟩
  let P : Sylow 2 Q := default
  let H := P.toSubgroup
  have hindex : H.index = q := (sylow_card_index_of_card_eq_prime_pow_mul P hQ hq.not_two_dvd_nat).2
  let e : Q ⧸ H ≃ Fin q := (Finite.equivFin _).trans
    (finCongr (H.index_eq_card.symm.trans hindex))
  let f := MulAction.toPermHom Q (Q ⧸ H)
  have hf : Function.Injective f :=
    (MonoidHom.ker_eq_bot_iff f).mp (H.normalCore_eq_ker.symm.trans (hcore P))
  have hq0 : q ≠ 0 := by
    intro h
    simp [h] at hq
  have hlen := (Nat.perm_primeFactorsList_mul (pow_ne_zero u (by decide : 2 ≠ 0)) hq0).length_eq
  rw [← hQ, List.length_append, Nat.prime_two.primeFactorsList_pow, List.length_replicate] at hlen
  exact ⟨Q, ⟨hQ, ⟨e.permCongrHom.toMonoidHom.comp f, e.permCongrHom.injective.comp hf⟩,
    (rank_le_prime_factor_length Q).trans_eq hlen⟩, hcls⟩

end Erdos1160

/-- info: 'Erdos1160.gWith_binary_core_free_le_factorial_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_binary_core_free_le_factorial_pow
