module

public import Erdos1160.PrimeActionConjugacy
public import Mathlib.Data.Finite.Perm

/-!
# Prime-order actions on groups of order eight

The automorphism group embeds in the permutation group on eight elements.
Its order is therefore divisible by at most one factor of seven, which
allows at most one semidirect product type from nontrivial actions.
-/

@[expose] public section

open SemidirectProduct

namespace Erdos1160

/-- The trivial action and one representative cover all actions of a prime-order
group when that prime occurs at most once in the automorphism group order. -/
theorem exists_prime_action_representatives {p : ℕ} [Fact p.Prime]
    {P C : Type*} [Group P] [Finite P] [Group C] (hC : Nat.card C = p)
    (hAut : ¬ p ^ 2 ∣ Nat.card (MulAut P)) :
    ∃ ψ : C →* MulAut P, ∀ φ : C →* MulAut P, ∃ b : Bool,
      Nonempty (P ⋊[φ] C ≃* P ⋊[if b then ψ else 1] C) := by
  classical
  by_cases h : ∃ ψ : C →* MulAut P, ψ ≠ 1
  · obtain ⟨ψ, hψ⟩ := h
    refine ⟨ψ, fun φ => ?_⟩
    by_cases hφ : φ = 1
    · subst φ
      exact ⟨false, ⟨MulEquiv.refl _⟩⟩
    · exact ⟨true, semidirect_mulEquiv_of_prime_sq_not_dvd hC hAut φ ψ hφ hψ⟩
  · refine ⟨1, fun φ => ?_⟩
    by_cases hφ : φ = 1
    · subst φ
      exact ⟨false, ⟨MulEquiv.refl _⟩⟩
    · exact (h ⟨φ, hφ⟩).elim

/-- The automorphism group of an order-eight group has at most one factor of seven. -/
theorem forty_nine_not_dvd_card_mulAut_order_eight {P : Type*} [Group P] [Finite P]
    (hP : Nat.card P = 8) : ¬ 49 ∣ Nat.card (MulAut P) := by
  have hinj : Function.Injective (MulAut.toPerm P) := by
    intro a b h
    exact MulEquiv.ext fun x => congrArg (fun e : Equiv.Perm P => e x) h
  have hdvd := Subgroup.card_dvd_of_injective (MulAut.toPerm P) hinj
  rw [Nat.card_perm, hP] at hdvd
  exact fun h => (by decide : ¬ 49 ∣ Nat.factorial 8) (h.trans hdvd)

/-- At most two semidirect product types arise from actions of the group of
order seven on any fixed group of order eight. -/
theorem exists_seven_action_representatives (P : Type*) [Group P] [Finite P]
    (hP : Nat.card P = 8) :
    ∃ ψ : Multiplicative (ZMod 7) →* MulAut P,
      ∀ φ : Multiplicative (ZMod 7) →* MulAut P, ∃ b : Bool,
        Nonempty (P ⋊[φ] Multiplicative (ZMod 7) ≃*
          P ⋊[if b then ψ else 1] Multiplicative (ZMod 7)) := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  exact exists_prime_action_representatives (p := 7) (by simp)
    (forty_nine_not_dvd_card_mulAut_order_eight hP)

/-- info: 'Erdos1160.exists_seven_action_representatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_seven_action_representatives

end Erdos1160
