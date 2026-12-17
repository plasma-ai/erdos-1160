module

public import Erdos1160.PrimeCofactor

import Erdos1160.OrderFourAndSix
import Erdos1160.OrderNinety
import Mathlib.GroupTheory.IndexNormal

/-!
# Actions on a normal prime-order subgroup through an index-two quotient

A normal subgroup of the complement with order coprime to the automorphism
group acts trivially. If it has index two, the quotient admits at most two
actions on a cyclic group of prime order.
-/

@[expose] public section

namespace Erdos1160

/-- An index-two subgroup of order coprime to `p - 1` bounds the number of actions by two. -/
theorem card_actions_on_prime_le_two_of_index_two {P : Type} [Group P] [Finite P]
    {p : ℕ} [Fact p.Prime] (S : Subgroup P) (hi : S.index = 2)
    (hc : (Nat.card S).Coprime (p - 1)) :
    Nat.card (P →* MulAut (CyclicPrime p)) ≤ 2 := by
  let : S.Normal := Subgroup.normal_of_index_eq_two hi
  let C := CyclicPrime p
  have hC : Nat.card C = p := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let : IsCyclic C := isCyclic_of_prime_card hC
  have hAut : Nat.card (MulAut C) = p - 1 := by
    rw [IsCyclic.card_mulAut, hC, Nat.totient_prime (Fact.out : p.Prime)]
  have hker (f : P →* MulAut C) : S ≤ f.ker := by
    let u := f.comp S.subtype
    have hdS := Subgroup.card_range_dvd u
    have hdAut := u.range.card_subgroup_dvd_card
    rw [hAut] at hdAut
    have hu : u = 1 :=
      MonoidHom.range_eq_bot_iff.mp (Subgroup.card_eq_one.mp (Nat.dvd_one.mp (hc ▸ Nat.dvd_gcd hdS hdAut)))
    intro x hx
    exact MonoidHom.mem_ker.mpr (DFunLike.congr_fun hu ⟨x, hx⟩)
  let encode (f : P →* MulAut C) := QuotientGroup.lift S f (hker f)
  have hinj : Function.Injective encode := by
    intro f k he
    exact MonoidHom.ext fun x => DFunLike.congr_fun he (QuotientGroup.mk x)
  let : Finite (MulAut C) :=
    Finite.of_injective (fun f : MulAut C => (f : C → C)) DFunLike.coe_injective
  let : Finite ((P ⧸ S) →* MulAut C) :=
    Finite.of_injective (fun f : (P ⧸ S) →* MulAut C => (f : P ⧸ S → MulAut C)) DFunLike.coe_injective
  exact (Nat.card_le_card_of_injective encode hinj).trans
    ((card_actions_on_prime_le p (P ⧸ S)).trans_eq (S.index_eq_card.symm.trans hi))

private theorem g_prime_mul_le_two_mul_of_normal_prime {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hq2 : ¬ q ∣ 2) (hcp : p.Coprime (q ^ r * 2))
    (hca : (q ^ r).Coprime (p - 1))
    (hN : ∀ G : FiniteGrp.{0}, Nat.card G = p * (q ^ r * 2) → HasNormalPrime p G) :
    g (p * (q ^ r * 2)) ≤ 2 * g (q ^ r * 2) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have horders : {G : FiniteGrp.{0} | Nat.card G = p * (q ^ r * 2)} =
      {G : FiniteGrp.{0} | Nat.card G = p * (q ^ r * 2) ∧ HasNormalPrime p G} := by
    ext G
    exact ⟨fun h => ⟨h, hN G h⟩, And.left⟩
  have he : g (p * (q ^ r * 2)) = gWith (HasNormalPrime p) (p * (q ^ r * 2)) := by
    unfold g gWith
    rw [horders]
  rw [he]
  refine normal_prime_classes_le_of_actions_le p (q ^ r * 2) 2 hcp fun P hP => ?_
  let S : Sylow q P := default
  obtain ⟨hs, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul S hP hq2
  exact card_actions_on_prime_le_two_of_index_two S hi (hs.symm ▸ hca)

private theorem g_prime_mul_le_two_mul_of_unique_sylow {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hq2 : ¬ q ∣ 2) (hcp : p.Coprime (q ^ r * 2))
    (hca : (q ^ r).Coprime (p - 1))
    (hcount : ∀ d : Fin (q ^ r * 2 + 1),
      (d : ℕ) ∣ q ^ r * 2 → (d : ℕ) ≡ 1 [MOD p] → (d : ℕ) = 1) :
    g (p * (q ^ r * 2)) ≤ 2 * g (q ^ r * 2) :=
  g_prime_mul_le_two_mul_of_normal_prime hp hq hq2 hcp hca fun G hG =>
    exists_normal_prime_of_unique_sylow_count hp hcp
      (fun d hd hc => hcount ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos hq.pos) (by decide)) hd)⟩ hd hc) hG

/-- A normal Sylow eleven subgroup gives at most four classes at order 66. -/
theorem g_sixty_six_le_four : g 66 ≤ 4 := by
  have h := g_prime_mul_le_two_mul_of_unique_sylow (p := 11) (q := 3) (r := 1)
    (by decide) Nat.prime_three (by decide) (by decide) (by decide) (by decide +kernel)
  change g 66 ≤ 2 * g 6 at h
  simpa only [g_six] using h

/-- A normal Sylow seven subgroup gives at most four classes at order 70. -/
theorem g_seventy_le_four : g 70 ≤ 4 := by
  have h := g_prime_mul_le_two_mul_of_unique_sylow (p := 7) (q := 5) (r := 1)
    Nat.prime_seven Nat.prime_five (by decide) (by decide) (by decide) (by decide +kernel)
  change g 70 ≤ 2 * g 10 at h
  simpa only [show g 10 = 2 from g_twice_prime Nat.prime_five (by decide)] using h

/-- A normal Sylow seventeen subgroup gives at most four classes at order 102. -/
theorem g_one_hundred_two_le_four : g 102 ≤ 4 := by
  have h := g_prime_mul_le_two_mul_of_unique_sylow (p := 17) (q := 3) (r := 1)
    (by decide) Nat.prime_three (by decide) (by decide) (by decide) (by decide +kernel)
  change g 102 ≤ 2 * g 6 at h
  simpa only [g_six] using h

/-- The order-18 complement acts on its normal Sylow five subgroup through a quotient of order two. -/
theorem g_ninety_le_ten : g 90 ≤ 10 := by
  have h := g_prime_mul_le_two_mul_of_normal_prime (p := 5) (q := 3) (r := 2)
    Nat.prime_five Nat.prime_three (by decide) (by decide) (by decide)
      (fun _ hG => exists_normal_five_of_card_ninety hG)
  exact h.trans (Nat.mul_le_mul_left 2 g_eighteen_le_five)

end Erdos1160

/-- info: 'Erdos1160.g_ninety_le_ten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_ninety_le_ten
