module

public import Erdos1160.SylowPrimeSuccessorKernel

import all Erdos1160.SolvableOrderFourHundredEighty
import Erdos1160.OrderSevenHundredSixtySylow
import Erdos1160.OrderThreeHundredEightySylow

/-!
# Normal subgroups from small Sylow action images

For groups of orders 3040 and 3800, the nontrivial Sylow nineteen action
has image of order 380 or 760. A normal subgroup of order nineteen in the
image lifts to a normal subgroup of the same order.
-/

public section

open Equiv Subgroup

namespace Erdos1160

/-- The nontrivial action of degree `p + 1` has kernel order `k` dividing
the point stabilizer order `a`, with `a / k` dividing `p * (p - 1)`. -/
theorem normal_prime_or_sylow_successor_kernel {p m a : ℕ} [Fact p.Prime]
    (hp : ¬ p ∣ m) (ha : a * (p + 1) = p * m)
    (hd : ∀ d ∈ m.divisors, d ≡ 1 [MOD p] → d = 1 ∨ d = p + 1)
    (G : FiniteGrp.{0}) (hG : Nat.card G = p * m) :
    HasNormalPrime p G ∨ ∃ K : Subgroup G, K.Normal ∧
      Nat.card K ∈ a.divisors ∧ ¬ p ∣ Nat.card K ∧ a / Nat.card K ∣ p * (p - 1) := by
  classical
  let P : Sylow p G := default
  have hP (Q : Sylow p G) : Nat.card Q = p ∧ Q.index = m := by
    simpa only [pow_one] using sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1)
      (by simpa only [pow_one] using hG) hp
  have hdiv : Nat.card (Sylow p G) ∣ m := (hP P).2 ▸ P.card_dvd_index
  rcases hd _ (Nat.mem_divisors.mpr ⟨hdiv, fun h => hp (h ▸ dvd_zero p)⟩)
      (card_sylow_modEq_one p G) with h | h
  · let : Subsingleton (Sylow p G) := Finite.card_le_one_iff_subsingleton.mp h.le
    exact Or.inl ⟨P, P.normal_of_subsingleton, (hP P).1⟩
  let : Fintype (Sylow p G) := Fintype.ofFinite _
  have hX : Fintype.card (Sylow p G) = p + 1 := Nat.card_eq_fintype_card.symm.trans h
  exact Or.inr ⟨_, inferInstanceAs (MulAction.toPermHom G (Sylow p G)).ker.Normal,
    sylow_prime_action_kernel_divisors P (fun Q => (hP Q).1) h
      (Nat.lt_succ_of_le (Fact.out : p.Prime).one_le) (ha.trans hG.symm)
      (b := p * (p - 1)) (fun s hs _ => card_normalizer_prime_perm_succ_dvd
        (Fact.out : p.Prime) hX (zpowers s) ((Nat.card_zpowers s).trans hs))⟩

/-- Each group at either of the two orders has a normal Sylow nineteen subgroup. -/
theorem hasNormalNineteen_of_order3040_or_3800 (G : FiniteGrp.{0})
    (hG : Nat.card G = 3040 ∨ Nat.card G = 3800) : HasNormalPrime 19 G := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  have aux {m a : ℕ} (hcard : Nat.card G = 19 * m) (hm : ¬ 19 ∣ m) (ha : a * 20 = 19 * m)
      (hd : ∀ d ∈ m.divisors, d ≡ 1 [MOD 19] → d = 1 ∨ d = 20)
      (hk : ∀ k ∈ a.divisors, ¬ 19 ∣ k → a / k ∣ 342 →
        k < 19 ∧ (19 * m / k = 380 ∨ 19 * m / k = 760)) : HasNormalPrime 19 G := by
    rcases normal_prime_or_sylow_successor_kernel hm ha hd G hcard with h | ⟨K, hN, hdK, hpK, him⟩
    · exact h
    let : K.Normal := hN
    obtain ⟨hlt, hquot⟩ := hk _ hdK hpK him
    rw [← hcard, ← K.index_eq_card_div, K.index_eq_card] at hquot
    obtain ⟨T, hT, hTc⟩ : ∃ T : Subgroup (G ⧸ K), T.Normal ∧ Nat.card T = 19 :=
      hquot.elim order380_has_normal_nineteen (order760_has_normal_nineteen order380_has_normal_nineteen)
    refine normal_prime_of_quotient_prime K (by decide : Nat.Prime 19) rfl
      ((by decide : Nat.Prime 19).coprime_iff_not_dvd.mpr hpK) ?_ T hT hTc
    intro d hd hm
    have hlt' : d < 19 := lt_of_le_of_lt (Nat.le_of_dvd Nat.card_pos hd) hlt
    change d % 19 = 1 % 19 at hm
    omega
  rcases hG with h | h
  · exact aux (m := 160) (a := 152) h (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact aux (m := 200) (a := 190) h (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end Erdos1160
