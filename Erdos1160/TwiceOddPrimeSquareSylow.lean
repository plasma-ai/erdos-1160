module

public import Erdos1160.PrimeSylowNormalizerIncidence
import Erdos1160.SylowCore
import Mathlib.GroupTheory.Transfer

@[expose] public section

open Subgroup

namespace Erdos1160

/-- Transfer to a Sylow two subgroup bounds the odd Sylow count by
the corresponding Sylow count of the normal odd-order complement. -/
theorem prime_square_sylow_count_one_of_twice_odd {G : Type} [Group G] [Finite G]
    {p k m : ℕ} [Fact p.Prime] (hG : Nat.card G = 2 * k) (hk : ¬2 ∣ k) (hc : k = p ^ 2 * m)
    (hm : ¬p ∣ 2 * m) (hcop : (p ^ 2).Coprime 2)
    (hs : ∀ d ∈ m.divisors, d ≡ 1 [MOD p] → d = 1) : Nat.card (Sylow p G) = 1 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := default
  obtain ⟨hP,hI⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) hG hk
  change Nat.card P = 2 at hP
  have hCyc : IsCyclic P := isCyclic_of_prime_card hP
  have hMin : (Nat.card G).minFac = 2 := (Nat.minFac_eq_two_iff _).mpr (hG ▸ dvd_mul_right 2 k)
  let f := MonoidHom.transferSylow P (hCyc.normalizer_le_centralizer hMin)
  let T := f.ker
  have ht : T.IsComplement' (P : Subgroup G) := hCyc.isComplement' hMin
  have hT : Nat.card T = k := ht.index_eq_card.symm.trans hI
  have hpg : Nat.card G = p ^ 2 * (2 * m) := by rw [hG,hc]; ac_rfl
  have hle (Q : Sylow p G) : Q.toSubgroup ≤ T := by
    intro a ha
    have hQ := (sylow_card_index_of_card_eq_prime_pow_mul Q hpg hm).1
    have h1 := (orderOf_map_dvd f a).trans (Q.toSubgroup.orderOf_dvd_natCard ha)
    rw [hQ] at h1
    have h2 := orderOf_dvd_natCard (f a)
    rw [hP] at h2
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop h1 h2)
  let U : Sylow p T := default
  have hUT := (sylow_card_index_of_card_eq_prime_pow_mul U (hT.trans hc)
    (fun h => hm (dvd_mul_of_dvd_right h 2))).2
  have h₁ := hs _ (Nat.mem_divisors.mpr ⟨hUT ▸ U.card_dvd_index,hUT ▸ U.toSubgroup.index_ne_zero_of_finite⟩)
    (card_sylow_modEq_one p T)
  have h₂ := Nat.card_le_card_of_injective (fun Q : Sylow p G => Q.subtype (hle Q))
    (fun _ _ h => Sylow.subtype_injective h)
  rw [h₁] at h₂
  exact Nat.le_antisymm h₂ Nat.card_pos

end Erdos1160
