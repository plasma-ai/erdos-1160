module

public import Erdos1160.SylowCore
import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

@[expose] public section

open Subgroup

namespace Erdos1160

/-- In the indicated odd orders, transfer to the Sylow five gives a
normal complement in which the Sylow seven is unique. -/
theorem seven_sylow_count_one_of_odd_five_complement {G : Type} [Group G] [Finite G]
    [Fact (Nat.Prime 5)] [Fact (Nat.Prime 7)] {k m : ℕ}
    (hG : Nat.card G = 5 * k) (h5 : ¬5 ∣ k) (hk : k = 7 * m) (h7 : ¬7 ∣ 5 * m)
    (hc : (5 * k).Coprime 4) (hs : ∀ b ∈ m.divisors, b ≡ 1 [MOD 7] → b = 1) :
    Nat.card (Sylow 7 G) = 1 := by
  let P : Sylow 5 G := default
  obtain ⟨hP,hI⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) hG h5
  change Nat.card P = 5 at hP
  let : IsCyclic P := isCyclic_of_prime_card hP
  let j := P.toSubgroup.normalizerMonoidHom
  have hd := (card_range_dvd j).trans (normalizer (P : Set G)).card_subgroup_dvd_card
  rw [hG] at hd
  have h₄ := j.range.card_subgroup_dvd_card
  rw [IsCyclic.card_mulAut,hP] at h₄
  have hone := Nat.eq_one_of_dvd_coprimes hc hd h₄
  have hcentral : normalizer (P : Set G) ≤ centralizer (P : Set G) := by
    intro x hx
    let y : normalizer (P : Set G) := ⟨x,hx⟩
    have hh : y ∈ j.ker := by
      apply MonoidHom.mem_ker.mpr
      exact mem_bot.mp (j.range.eq_bot_of_card_eq hone ▸ (show j y ∈ j.range from ⟨y,rfl⟩))
    change y ∈ P.toSubgroup.normalizerMonoidHom.ker at hh
    rw [normalizerMonoidHom_ker] at hh
    exact hh
  let f := MonoidHom.transferSylow P hcentral
  let T := f.ker
  have ht := MonoidHom.ker_transferSylow_isComplement' P hcentral
  have hT : Nat.card T = k := ht.index_eq_card.symm.trans hI
  have hpg : Nat.card G = 7 ^ 1 * (5 * m) := by rw [hG,hk,pow_one]; ac_rfl
  have hle (Q : Sylow 7 G) : Q.toSubgroup ≤ T := by
    intro x hx
    have hQ := (sylow_card_index_of_card_eq_prime_pow_mul Q hpg h7).1
    have h1 := (orderOf_map_dvd f x).trans (Q.toSubgroup.orderOf_dvd_natCard hx)
    rw [hQ,pow_one] at h1
    have h2 := orderOf_dvd_natCard (f x)
    rw [hP] at h2
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (by decide : (7 : ℕ).Coprime 5) h1 h2)
  let U : Sylow 7 T := default
  have hUT := (sylow_card_index_of_card_eq_prime_pow_mul U (a := 1) (hT.trans hk)
    (fun h => h7 (dvd_mul_of_dvd_right h 5))).2
  have h₁ := hs _ (Nat.mem_divisors.mpr ⟨hUT ▸ U.card_dvd_index,hUT ▸ U.toSubgroup.index_ne_zero_of_finite⟩)
    (card_sylow_modEq_one 7 T)
  have h₂ := Nat.card_le_card_of_injective (fun Q : Sylow 7 G => Q.subtype (hle Q))
    (fun _ _ h => Sylow.subtype_injective h)
  rw [h₁] at h₂
  exact Nat.le_antisymm h₂ Nat.card_pos

end Erdos1160
