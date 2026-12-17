module

public import Erdos1160.ElementaryFrattiniActionObstruction
public import Erdos1160.OrderFourAutomorphismInvolutions

@[expose] public section

open Subgroup

namespace Erdos1160

/-- An elementary Frattini subgroup of order four is central in a finite
two-group. Its automorphism group has order dividing six, so a nontrivial
conjugation image would have order two. -/
theorem frattini_le_center_of_elementary_card_four {P : Type}
    [Group P] [Finite P] (hp : IsPGroup 2 P) (hcard : Nat.card (frattini P) = 4)
    (hsq : ∀ x : frattini P, x ^ 2 = 1) :
    frattini P ≤ center P := by
  let H := frattini P
  let C := centralizer (H : Set P)
  let : Finite (MulAut H) := Finite.of_injective (fun a : MulAut H => (a : H → H)) DFunLike.coe_injective
  have hdiv := card_dvd_of_injective _ (QuotientGroup.kerLift_injective H.normalizerMonoidHom)
  rw [normalizerMonoidHom_ker, ← index, ← relIndex, H.normalizer_eq_top, relIndex_top_right] at hdiv
  have h₆ : C.index ∣ 6 := hdiv.trans (card_mulAut_order_four_dvd_six hcard)
  obtain ⟨n, hn⟩ := hp.exists_card_eq
  have htwo : C.index ∣ 2 ^ n := hn ▸ C.index_dvd_card
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp htwo
  have hkval : k ≤ 2 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
    have hle := Nat.le_of_dvd (by decide : 0 < 6) h₆
    rw [hk] at hle
    omega
  have hc : C.index = 1 := by
    interval_cases k
    · exact hk
    · exact (frattini_centralizer_index_ne_two_of_elementary hp hsq hk).elim
    · rw [hk] at h₆
      exact ((by decide : ¬ (4 : ℕ) ∣ 6) h₆).elim
  have htop : C = ⊤ := index_eq_one.mp hc
  intro x hx
  apply mem_center_iff.mpr
  intro y
  have hy : y ∈ C := htop ▸ mem_top y
  exact (mem_centralizer_iff.mp hy x hx).symm

end Erdos1160

/-- info: 'Erdos1160.frattini_le_center_of_elementary_card_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.frattini_le_center_of_elementary_card_four
