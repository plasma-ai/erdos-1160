module

public import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Involutions centralizing subgroups of prime order

A subgroup of order four in the normalizer acts on the prime-order
subgroup. If every element of order dividing four squares to the identity,
this action cannot embed the order-four subgroup into the cyclic
automorphism group. A nonidentity element in the kernel is a centralizing
involution.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- If the normalizer of a prime-order subgroup has order divisible by four
and every element of order dividing four has square one, some involution
centralizes the subgroup. -/
theorem exists_involution_centralizing_prime_subgroup_of_four_dvd_card_normalizer
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (P : Subgroup G)
    (hP : Nat.card P = p) (hN : 4 ∣ Nat.card (Subgroup.normalizer (P : Set G)))
    (hsq : ∀ x : G, x ^ 4 = 1 → x ^ 2 = 1) :
    ∃ x : G, x ≠ 1 ∧ x ^ 2 = 1 ∧ x ∈ Subgroup.centralizer (P : Set G) := by
  let N := Subgroup.normalizer (P : Set G)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨T, hT⟩ := Sylow.exists_subgroup_card_pow_prime (G := N) 2 (n := 2) hN
  let i : T →* G := N.subtype.comp T.subtype
  have hi : Function.Injective i := N.subtype_injective.comp T.subtype_injective
  have ht (t : T) : t ^ 2 = 1 := by
    have hfour : t ^ 4 = 1 := by
      change t ^ (2 ^ 2 : ℕ) = 1
      rw [← hT]
      exact pow_card_eq_one'
    apply hi
    rw [map_pow, map_one]
    exact hsq (i t) (by rw [← map_pow, hfour, map_one])
  let f := P.normalizerMonoidHom.comp T.subtype
  have hni : ¬ Function.Injective f := by
    intro hf
    let : IsCyclic P := isCyclic_of_prime_card hP
    let : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp
    let e : MulAut P ≃* (ZMod p)ˣ :=
      cast (congrArg (fun n => MulAut P ≃* (ZMod n)ˣ) hP) (IsCyclic.mulAutMulEquiv P)
    let : IsCyclic T := isCyclic_of_injective (e.toMonoidHom.comp f) (e.injective.comp hf)
    obtain ⟨t, hgen⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic T)
    have hd := orderOf_dvd_of_pow_eq_one (ht t)
    rw [hgen, hT] at hd
    exact (by decide : ¬ 2 ^ 2 ∣ (2 : ℕ)) hd
  obtain ⟨t, htne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp
    (fun he => hni ((MonoidHom.ker_eq_bot_iff f).mp he))
  have hker : (t.val : N) ∈ P.normalizerMonoidHom.ker := t.property
  rw [Subgroup.normalizerMonoidHom_ker] at hker
  refine ⟨i t.val, fun he => htne (Subtype.ext (hi (he.trans (map_one i).symm))),
    ?_, hker⟩
  rw [← map_pow, ht, map_one]

/-- An odd number of Sylow subgroups leaves the factor four of the group
order in each Sylow normalizer. -/
theorem exists_involution_centralizing_sylow_of_odd_count
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (hP : Nat.card P = p) (hG : 4 ∣ Nat.card G) (hodd : Odd (Nat.card (Sylow p G)))
    (hsq : ∀ x : G, x ^ 4 = 1 → x ^ 2 = 1) :
    ∃ x : G, x ≠ 1 ∧ x ^ 2 = 1 ∧ x ∈ Subgroup.centralizer (P : Set G) := by
  apply exists_involution_centralizing_prime_subgroup_of_four_dvd_card_normalizer
    (Fact.out : p.Prime) (P : Subgroup G) hP _ hsq
  let N := Subgroup.normalizer (P : Set G)
  have hcop : (2 ^ 2).Coprime (Nat.card (Sylow p G)) := hodd.coprime_two_left.pow_left 2
  apply hcop.dvd_of_dvd_mul_right
  rw [P.card_eq_index_normalizer]
  change 4 ∣ Nat.card N * N.index
  rwa [N.card_mul_index]

/--
info: 'Erdos1160.exists_involution_centralizing_sylow_of_odd_count' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_involution_centralizing_sylow_of_odd_count

end Erdos1160
