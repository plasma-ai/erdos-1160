module

public import Erdos1160.OddNilpotentAut
public import Erdos1160.OrderTwentySeven
public import Erdos1160.PrimeCofactor
public import Erdos1160.PrimeSquareAndFifteen
public import Erdos1160.TwiceOddOrderCount

/-!
# Twice a prime times a power of a different odd prime

A Sylow subgroup of prime order is central when the group order is coprime
to the order of its automorphism group. If its index is a prime power, the
odd-order group is nilpotent. Transfer and the Sylow two bound for its
automorphisms then count the groups of twice that order.
-/

@[expose] public section

open Subgroup

namespace Erdos1160

private theorem isNilpotent_of_central_prime_factor {G : Type*} [Group G] [Finite G]
    {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (hcop : p.Coprime (q ^ a))
    (hcount : ∀ d : ℕ, d ∣ q ^ a → d ≡ 1 [MOD p] → d = 1)
    (hact : (p * q ^ a).Coprime (p - 1)) (hG : Nat.card G = p * q ^ a) :
    Group.IsNilpotent G := by
  obtain ⟨N, hNnormal, hN⟩ := exists_normal_prime_of_unique_sylow_count hp hcop hcount hG
  let : N.Normal := hNnormal
  let : Fact p.Prime := ⟨hp⟩
  let : IsCyclic N := isCyclic_of_prime_card hN
  let : Finite (MulAut N) := Finite.of_injective
    (fun f : MulAut N => (f : N → N)) DFunLike.coe_injective
  have hAut : Nat.card (MulAut N) = p - 1 := by
    rw [IsCyclic.card_mulAut, hN, Nat.totient_prime hp]
  let i : G →* normalizer (N : Set G) := (MonoidHom.id G).codRestrict _ fun x => by
    rw [N.normalizer_eq_top]
    exact mem_top x
  let φ := N.normalizerMonoidHom.comp i
  have hcenter : N ≤ center G := centralizer_eq_top_iff_subset.mp (top_unique (by
    intro x _
    have hdG : orderOf (φ x) ∣ p * q ^ a := hG ▸
      (orderOf_map_dvd φ x).trans (orderOf_dvd_natCard x)
    have hdAut : orderOf (φ x) ∣ p - 1 := hAut ▸ orderOf_dvd_natCard (φ x)
    have hx : i x ∈ N.normalizerMonoidHom.ker :=
      MonoidHom.mem_ker.mpr (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hact hdG hdAut))
    rw [N.normalizerMonoidHom_ker] at hx
    exact hx))
  have hquotient : Nat.card (G ⧸ N) = q ^ a := by
    have h := N.card_mul_index
    rw [hN, hG, N.index_eq_card] at h
    exact Nat.mul_left_cancel hp.pos h
  let : Fact q.Prime := ⟨hq⟩
  let : Group.IsNilpotent (G ⧸ N) := (IsPGroup.of_card hquotient).isNilpotent
  exact isNilpotent_of_ker_le_center (QuotientGroup.mk' N) (by
    rw [QuotientGroup.ker_mk']
    exact hcenter)

/-- A nilpotent odd kernel contributes at most its order squared per class
when the complement has order two. -/
theorem g_two_mul_odd_le_of_nilpotent {k : ℕ} (hk : Odd k)
    (h : ∀ K : FiniteGrp.{0}, Nat.card K = k → Group.IsNilpotent K) :
    g (2 * k) ≤ k ^ 2 * g k := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : NeZero k := ⟨by rintro rfl; norm_num at hk⟩
  let K₀ := FiniteGrp.of (CyclicPrime k)
  have h₀ : Nat.card K₀ = k := by
    change Nat.card (CyclicPrime k) = k
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hbound := g_two_mul_odd_le_of_sylow_with_exception (B := k ^ 2) (E := 0)
    hk.not_two_dvd_nat K₀ h₀ (fun K hK => by
      let : Group.IsNilpotent K := h K hK
      let : Finite (MulAut K) := Finite.of_injective
        (fun f : MulAut K => (f : K → K)) DFunLike.coe_injective
      let S : Sylow 2 (MulAut K) := Classical.choice inferInstance
      have hcard : Nat.card S ≤ k ^ 2 := by
        simpa only [hK] using card_sylow_two_mulAut_odd_nilpotent_le (hK ▸ hk) S
      have hsub : Nat.card {x : S // x ^ 2 = 1} ≤ k ^ 2 := (Finite.card_subtype_le _).trans hcard
      exact ⟨S, hsub.trans (Nat.le_add_right _ _), fun _ => hsub⟩)
  simpa only [add_zero] using hbound

private theorem g_two_mul_central_prime_power_le {p q a : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hcop : p.Coprime (q ^ a))
    (hcount : ∀ d : Fin (q ^ a + 1), d.val ∣ q ^ a → d.val ≡ 1 [MOD p] → d.val = 1)
    (hact : (p * q ^ a).Coprime (p - 1)) (hodd : Odd (p * q ^ a)) :
    g (2 * (p * q ^ a)) ≤ (p * q ^ a) ^ 2 * (q ^ a * g (q ^ a)) := by
  have hcount' (d : ℕ) (hd : d ∣ q ^ a) (hmod : d ≡ 1 [MOD p]) : d = 1 :=
    hcount ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pow_pos hq.pos) hd)⟩ hd hmod
  exact (g_two_mul_odd_le_of_nilpotent hodd (fun K hK =>
    isNilpotent_of_central_prime_factor hp hq hcop hcount' hact hK)).trans
      (Nat.mul_le_mul_left _ (g_prime_mul_le_of_unique_sylow_count hp hcop hcount'))

/-- The count at order 270 follows from the normal subgroup of order five
in the odd kernel of order 135. -/
theorem g_two_hundred_seventy_le : g 270 ≤ 2460375 := by
  exact (g_two_mul_central_prime_power_le (p := 5) (q := 3) (a := 3)
    Nat.prime_five Nat.prime_three (by decide) (by decide +kernel) (by decide) (by decide)).trans
      (Nat.mul_le_mul_left (135 ^ 2) (Nat.mul_le_mul_left 27 g_twenty_seven_le_five))

/-- The count at order 306 follows from the normal subgroup of order seventeen
in the odd kernel of order 153. -/
theorem g_three_hundred_six_le : g 306 ≤ 421362 := by
  exact (g_two_mul_central_prime_power_le (p := 17) (q := 3) (a := 2)
    (by decide) Nat.prime_three (by decide) (by decide +kernel) (by decide) (by decide)).trans
      (Nat.mul_le_mul_left (153 ^ 2) (Nat.mul_le_mul_left 9 (g_prime_sq Nat.prime_three).le))

/-- The count at order 350 follows from the normal subgroup of order seven
in the odd kernel of order 175. -/
theorem g_three_hundred_fifty_le : g 350 ≤ 1531250 := by
  exact (g_two_mul_central_prime_power_le (p := 7) (q := 5) (a := 2)
    (by decide) Nat.prime_five (by decide) (by decide +kernel) (by decide) (by decide)).trans
      (Nat.mul_le_mul_left (175 ^ 2) (Nat.mul_le_mul_left 25 (g_prime_sq Nat.prime_five).le))

end Erdos1160

/-- info: 'Erdos1160.g_two_hundred_seventy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_two_hundred_seventy_le

/-- info: 'Erdos1160.g_three_hundred_six_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_three_hundred_six_le

/-- info: 'Erdos1160.g_three_hundred_fifty_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_three_hundred_fifty_le
