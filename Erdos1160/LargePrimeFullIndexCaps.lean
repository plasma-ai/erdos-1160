module

public import Erdos1160.FullIndexPrimeSylowCount

import all Erdos1160.FullIndexPrimeSylowCount
import Erdos1160.OrderFiftySix
import Erdos1160.OrderNinetySixNormalThree
import Erdos1160.OrderTwentyFour

/-!
# Bounds at orders 552, 616, and 992

The Sylow subgroup for the largest prime is normal or has a full-index
conjugacy class. In the second case, transfer produces a normal complement.
The automorphisms of that complement embed into its permutation group,
which bounds the number of actions of the cyclic Sylow subgroup.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory

namespace Erdos1160

private theorem card_sylow_mulAut_le_of_factorial_not_dvd {p m k : ℕ} [Fact p.Prime]
    (N : FiniteGrp.{0}) (hN : Nat.card N = m) (S : Sylow p (MulAut N))
    (hdiv : ¬ p ^ (k + 1) ∣ m.factorial) : Nat.card S ≤ p ^ k := by
  let : Finite (MulAut N) := Finite.of_injective
    (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  have hinj : Function.Injective (MulAut.toPerm N) := fun f g h =>
    MulEquiv.ext fun x => Equiv.congr_fun h x
  have hd := Subgroup.card_dvd_of_injective (MulAut.toPerm N) hinj
  rw [Nat.card_perm, hN] at hd
  obtain ⟨j, hj⟩ := S.isPGroup'.exists_card_eq
  have hS := S.toSubgroup.card_subgroup_dvd_card.trans hd
  rw [show Nat.card S.toSubgroup = p ^ j from hj] at hS
  have hjk : j ≤ k := by
    by_contra! h
    exact hdiv ((pow_dvd_pow p h).trans hS)
  rw [hj]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hjk

private theorem g_prime_mul_le_of_full_index_sylow_aut_bound
    {p m b : ℕ} [Fact p.Prime] (hcop : p.Coprime m)
    (hcount : ∀ d, d ∣ m → d ≡ 1 [MOD p] → d = 1 ∨ d = m) (hb : 0 < b)
    (hAut : ∀ N : FiniteGrp.{0}, Nat.card N = m → ∀ S : Sylow p (MulAut N), Nat.card S ≤ b) :
    g (p * m) ≤ (m + b) * g m := by
  let hp : p.Prime := Fact.out
  let : NeZero p := ⟨hp.ne_zero⟩
  let C := FiniteGrp.of (CyclicPrime p)
  let A := classesWith (HasNormalPrime p) (p * m)
  let B := classesWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = m ∧
    HasSplitPresentation N C E) (p * m)
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = p * m} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    rcases prime_sylow_normal_or_full_index_split hp hcop hcount G hG with h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  have hA : A.ncard ≤ m * g m := normal_prime_classes_le p m hcop
  have hB : B.ncard ≤ g m * b := by
    apply gWith_split_le_of_fixed_complement_bound
    intro N hN
    let S : Sylow p (MulAut N) := default
    have hC : Nat.card C = p := by
      change Nat.card (CyclicPrime p) = p
      simp [CyclicPrime]
    have hCP : IsPGroup p C := IsPGroup.of_card (n := 1) (by simpa only [pow_one] using hC)
    simpa only [pow_one] using
      gWith_split_le_of_sylow_aut N C (p * m) b 1 hCP (cyclic_prime_rank_le_one p) S (hAut N hN S) hb
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ m * g m + g m * b := Nat.add_le_add hA hB
    _ = _ := by rw [Nat.mul_comm (g m), Nat.add_mul]

/-- There are at most 1551 isomorphism classes of groups of order 552. -/
theorem g_five_hundred_fifty_two_le : g 552 ≤ 1551 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  have h := g_prime_mul_le_of_full_index_sylow_aut_bound (p := 23) (m := 24) (b := 23)
    (by decide) (full_index_count_of_finite (by decide) (by decide +kernel)) (by decide)
    (fun N hN S => card_sylow_mulAut_le_of_factorial_not_dvd (k := 1) N hN S (by decide +kernel))
  exact h.trans (Nat.mul_le_mul_left _ g_twenty_four_le_thirty_three)

/-- There are at most 8055350 isomorphism classes of groups of order 616. -/
theorem g_six_hundred_sixteen_le : g 616 ≤ 8055350 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h := g_prime_mul_le_of_full_index_sylow_aut_bound (p := 11) (m := 56) (b := 11 ^ 5)
    (by decide) (full_index_count_of_finite (by decide) (by decide +kernel)) (by decide)
    (fun N hN S => card_sylow_mulAut_le_of_factorial_not_dvd (k := 5) N hN S (by decide +kernel))
  exact h.trans (Nat.mul_le_mul_left _ g_fifty_six_le_fifty)

/-- There are at most 5985 isomorphism classes of groups of order 992. -/
theorem g_nine_hundred_ninety_two_le : g 992 ≤ 5985 := by
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  have h := g_prime_mul_le_of_full_index_sylow_aut_bound (p := 31) (m := 32) (b := 31)
    (by decide) (full_index_count_of_finite (by decide) (by decide +kernel)) (by decide)
    (fun N hN S => card_sylow_mulAut_le_of_factorial_not_dvd (k := 1) N hN S (by decide +kernel))
  exact h.trans (Nat.mul_le_mul_left _ g_thirty_two_le_ninety_five)

/-- info: 'Erdos1160.g_five_hundred_fifty_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_five_hundred_fifty_two_le

/-- info: 'Erdos1160.g_six_hundred_sixteen_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_six_hundred_sixteen_le

/-- info: 'Erdos1160.g_nine_hundred_ninety_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_nine_hundred_ninety_two_le

end Erdos1160
