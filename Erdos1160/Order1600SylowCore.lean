module

public import Erdos1160.NormalPrime

import Erdos1160.BinaryFrattiniOddActions
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.External.Burnside.Burnside
import Erdos1160.OddHallPreimageCentralizer
import Erdos1160.SolvablePrimeSquareCore
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.Tactic.IntervalCases

/-!
# Normal odd subgroups at odd part twenty-five

The Sylow two-core quotient has a normal subgroup of order twenty-five.
The binary kernel has too few automorphisms of five-power order for a
faithful action. The centralizer in the preimage supplies a normal odd subgroup.
-/

@[expose] public section

namespace Erdos1160

private theorem prime_or_prime_sq_of_dvd_prime_sq_of_ne_one {p n : ℕ}
    (hp : p.Prime) (hd : n ∣ p ^ 2) (hne : n ≠ 1) : n = p ∨ n = p ^ 2 := by
  obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hk₀ : k ≠ 0 := by
    intro h
    exact hne (by simp [h])
  have hcases : k = 1 ∨ k = 2 := by omega
  rcases hcases with rfl | rfl
  · exact Or.inl (pow_one p)
  · exact Or.inr rfl

private theorem five_sq_not_dvd_card_mulAut_of_card_two_pow_le_seven
    {K : Type} [Group K] [Finite K] {a : ℕ} (ha : a ≤ 7) (hK : Nat.card K = 2 ^ a) :
    ¬ 5 ^ 2 ∣ Nat.card (MulAut K) := by
  intro h
  have hdiv := odd_prime_pow_dvd_glCard_of_dvd_mulAut (IsPGroup.of_card hK)
    Nat.prime_five (by decide) h
  have hrank := (rank_le_of_card_two_pow K hK).trans ha
  generalize hr : Group.rank K = d at hdiv hrank
  interval_cases d <;> exact (by decide +kernel : ¬ _ ∣ _) hdiv

private theorem normal_five_or_twenty_five_of_card_two_pow_mul_twenty_five_le_seven
    {G : Type} [Group G] [Finite G] {n : ℕ} (hn : n ≤ 7)
    (hG : Nat.card G = 2 ^ n * 25) :
    ∃ L : Subgroup G, L.Normal ∧ (Nat.card L = 5 ∨ Nat.card L = 25) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Group.IsSolvable G := burnside_solvable (p := 2) (q := 5) (a := n) (b := 2) hG
  let P : Sylow 2 G := default
  let K := P.normalCore
  have hP := (sylow_card_index_of_card_eq_prime_pow_mul P (a := n) (k := 25) hG
    (by decide)).1
  have hKdiv : Nat.card K ∣ 2 ^ n := by
    rw [← hP]
    exact Subgroup.card_dvd_of_le P.normalCore_le
  obtain ⟨a, ha, hK⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hKdiv
  have hAut := five_sq_not_dvd_card_mulAut_of_card_two_pow_le_seven (ha.trans hn) hK
  obtain ⟨b, _, hQ, H, hHn⟩ :=
    exists_normal_sylow_of_solvable_prime_square_core_quotient P (p := 5) (a := n)
      (e := 2) (by decide) le_rfl hG
  have hnot : ¬ 5 ∣ 2 ^ b := fun hd => (by decide : ¬ 5 ∣ 2) (Nat.prime_five.dvd_of_dvd_pow hd)
  have hH := (sylow_card_index_of_card_eq_prime_pow_mul H (a := 2)
    (k := 2 ^ b) (hQ.trans (mul_comm _ _)) hnot).1
  let : (H : Subgroup (G ⧸ K)).Normal := hHn
  let π := QuotientGroup.mk' K
  let W := (H : Subgroup (G ⧸ K)).comap π
  let : W.Normal := Subgroup.normal_comap π
  have hKW : K ≤ W := QuotientGroup.le_comap_mk' K H
  let J := K.subgroupOf W
  let : J.Normal := (inferInstance : K.Normal).subgroupOf W
  let eJ := Subgroup.subgroupOfEquivOfLe hKW
  have hi : J.index = 5 ^ 2 := by
    change K.relIndex W = 5 ^ 2
    rw [← QuotientGroup.ker_mk' K, Subgroup.relIndex_ker W π]
    rw [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective K)]
    exact hH
  have hcop : (Nat.card J).Coprime J.index := by
    rw [Nat.card_congr eJ.toEquiv, hK, hi]
    exact (by decide : Nat.Coprime 2 25).pow_left a
  obtain ⟨A, hA⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  have hAsize : Nat.card A = 25 := hA.symm.index_eq_card.symm.trans hi
  let f := (MulAut.conjNormal (H := J)).comp A.subtype
  have hJAut : ¬ 25 ∣ Nat.card (MulAut J) := by
    rw [Nat.card_congr (MulAut.congr eJ).toEquiv]
    exact hAut
  have hkerProd := Subgroup.card_ker_mul_card_range f
  have hkerDvd : Nat.card f.ker ∣ 25 := hAsize ▸ f.ker.card_subgroup_dvd_card
  have hkerNe : Nat.card f.ker ≠ 1 := by
    intro h
    rw [h, one_mul, hAsize] at hkerProd
    exact hJAut (hkerProd ▸ f.range.card_subgroup_dvd_card)
  have hkerPrime : 5 ∣ Nat.card f.ker := by
    rcases prime_or_prime_sq_of_dvd_prime_sq_of_ne_one Nat.prime_five hkerDvd hkerNe with h | h
    · exact h.symm ▸ dvd_rfl
    · exact h.symm ▸ (by decide : 5 ∣ 25)
  let q := W.subtype.comp A.subtype
  have hq : Function.Injective q := W.subtype_injective.comp A.subtype_injective
  let C := f.ker.map q
  have hCcard : Nat.card C = Nat.card f.ker := Subgroup.card_map_of_injective hq
  have hCle : C ≤ W ⊓ Subgroup.centralizer (K : Set G) := by
    rintro _ ⟨x, hx, rfl⟩
    constructor
    · exact (x : W).property
    · apply Subgroup.mem_centralizer_iff.mpr
      intro y hy
      let z : J := ⟨⟨y, hKW hy⟩, hy⟩
      have hfx : f x = 1 := MonoidHom.mem_ker.mp hx
      have he := congrArg (fun u : MulAut J => ((u z : W) : G)) hfx
      change ((MulAut.conjNormal (H := J) (x : W) z : W) : G) = y at he
      rw [MulAut.conjNormal_apply] at he
      change (x : G) * y * (x : G)⁻¹ = y at he
      exact (mul_inv_eq_iff_eq_mul.mp he).symm
  have hCprime : 5 ∣ Nat.card (W ⊓ Subgroup.centralizer (K : Set G) : Subgroup G) :=
    (hCcard.symm ▸ hkerPrime).trans (Subgroup.card_dvd_of_le hCle)
  have hKpow : IsPGroup 2 K := P.isPGroup'.to_le P.normalCore_le
  obtain ⟨L, hLn, _, hpL, hLd⟩ := exists_normal_odd_subgroup_of_dvd_card_preimage_centralizer
    K W hKW hKpow hi (by decide) hCprime
  exact ⟨L, hLn, prime_or_prime_sq_of_dvd_prime_sq_of_ne_one Nat.prime_five hLd
    (fun h => Nat.prime_five.not_dvd_one (h ▸ hpL))⟩

/-- With binary exponent at most six and odd part twenty-five, there is
a normal subgroup of order five or twenty-five. -/
theorem normal_five_or_twenty_five_of_card_two_pow_mul_twenty_five
    {G : Type} [Group G] [Finite G] {n : ℕ} (hn : n ≤ 6)
    (hG : Nat.card G = 2 ^ n * 25) :
    ∃ L : Subgroup G, L.Normal ∧ (Nat.card L = 5 ∨ Nat.card L = 25) :=
  normal_five_or_twenty_five_of_card_two_pow_mul_twenty_five_le_seven (hn.trans (by decide)) hG

/-- Each group of order 1600 has a normal subgroup of order five or twenty-five. -/
theorem order1600_normal_five_or_twenty_five {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 1600) :
    ∃ L : Subgroup G, L.Normal ∧ (Nat.card L = 5 ∨ Nat.card L = 25) :=
  normal_five_or_twenty_five_of_card_two_pow_mul_twenty_five (n := 6) le_rfl hG

/-- Each group of order 3200 has a normal subgroup of order five or twenty-five. -/
theorem order3200_normal_five_or_twenty_five {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 3200) :
    ∃ L : Subgroup G, L.Normal ∧ (Nat.card L = 5 ∨ Nat.card L = 25) :=
  normal_five_or_twenty_five_of_card_two_pow_mul_twenty_five_le_seven (n := 7) le_rfl hG

end Erdos1160

/-- info: 'Erdos1160.order1600_normal_five_or_twenty_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1600_normal_five_or_twenty_five
