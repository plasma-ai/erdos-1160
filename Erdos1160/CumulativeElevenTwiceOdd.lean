module

public import Erdos1160.CoprimeSylowAutomorphismProduct
public import Erdos1160.SplitActionCount
import all Erdos1160.TwiceOddOrderCount
import Erdos1160.CumulativeTenPrimeTransfer
import Erdos1160.CumulativeTenPrimePowerSplit

/-!
# Four counts at twice an odd order

Transfer gives the normal odd complement. An action of the cyclic
group of order two is determined by a single Sylow automorphism.
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

/-- A product of linear group bounds controls the number of split
extensions per odd complement. -/
theorem g_two_mul_odd_le_of_linear_caps {k B : ℕ}
    (hk : ¬ 2 ∣ k) (hB : 0 < B)
    (hcap : (∏ q ∈ k.primeFactors, sylowLinearBound 2 q (k.factorization q)) ≤ B) :
    g (2 * k) ≤ g k * B := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let C := FiniteGrp.of (Multiplicative (ZMod 2))
  have hC : Nat.card C = 2 := by
    change Nat.card (Multiplicative (ZMod 2)) = 2
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let X := classesWith
    (fun G => ∃ N : FiniteGrp.{0}, Nat.card N = k ∧ HasSplitPresentation N C G) (2 * k)
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 2 * k} ⊆ X := by
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨T, hT, φ, ⟨e⟩⟩ := twice_odd_split hk hG
    exact ⟨G, ⟨hG, FiniteGrp.of T, hT, φ, ⟨e⟩⟩, rfl⟩
  have hbound : X.ncard ≤ g k * B := by
    apply gWith_split_le_of_fixed_complement_bound
    intro N hN
    let S : Sylow 2 (MulAut N) := default
    have hS : Nat.card S ≤ B :=
      (card_sylow_mulAut_le_prod_linear_of_not_dvd_card (hN.symm ▸ hk) S).trans (hN.symm ▸ hcap)
    have hCP : IsPGroup 2 C := IsPGroup.of_card (n := 1) (by simpa only [pow_one] using hC)
    have hRank : Group.rank C ≤ 1 := rank_le_of_card_two_pow C (a := 1) hC
    simpa only [pow_one] using gWith_split_le_of_sylow_aut N C (2 * k) B 1 hCP hRank S hS hB
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans hbound

/-- At most 5737600 isomorphism classes have order 1050. -/
theorem g_one_thousand_fifty_le : g 1050 ≤ 5737600 := by
  have h := g_two_mul_odd_le_of_linear_caps (k := 525) (B := 128)
    (by decide) (by decide) (by decide +kernel)
  exact h.trans (Nat.mul_le_mul_right _ g_five_hundred_twenty_five_le)

/-- At most 276480 isomorphism classes have order 1350. -/
theorem g_thirteen_hundred_fifty_le : g 1350 ≤ 276480 := by
  have h := g_two_mul_odd_le_of_linear_caps (k := 675) (B := 1024)
    (by decide) (by decide) (by decide +kernel)
  exact h.trans (Nat.mul_le_mul_right _ g_six_hundred_seventy_five_le)

/-- At most 6522880 isomorphism classes have order 1470. -/
theorem g_fourteen_hundred_seventy_le : g 1470 ≤ 6522880 := by
  have h := g_two_mul_odd_le_of_linear_caps (k := 735) (B := 256)
    (by decide) (by decide) (by decide +kernel)
  exact h.trans (Nat.mul_le_mul_right _ g_seven_hundred_thirty_five_le)

/-- At most 11197440 isomorphism classes have order 1890. -/
theorem g_eighteen_hundred_ninety_le : g 1890 ≤ 11197440 := by
  have h := g_two_mul_odd_le_of_linear_caps (k := 945) (B := 256)
    (by decide) (by decide) (by decide +kernel)
  exact h.trans (Nat.mul_le_mul_right _ g_nine_hundred_forty_five_le)

/-- These four twice-odd orders contribute at most 23734400 classes. -/
theorem cumulative_eleven_twice_odd_subtotal :
    (∑ n ∈ ({1050, 1350, 1470, 1890} : Finset ℕ), g n) ≤ 23734400 := by
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  exact Nat.add_le_add g_one_thousand_fifty_le
    (Nat.add_le_add g_thirteen_hundred_fifty_le
      (Nat.add_le_add g_fourteen_hundred_seventy_le g_eighteen_hundred_ninety_le))

/-- info: 'Erdos1160.cumulative_eleven_twice_odd_subtotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cumulative_eleven_twice_odd_subtotal

end Erdos1160
