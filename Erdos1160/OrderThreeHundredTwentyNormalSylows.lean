module

public import Erdos1160.BinaryFrattiniOddActions
public import Erdos1160.OrderSixtyFourCount

import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.NormalPrime
import Mathlib.Tactic.IntervalCases

/-!
# Groups of order 320 with a normal Sylow subgroup

The action of an order-five complement has at most two representatives
for each binary kernel of order 64.
-/

@[expose] public section

namespace Erdos1160

private theorem five_sq_not_dvd_card_mulAut_order_sixty_four
    {P : Type*} [Group P] [Finite P] (hP : Nat.card P = 64) :
    ¬ 5 ^ 2 ∣ Nat.card (MulAut P) := by
  intro h
  have hdiv := odd_prime_pow_dvd_glCard_of_dvd_mulAut (IsPGroup.of_card (n := 6) hP)
    Nat.prime_five (by decide) h
  have hrank := rank_le_of_card_two_pow P (a := 6) hP
  generalize hr : Group.rank P = d at hdiv hrank
  interval_cases d <;> exact (by decide +kernel : ¬ _ ∣ _) hdiv

private theorem normal_sylow_two_three_hundred_twenty_le :
    gWith HasNormalSylowTwo 320 ≤ 2 * g 64 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  apply normal_sylow_two_prime_classes_le_of_representatives 5 6 2 (by decide)
  intro P hP
  let C := Multiplicative (ZMod 5)
  have hC : Nat.card C = 5 := by simp [C]
  obtain ⟨ψ, hψ⟩ := exists_prime_action_representatives hC
    (five_sq_not_dvd_card_mulAut_order_sixty_four hP)
  exact ⟨Bool, inferInstance, (fun b => if b then ψ else 1), by
    rw [Nat.card_eq_fintype_card, Fintype.card_bool], hψ⟩

/-- Groups of order 320 with a normal Sylow subgroup contribute at most
70,488 isomorphism classes. -/
theorem gWith_order_three_hundred_twenty_normal_sylows_le :
    gWith (fun G => HasNormalPrime 5 G ∨ HasNormalSylowTwo G) 320 ≤ 70488 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hcover : classesWith (fun G => HasNormalPrime 5 G ∨ HasNormalSylowTwo G) 320 ⊆
      classesWith (HasNormalPrime 5) 320 ∪ classesWith HasNormalSylowTwo 320 := by
    rintro c ⟨G, ⟨hG, h | h⟩, rfl⟩
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  have h5 : gWith (HasNormalPrime 5) 320 ≤ 64 * g 64 :=
    normal_prime_classes_le 5 64 (by decide)
  have h2 := normal_sylow_two_three_hundred_twenty_le
  have hcap := g_sixty_four_le_1068
  calc
    _ ≤ (classesWith (HasNormalPrime 5) 320 ∪ classesWith HasNormalSylowTwo 320).ncard :=
      Set.ncard_le_ncard hcover ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ gWith (HasNormalPrime 5) 320 + gWith HasNormalSylowTwo 320 := Set.ncard_union_le _ _
    _ ≤ 64 * g 64 + 2 * g 64 := Nat.add_le_add h5 h2
    _ ≤ 70488 := by omega

/-- info: 'Erdos1160.gWith_order_three_hundred_twenty_normal_sylows_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gWith_order_three_hundred_twenty_normal_sylows_le

end Erdos1160
