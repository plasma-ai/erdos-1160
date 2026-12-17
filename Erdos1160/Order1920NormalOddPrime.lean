module

public import Erdos1160.NormalPrime
import Erdos1160.OrderSixHundredFortyCount
import Erdos1160.OrderThreeHundredEightyFour

/-!
# Normal odd Sylow subgroups at order 1920

For each odd prime, the subgroup splits off a complement. The remainder
of the count is a bound for the actions on that subgroup per complement.
-/

@[expose] public section

namespace Erdos1160

local instance order1920NormalOddPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance order1920NormalOddPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- At most 125,779,046,400 classes of order 1920 have a normal Sylow three subgroup. -/
theorem gWith_order1920_normal_three_le : gWith HasNormalThree 1920 ≤ 125779046400 :=
  (normal_prime_classes_le 3 640 (by decide)).trans (Nat.mul_le_mul_left 640 g_order640_le)

/-- At most 2,195,109,504 classes of order 1920 have a normal Sylow five subgroup. -/
theorem gWith_order1920_normal_five_le : gWith (HasNormalPrime 5) 1920 ≤ 2195109504 :=
  (normal_prime_classes_le 5 384 (by decide)).trans (Nat.mul_le_mul_left 384 g_three_hundred_eighty_four_le)

/-- The union of the normal odd Sylow families contributes at most 127,974,155,904 classes. -/
theorem gWith_order1920_normal_odd_prime_le :
    gWith (fun G => HasNormalThree G ∨ HasNormalPrime 5 G) 1920 ≤ 127974155904 := by
  let A := classesWith HasNormalThree 1920
  let B := classesWith (HasNormalPrime 5) 1920
  have hcover : classesWith (fun G => HasNormalThree G ∨ HasNormalPrime 5 G) 1920 ⊆ A ∪ B := by
    rintro _ ⟨G, ⟨hG, h | h⟩, rfl⟩
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ _ := Nat.add_le_add gWith_order1920_normal_three_le gWith_order1920_normal_five_le

end Erdos1160

/-- info: 'Erdos1160.gWith_order1920_normal_odd_prime_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1920_normal_odd_prime_le
