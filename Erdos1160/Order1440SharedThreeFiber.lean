module

public import Erdos1160.PrimeSubgroupCount

/-!
# Order-three lines in a group of order nine
-/

@[expose] public section

namespace Erdos1160

/-- An injective family of order-three subgroups in a group of order nine
has at most four members. -/
theorem card_order_three_family_le_four {G I : Type*} [Group G] [Finite G] [Finite I]
    (hG : Nat.card G = 9) (B : I → Subgroup G) (hB : ∀ i, Nat.card (B i) = 3)
    (hBi : Function.Injective B) : Nat.card I ≤ 4 := by
  let : Finite (Subgroup G) := Finite.of_injective (fun H : Subgroup G => (H : Set G))
    SetLike.coe_injective
  let f (i : I) : {H : Subgroup G // Nat.card H = 3} := ⟨B i, hB i⟩
  have hf : Function.Injective f := fun _ _ h => hBi (congrArg Subtype.val h)
  have hle := Nat.card_le_card_of_injective f hf
  have hcard := three_subgroups_card_bound (G := G)
  rw [hG] at hcard
  omega

end Erdos1160
