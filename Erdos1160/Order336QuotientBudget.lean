module

public import Erdos1160.Order336ExtensionCount
import Erdos1160.OrderOneHundredSixtyEight
import Erdos1160.OrderOneHundredTwelve
import Erdos1160.PointwiseSix

/-!
# Order-336 budget from the faithful Sylow action

Known counts at orders 48, 56, 112 and 168 control the normal Sylow-seven
family and the nontrivial kernels of the action. The remaining contribution
is the family whose action is faithful.
-/

@[expose] public section

namespace Erdos1160

/-- The group has an extension with specified quotient and kernel cardinalities. -/
def HasQuotientOfOrderAndKernelOrder (q k : ℕ) (E : FiniteGrp.{0}) : Prop :=
  ∃ Q : FiniteGrp.{0}, Nat.card Q = q ∧ ExtensionOfKernelOrder k Q E

private theorem gWith_quotient_order_le (k q B : ℕ)
    (hB : ∀ Q : FiniteGrp.{0}, Nat.card Q = q →
      gWith (ExtensionOfKernelOrder k Q) (k * q) ≤ B) :
    gWith (HasQuotientOfOrderAndKernelOrder q k) (k * q) ≤ g q * B := by
  simpa only [HasQuotientOfOrderAndKernelOrder, true_and, and_true, gWith, g] using
    (gWith_extensionOfKernelOrder_by_restricted_quotient_le (fun _ => True)
      k q B (fun Q hQ _ => hB Q hQ))

/-- The normal Sylow-seven family and the nontrivial action kernels contribute
at most 93,744 classes before the faithful action is counted. -/
theorem g_three_hundred_thirty_six_le_of_marked_and_quotient_bounds
    (P : FiniteGrp.{0} → Prop) (B : ℕ)
    (hP : gWith P 336 ≤ B)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 336 →
      HasNormalPrime 7 G ∨ P G ∨ HasQuotientOfOrderAndKernelOrder 168 2 G ∨
        HasQuotientOfOrderAndKernelOrder 112 3 G ∨ HasQuotientOfOrderAndKernelOrder 56 6 G) :
    g 336 ≤ 93744 + B := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let A := classesWith (HasNormalPrime 7) 336
  let X := classesWith P 336
  let D := classesWith (HasQuotientOfOrderAndKernelOrder 168 2) 336
  let E := classesWith (HasQuotientOfOrderAndKernelOrder 112 3) 336
  have hsub : cls '' {G : FiniteGrp.{0} | Nat.card G = 336} ⊆ A ∪ (X ∪ (D ∪ E)) := by
    rintro _ ⟨G, hG, rfl⟩
    rcases hcover G hG with h | h | h | h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨G, ⟨hG, h⟩, rfl⟩))
    · obtain ⟨Q, hQ, he⟩ := h
      obtain ⟨F, hF, _, hf⟩ := extensionOfKernelOrder_six_factors hQ hG he
      exact Or.inr (Or.inr (Or.inr ⟨G, ⟨hG, F, hF, hf⟩, rfl⟩))
  have hA : A.ncard ≤ 3024 := (normal_prime_classes_le 7 48 (by decide)).trans
    (Nat.mul_le_mul_left _ g_forty_eight_le_sixty_three)
  have hD : D.ncard ≤ 89600 :=
    (gWith_quotient_order_le 2 168 64 (fun Q hQ => by
      have hQ' : Nat.card Q = 8 * 21 := hQ
      simpa only [hQ] using gWith_extensionOfKernelOrder_two_le_sixty_four (by decide : Odd 21) hQ')).trans
      (Nat.mul_le_mul_right _ g_one_hundred_sixty_eight_le_1400)
  have hE : E.ncard ≤ 1120 :=
    (gWith_quotient_order_le 3 112 16 gWith_order336_kernel_three_le_sixteen).trans
      (Nat.mul_le_mul_right _ g_one_hundred_twelve_le_seventy)
  have hfin : (A ∪ (X ∪ (D ∪ E))).Finite :=
    (classesWith_finite _ _).union ((classesWith_finite _ _).union
      ((classesWith_finite _ _).union (classesWith_finite _ _)))
  have hfirst : g 336 ≤ (A ∪ (X ∪ (D ∪ E))).ncard :=
    Set.ncard_le_ncard hsub hfin
  have hs₁ := Set.ncard_union_le A (X ∪ (D ∪ E))
  have hs₂ := Set.ncard_union_le X (D ∪ E)
  have hs₃ := Set.ncard_union_le D E
  change X.ncard ≤ B at hP
  omega

/-- The same cover gives the original upper bound for the nonfaithful families. -/
theorem g_three_hundred_thirty_six_le_of_faithful_bound (P : FiniteGrp.{0} → Prop) (B : ℕ)
    (hP : gWith P 336 ≤ B)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 336 →
      HasNormalPrime 7 G ∨ P G ∨ HasQuotientOfOrderAndKernelOrder 168 2 G ∨
        HasQuotientOfOrderAndKernelOrder 112 3 G ∨ HasQuotientOfOrderAndKernelOrder 56 6 G) :
    g 336 ≤ 411024 + B :=
  (g_three_hundred_thirty_six_le_of_marked_and_quotient_bounds P B hP hcover).trans
    (Nat.add_le_add_right (by decide : 93744 ≤ 411024) B)

end Erdos1160

/--
info: 'Erdos1160.g_three_hundred_thirty_six_le_of_faithful_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_three_hundred_thirty_six_le_of_faithful_bound
