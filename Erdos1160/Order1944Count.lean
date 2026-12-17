module

public import Erdos1160.Order1944AlternatingCount
public import Erdos1160.Order1944NormalThree
public import Erdos1160.Order1944SymmetricFour
import Erdos1160.SylowCore

/-!
# Counting groups of order 1944
-/

@[expose] public section

namespace Erdos1160

/-- At most 27,502,538,831,720 isomorphism classes have order 1944. -/
theorem g_order1944_le : g 1944 ≤ 27502538831720 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let A := HasNormalSubgroupWith (fun _ => True) 243
  let B := ExtensionOfKernelOrder 81 (Equiv.Perm (Fin 4))
  let C := fun E => ∃ Q : FiniteGrp.{0}, Nat.card Q = 24 ∧ HasOrder1944AlternatingQuotient Q ∧
    ExtensionOfKernelOrder 81 Q E
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 1944} ⊆
      (classesWith A 1944 ∪ classesWith B 1944) ∪ classesWith C 1944 := by
    rintro _ ⟨G, hG, rfl⟩
    let P : Sylow 3 G := default
    by_cases hP : P.toSubgroup.Normal
    · have hPcard : Nat.card P = 243 :=
        (sylow_card_index_of_card_eq_prime_pow_mul P (a := 5) (k := 8) hG (by decide)).1
      exact Or.inl (Or.inl ⟨G, ⟨hG, P.toSubgroup, hP, trivial, hPcard⟩, rfl⟩)
    · rcases order1944_of_nonnormal_three hG P hP with h | h
      · obtain ⟨f, hf, hK⟩ := h
        have hB := extensionOfKernelOrder_of_quotient (E := G) f.ker
          (QuotientGroup.quotientKerEquivOfSurjective f hf)
        rw [hK] at hB
        exact Or.inl (Or.inr ⟨G, ⟨hG, hB⟩, rfl⟩)
      · obtain ⟨N, hN, hNcard, hQ, hP2, π, hπ, hπK, hπcenter⟩ := h
        let : N.Normal := hN
        let Q := FiniteGrp.of (G ⧸ N)
        have hC := extensionOfKernelOrder_of_quotient (E := G) N (MulEquiv.refl Q)
        rw [hNcard] at hC
        exact Or.inr ⟨G, ⟨hG, Q, hQ, ⟨hP2, π, hπ, hπK, hπcenter⟩, hC⟩, rfl⟩
  calc
    g 1944 ≤ ((classesWith A 1944 ∪ classesWith B 1944) ∪ classesWith C 1944).ncard :=
      Set.ncard_le_ncard hcover
        (((classesWith_finite _ _).union (classesWith_finite _ _)).union (classesWith_finite _ _))
    _ ≤ gWith A 1944 + gWith B 1944 + gWith C 1944 :=
      (Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
    _ ≤ 27502538831720 := Nat.add_le_add
      (Nat.add_le_add gWith_order1944_normal_three_le gWith_order1944_symmetric_four_le)
      gWith_order1944_alternating_le

end Erdos1160

/-- info: 'Erdos1160.g_order1944_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order1944_le
