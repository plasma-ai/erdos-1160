module

public import Erdos1160.Order972CentralExtensionCount
public import Erdos1160.Order972CentralQuotient
public import Erdos1160.Order972ElementaryKernel
public import Erdos1160.Order972NormalSylowCounts
public import Erdos1160.Order972Sylow

/-!
# Groups of order 972
-/

@[expose] public section

namespace Erdos1160

/-- There are at most 741,329,133 isomorphism classes of groups of order 972. -/
theorem g_order972_le : g 972 ≤ 741329133 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let A := classesWith (fun G : FiniteGrp.{0} => ∃ K : Subgroup G, K.Normal ∧ Nat.card K = 243) 972
  let B := classesWith (fun G : FiniteGrp.{0} => ∃ K : Subgroup G, K.Normal ∧ Nat.card K = 4 ∧
    Nonempty (K ≃* Multiplicative (ZMod 2 × ZMod 2))) 972
  let C := classesWith (fun G => Nonempty (GroupExtension (Multiplicative (Fin 4 → ZMod 3)) G
    (alternatingGroup (Fin 4)))) 972
  let D := classesWith (fun G => ∃ Q : FiniteGrp.{0}, Nat.card Q = 324 ∧
    HasSplitPresentation (FiniteGrp.of (Multiplicative (Fin 3 → ZMod 3)))
      (FiniteGrp.of (alternatingGroup (Fin 4))) Q ∧ ExtensionOfKernelOrder 3 Q G) 972
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 972} ⊆ ((A ∪ B) ∪ C) ∪ D := by
    rintro _ ⟨G, hG, rfl⟩
    let P : Sylow 3 G := default
    have hP : Nat.card P = 243 :=
      (sylow_card_index_of_card_eq_prime_pow_mul P (a := 5) (k := 4) hG (by decide)).1
    by_cases hPn : (P : Subgroup G).Normal
    · exact Or.inl (Or.inl (Or.inl ⟨G, ⟨hG, P, hPn, hP⟩, rfl⟩))
    obtain ⟨f, hf, hK⟩ := order972_of_nonnormal_three hG P hPn
    rcases order972_alternating_quotient_cases hG f hf hK with h | h | ⟨N, hNn, hN, _, hQ, hS⟩
    · exact Or.inl (Or.inl (Or.inr ⟨G, ⟨hG, h⟩, rfl⟩))
    · obtain ⟨e⟩ := h
      let S := extensionOfQuotient f.ker (QuotientGroup.quotientKerEquivOfSurjective f hf)
      exact Or.inl (Or.inr ⟨G, ⟨hG, ⟨changeKernel e.symm S⟩⟩, rfl⟩)
    · let : N.Normal := hNn
      have hExt := extensionOfKernelOrder_of_quotient N (MulEquiv.refl (G ⧸ N))
      rw [hN] at hExt
      exact Or.inr ⟨G, ⟨hG, FiniteGrp.of (G ⧸ N), hQ, hS, hExt⟩, rfl⟩
  calc
    _ ≤ (((A ∪ B) ∪ C) ∪ D).ncard := Set.ncard_le_ncard hcover
      ((((classesWith_finite _ _).union (classesWith_finite _ _)).union (classesWith_finite _ _)).union
        (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard + C.ncard + D.ncard := (Set.ncard_union_le _ _).trans
      (Nat.add_le_add_right ((Set.ncard_union_le _ _).trans
        (Nat.add_le_add_right (Set.ncard_union_le _ _) _)) _)
    _ ≤ 741329133 := Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add gWith_order972_normal_three_le gWith_order972_normal_klein_le)
        gWith_order972_elementary_kernel_le) gWith_order972_central_split_quotient_le

end Erdos1160

/-- info: 'Erdos1160.g_order972_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order972_le
