module

public import Erdos1160.FifteenCoreQuotient
public import Erdos1160.FifteenRadicalFree
public import Erdos1160.GroupExtensionKernelCount

/-!
# Extension counts at odd part fifteen

An isomorphism from the Sylow 2 core quotient to either five-point group
gives the corresponding fixed-order kernel extension. The two resulting
counts cover the nonsolvable part.
-/

@[expose] public section

open Equiv

namespace Erdos1160

local instance fifteenExtensionPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local notation "A5" => alternatingGroup (Fin 5)
local notation "S5" => Perm (Fin 5)

/-- The Sylow 2 core quotient of a nonsolvable group of odd part fifteen
is alternating or symmetric on five points. -/
theorem nonsolvable_sylow_core_mulEquiv_alternating_or_symmetric_five
    {G : Type*} [Group G] [Finite G] {a : ℕ} (P : Sylow 2 G)
    (hG : Nat.card G = 2 ^ a * 15) (hn : ¬ Group.IsSolvable G) :
    Nonempty ((G ⧸ P.normalCore) ≃* A5) ∨ Nonempty ((G ⧸ P.normalCore) ≃* S5) := by
  obtain ⟨hn', hrad, b, _, _, hb⟩ := nonsolvable_sylow_core_structure_at_odd_part_fifteen P hG hn
  exact nonempty_mulEquiv_alternating_or_symmetric_five_of_card_two_pow_mul_fifteen
    hb hn' hrad

private theorem extensionOfKernelOrder_of_fifteen_core_equiv {E : FiniteGrp.{0}} {Q : Type}
    [Group Q] {a d : ℕ} (P : Sylow 2 E) (hE : Nat.card E = 2 ^ a * 15)
    (hQ : Nat.card Q = 2 ^ d * 15) (e : (E ⧸ P.normalCore) ≃* Q) :
    ExtensionOfKernelOrder (2 ^ (a - d)) Q E := by
  obtain ⟨b, hb⟩ := (P.isPGroup'.to_le P.normalCore_le).exists_card_eq
  have hmul := P.normalCore.card_mul_index
  rw [hb, P.normalCore.index_eq_card, Nat.card_congr e.toEquiv, hQ, ← mul_assoc, ← pow_add, hE] at hmul
  have ha : b + d = a := Nat.pow_right_injective (by decide : 1 < (2 : ℕ))
    (Nat.eq_of_mul_eq_mul_right (by decide : 0 < 15) hmul)
  have hkernel : Nat.card P.normalCore = 2 ^ (a - d) := by
    rw [hb, ← ha, Nat.add_sub_cancel]
  simpa only [hkernel] using extensionOfKernelOrder_of_quotient P.normalCore e

/-- Each nonsolvable group of order `2 ^ a * 15` is an extension of
one of the two five-point quotients by a kernel of the required order. -/
theorem nonsolvable_extensionOfKernelOrder_two_pow_mul_fifteen {E : FiniteGrp.{0}}
    {a : ℕ} (hE : Nat.card E = 2 ^ a * 15) (hn : ¬ Group.IsSolvable E) :
    ExtensionOfKernelOrder (2 ^ (a - 2)) A5 E ∨ ExtensionOfKernelOrder (2 ^ (a - 3)) S5 E := by
  let P : Sylow 2 E := default
  rcases nonsolvable_sylow_core_mulEquiv_alternating_or_symmetric_five P hE hn with h | h
  · obtain ⟨e⟩ := h
    exact Or.inl (extensionOfKernelOrder_of_fifteen_core_equiv P hE
      (by rw [nat_card_alternatingGroup, Nat.card_fin]; decide) e)
  · obtain ⟨e⟩ := h
    exact Or.inr (extensionOfKernelOrder_of_fifteen_core_equiv P hE
      (by rw [Nat.card_perm, Nat.card_fin]; decide) e)

/-- The two five-point extension counts bound the nonsolvable count at
odd part fifteen. -/
theorem gWith_nonsolvable_two_pow_mul_fifteen_le_extension_counts (a : ℕ) :
    gWith (fun E => ¬ Group.IsSolvable E) (2 ^ a * 15) ≤
      gWith (ExtensionOfKernelOrder (2 ^ (a - 2)) A5) (2 ^ a * 15) +
        gWith (ExtensionOfKernelOrder (2 ^ (a - 3)) S5) (2 ^ a * 15) := by
  let X := classesWith (fun E => ¬ Group.IsSolvable E) (2 ^ a * 15)
  let Y := classesWith (ExtensionOfKernelOrder (2 ^ (a - 2)) A5) (2 ^ a * 15)
  let Z := classesWith (ExtensionOfKernelOrder (2 ^ (a - 3)) S5) (2 ^ a * 15)
  change X.ncard ≤ Y.ncard + Z.ncard
  have hcover : X ⊆ Y ∪ Z := by
    rintro _ ⟨E, ⟨hE, hn⟩, rfl⟩
    rcases nonsolvable_extensionOfKernelOrder_two_pow_mul_fifteen hE hn with h | h
    · exact Or.inl ⟨E, ⟨hE, h⟩, rfl⟩
    · exact Or.inr ⟨E, ⟨hE, h⟩, rfl⟩
  exact (Set.ncard_le_ncard hcover ((classesWith_finite _ _).union (classesWith_finite _ _))).trans
    (Set.ncard_union_le Y Z)

end Erdos1160

/-- info: 'Erdos1160.nonsolvable_sylow_core_mulEquiv_alternating_or_symmetric_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.nonsolvable_sylow_core_mulEquiv_alternating_or_symmetric_five

/-- info: 'Erdos1160.gWith_nonsolvable_two_pow_mul_fifteen_le_extension_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_nonsolvable_two_pow_mul_fifteen_le_extension_counts
