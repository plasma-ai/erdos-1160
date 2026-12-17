module

public import Erdos1160.Classes
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Exact-order census of alternating simple groups
-/

@[expose] public section

namespace Erdos1160

/-- The group is an alternating group of degree at least five. -/
def IsAlternatingSimpleType (G : FiniteGrp.{0}) : Prop :=
  ∃ d : ℕ, 5 ≤ d ∧ Nonempty (G ≃* alternatingGroup (Fin d))

/-- Multiplying the order of the alternating group by two recovers the
factorial of its degree. -/
private theorem two_mul_card_alternating_fin {d : ℕ} (hd : 5 ≤ d) :
    2 * Nat.card (alternatingGroup (Fin d)) = d.factorial := by
  let : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr (by omega)
  simpa only [Nat.card_perm, Nat.card_fin] using
    (two_mul_nat_card_alternatingGroup (α := Fin d))

theorem isSimpleGroup_of_alternating_simple_type {G : FiniteGrp.{0}}
    (h : IsAlternatingSimpleType G) : IsSimpleGroup G := by
  obtain ⟨d, hd, ⟨e⟩⟩ := h
  let : IsSimpleGroup (alternatingGroup (Fin d)) :=
    alternatingGroup.isSimpleGroup (by simpa using hd)
  exact e.isSimpleGroup

theorem not_isMulCommutative_of_alternating_simple_type {G : FiniteGrp.{0}}
    (h : IsAlternatingSimpleType G) : ¬ IsMulCommutative G := by
  obtain ⟨d, hd, ⟨e⟩⟩ := h
  intro hcomm
  have hA : IsMulCommutative (alternatingGroup (Fin d)) := by
    apply isMulCommutative_iff.mpr
    intro a b
    obtain ⟨x, rfl⟩ := e.surjective a
    obtain ⟨y, rfl⟩ := e.surjective b
    simpa only [map_mul] using congrArg e (isMulCommutative_iff.mp hcomm x y)
  have hsmall := alternatingGroup.isMulCommutative_iff_card_le_three.mp hA
  rw [Nat.card_fin] at hsmall
  omega

theorem card_ge_sixty_of_alternating_simple_type {G : FiniteGrp.{0}}
    (h : IsAlternatingSimpleType G) : 60 ≤ Nat.card G := by
  obtain ⟨d, hd, ⟨e⟩⟩ := h
  have hc := two_mul_card_alternating_fin hd
  rw [← Nat.card_congr e.toEquiv] at hc
  have hf := Nat.factorial_le hd
  change 120 ≤ d.factorial at hf
  omega

/-- An order admits at most one alternating simple isomorphism type. -/
theorem gWith_alternating_simple_type_le_one (s : ℕ) :
    gWith IsAlternatingSimpleType s ≤ 1 := by
  apply (Set.ncard_le_one_iff (classesWith_finite _ s)).mpr
  rintro _ _ ⟨G, ⟨hG, d, hd, ⟨eG⟩⟩, rfl⟩ ⟨H, ⟨hH, k, hk, ⟨eH⟩⟩, rfl⟩
  have hcard : Nat.card (alternatingGroup (Fin d)) = Nat.card (alternatingGroup (Fin k)) :=
    (Nat.card_congr eG.toEquiv).symm.trans (hG.trans (hH.symm.trans (Nat.card_congr eH.toEquiv)))
  have hfac := (two_mul_card_alternating_fin hd).symm.trans
    ((congrArg (2 * ·) hcard).trans (two_mul_card_alternating_fin hk))
  obtain rfl := (Nat.factorial_inj (by omega : 1 < d)).mp hfac
  exact (cls_eq_iff G H).mpr ⟨eG.trans eH.symm⟩

end Erdos1160

/-- info: 'Erdos1160.gWith_alternating_simple_type_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_alternating_simple_type_le_one
