module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Automorphism bounds for three groups of order eight

A cyclic automorphism is determined by a unit. For the other two groups,
the images of a generator of order four and a generator of order two
satisfy a finite list of possibilities.
-/

@[expose] public section

namespace Erdos1160

/-- The cyclic group of order eight has four automorphisms. -/
theorem card_mulAut_cyclic_eight : Nat.card (MulAut (Multiplicative (ZMod 8))) = 4 := by
  let : Finite (Multiplicative (ZMod 8)) := inferInstanceAs (Finite (ZMod 8))
  rw [IsCyclic.card_mulAut, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  decide +kernel

/-- The automorphism count of the cyclic group of order eight is at most four. -/
theorem card_mulAut_cyclic_eight_le : Nat.card (MulAut (Multiplicative (ZMod 8))) ≤ 4 :=
  card_mulAut_cyclic_eight.le

private abbrev FourTwo := Multiplicative (ZMod 4 × ZMod 2)

local instance fourTwoFintype : Fintype (Multiplicative (ZMod 4 × ZMod 2)) :=
  inferInstanceAs (Fintype (ZMod 4 × ZMod 2))

local instance fourTwoDecidableEq : DecidableEq (Multiplicative (ZMod 4 × ZMod 2)) :=
  inferInstanceAs (DecidableEq (ZMod 4 × ZMod 2))

private abbrev GeneratorPairs (G : Type) [Group G] :=
  {xy : G × G // xy.1 ^ 2 ≠ 1 ∧ xy.2 ^ 2 = 1 ∧ xy.2 ≠ 1 ∧ xy.2 ≠ xy.1 ^ 2}

private theorem card_mulAut_le_generator_pairs {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (a b : G) (hab : a ^ 2 ≠ 1 ∧ b ^ 2 = 1 ∧ b ≠ 1 ∧ b ≠ a ^ 2)
    (hgen : ∀ g : G, ∃ i : Fin 4, g = a ^ (i : ℕ) ∨ g = b * a ^ (i : ℕ)) :
    Nat.card (MulAut G) ≤ Fintype.card (GeneratorPairs G) := by
  let encode (f : MulAut G) : GeneratorPairs G :=
    ⟨(f a, f b), by
      obtain ⟨ha, hb, hb', hba⟩ := hab
      exact ⟨fun h => ha (f.injective ((map_pow f a 2).trans (h.trans f.map_one.symm))),
        (map_pow f b 2).symm.trans ((congrArg f hb).trans f.map_one),
        fun h => hb' (f.injective (h.trans f.map_one.symm)),
        fun h => hba (f.injective (h.trans (map_pow f a 2).symm))⟩⟩
  rw [← Nat.card_eq_fintype_card]
  apply Nat.card_le_card_of_injective encode
  intro f h he
  have hea : f a = h a := congrArg (fun xy : GeneratorPairs G => xy.val.1) he
  have heb : f b = h b := congrArg (fun xy : GeneratorPairs G => xy.val.2) he
  apply MulEquiv.ext
  intro g
  obtain ⟨i, hg | hg⟩ := hgen g <;> rw [hg] <;> simp only [map_mul, map_pow, hea, heb]

private theorem generator_pairs_card_le_mulAut {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (a b : G) (f : GeneratorPairs G → G → G)
    (hf : ∀ p, Function.Bijective (f p) ∧ (∀ x y, f p (x * y) = f p x * f p y) ∧
      f p a = p.val.1 ∧ f p b = p.val.2) :
    Fintype.card (GeneratorPairs G) ≤ Nat.card (MulAut G) := by
  let encode (p : GeneratorPairs G) : MulAut G :=
    { Equiv.ofBijective (f p) (hf p).1 with map_mul' := (hf p).2.1 }
  rw [← Nat.card_eq_fintype_card]
  apply Nat.card_le_card_of_injective encode
  intro x y h
  apply Subtype.ext
  apply Prod.ext
  · exact (hf x).2.2.1.symm.trans
      ((congrArg (fun e : MulAut G => e a) h).trans (hf y).2.2.1)
  · exact (hf x).2.2.2.symm.trans
      ((congrArg (fun e : MulAut G => e b) h).trans (hf y).2.2.2)

private def fourTwoRot : FourTwo := Multiplicative.ofAdd (1, 0)
private def fourTwoOther : FourTwo := Multiplicative.ofAdd (0, 1)

private def fourTwoMap (p : GeneratorPairs FourTwo) (g : FourTwo) : FourTwo :=
  p.val.2 ^ g.toAdd.2.val * p.val.1 ^ g.toAdd.1.val

/-- The product of cyclic groups of orders four and two has eight automorphisms. -/
theorem card_mulAut_cyclic_four_times_two :
    Nat.card (MulAut (Multiplicative (ZMod 4 × ZMod 2))) = 8 := by
  have hcard : Fintype.card (GeneratorPairs FourTwo) = 8 := by decide +kernel
  apply le_antisymm
  · exact (card_mulAut_le_generator_pairs fourTwoRot fourTwoOther (by decide +kernel)
      (by decide +kernel)).trans hcard.le
  · exact hcard.symm.le.trans
      (generator_pairs_card_le_mulAut fourTwoRot fourTwoOther fourTwoMap (by decide +kernel))

/-- The automorphism count of the product of cyclic groups of orders four and two is at most eight. -/
theorem card_mulAut_cyclic_four_times_two_le :
    Nat.card (MulAut (Multiplicative (ZMod 4 × ZMod 2))) ≤ 8 :=
  card_mulAut_cyclic_four_times_two.le

private def dihedralRot : DihedralGroup 4 := DihedralGroup.r 1
private def dihedralOther : DihedralGroup 4 := DihedralGroup.sr 0

private def dihedralMap (p : GeneratorPairs (DihedralGroup 4)) : DihedralGroup 4 → DihedralGroup 4
  | .r i => p.val.1 ^ i.val
  | .sr i => p.val.2 * p.val.1 ^ i.val

/-- The dihedral group of order eight has eight automorphisms. -/
theorem card_mulAut_dihedral_four : Nat.card (MulAut (DihedralGroup 4)) = 8 := by
  have hcard : Fintype.card (GeneratorPairs (DihedralGroup 4)) = 8 := by decide +kernel
  apply le_antisymm
  · exact (card_mulAut_le_generator_pairs dihedralRot dihedralOther (by decide +kernel)
      (by decide +kernel)).trans hcard.le
  · exact hcard.symm.le.trans
      (generator_pairs_card_le_mulAut dihedralRot dihedralOther dihedralMap (by decide +kernel))

/-- The automorphism count of the dihedral group of order eight is at most eight. -/
theorem card_mulAut_dihedral_four_le : Nat.card (MulAut (DihedralGroup 4)) ≤ 8 :=
  card_mulAut_dihedral_four.le

/-- The cyclic group of order eight has no automorphism of order three. -/
theorem three_not_dvd_card_mulAut_cyclic_eight :
    ¬ 3 ∣ Nat.card (MulAut (Multiplicative (ZMod 8))) := by
  rw [card_mulAut_cyclic_eight]
  decide

/-- The product of cyclic groups of orders four and two has no automorphism of order three. -/
theorem three_not_dvd_card_mulAut_cyclic_four_times_two :
    ¬ 3 ∣ Nat.card (MulAut (Multiplicative (ZMod 4 × ZMod 2))) := by
  rw [card_mulAut_cyclic_four_times_two]
  decide

/-- The dihedral group of order eight has no automorphism of order three. -/
theorem three_not_dvd_card_mulAut_dihedral_four :
    ¬ 3 ∣ Nat.card (MulAut (DihedralGroup 4)) := by
  rw [card_mulAut_dihedral_four]
  decide

/-- The center of the dihedral group of order eight has at most two elements. -/
theorem card_center_dihedral_four_le : Nat.card (Subgroup.center (DihedralGroup 4)) ≤ 2 := by
  rw [DihedralGroup.center_eq_closure_of_even_ne_two (by decide : Even 4) (by decide : 4 ≠ 2),
    Nat.card_zpowers]
  exact Nat.le_of_dvd (by decide : 0 < 2) (orderOf_dvd_iff_pow_eq_one.2 (by decide +kernel))

/-- info: 'Erdos1160.card_mulAut_cyclic_eight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_mulAut_cyclic_eight_le

/-- info: 'Erdos1160.card_mulAut_cyclic_four_times_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_mulAut_cyclic_four_times_two_le

/-- info: 'Erdos1160.card_mulAut_dihedral_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_mulAut_dihedral_four_le

/-- info: 'Erdos1160.card_center_dihedral_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_center_dihedral_four_le

end Erdos1160
