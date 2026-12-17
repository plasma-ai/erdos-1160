module

public import Erdos1160.DihedralBinaryKernelCount
public import Erdos1160.DihedralThreeLifts
public import Erdos1160.OddPartThreeSplitCount
public import Erdos1160.ThreePointDihedral

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- The classes with nonnormal Sylow two-subgroups are counted by dihedral
extensions with a kernel of order `2^(a-1)` and normalized lifts. -/
theorem odd_part_three_nonnormal_classes_le (a A : ℕ) (ha : 0 < a)
    (hA : ∀ N : FiniteGrp.{0}, Nat.card N = 2 ^ (a - 1) → Nat.card (MulAut N) ≤ A) :
    gWith (fun G => ¬ HasNormalSylowTwo G) (3 * 2 ^ a) ≤
      g (2 ^ (a - 1)) * (A ^ 2 * 2 ^ (a - 1)) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let Q (G : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ (a - 1) ∧
    ∃ S : GroupExtension N G (DihedralGroup 3), Nonempty S.DihedralLifts
  have hcov : gWith (fun G => ¬ HasNormalSylowTwo G) (3 * 2 ^ a) ≤ gWith Q (3 * 2 ^ a) := by
    apply Set.ncard_le_ncard _ (classesWith_finite _ _)
    apply Set.image_mono
    rintro G ⟨hG, hn⟩
    let P : Sylow 2 G := Classical.choice inferInstance
    obtain ⟨_, hcore, ⟨e⟩⟩ := odd_part_three_quotient_of_nonnormal_sylow_two P hG
      (fun h => hn ⟨P, h⟩)
    obtain ⟨e'⟩ := threePointPermMulEquivDihedral
    let N := (P : Subgroup G).normalCore
    let S := extensionOfQuotient N (e.trans e')
    obtain ⟨r, s, hr, hs, hr3, hsr⟩ :=
      odd_part_three_dihedral_lifts S.rightHom S.rightHom_surjective hG
    exact ⟨hG, FiniteGrp.of N, hcore, S, ⟨⟨r, s, hr, hs, hr3, hsr⟩⟩⟩
  have hpow : 2 ^ a = 2 ^ (a - 1) * 2 := by
    rw [← pow_succ, show a - 1 + 1 = a by omega]
  have hn : 3 * 2 ^ a = 2 ^ (a - 1) * 6 := by rw [hpow]; omega
  exact hcov.trans (hn ▸ gWith_dihedralLifts_of_kernelOrder_le (2 ^ (a - 1)) A hA)

/-- The normal and nonnormal Sylow two branches give a bound for the full
odd-part-three count from two automorphism estimates. -/
theorem odd_part_three_classes_le_of_automorphism_bounds (a A B : ℕ) (ha : 0 < a)
    (hA : ∀ N : FiniteGrp.{0}, Nat.card N = 2 ^ (a - 1) → Nat.card (MulAut N) ≤ A)
    (hB : ∀ P : FiniteGrp.{0}, Nat.card P = 2 ^ a → Nat.card {e : MulAut P // e ^ 3 = 1} ≤ B) :
    g (3 * 2 ^ a) ≤ B * g (2 ^ a) + g (2 ^ (a - 1)) * (A ^ 2 * 2 ^ (a - 1)) := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hsplit := g_eq_gWith_add_gWith HasNormalSylowTwo (fun G H ⟨e⟩ ⟨P, hP⟩ =>
    ⟨P.mapSurjective e.surjective, hP.map e.toMonoidHom e.surjective⟩) (3 * 2 ^ a)
  rw [hsplit]
  exact Nat.add_le_add (normal_sylow_two_three_classes_le a B hB)
    (odd_part_three_nonnormal_classes_le a A ha hA)

/-- A bound for the full odd-part-three count relative to the counts at the two
adjacent powers of two, with no automorphism hypotheses. -/
theorem odd_part_three_classes_le (a : ℕ) (ha : 0 < a) :
    g (3 * 2 ^ a) ≤ 2 ^ (a * a) * g (2 ^ a) +
      g (2 ^ (a - 1)) * 2 ^ ((a - 1) * (2 * (a - 1) + 1)) := by
  let k := a - 1
  have hA (N : FiniteGrp.{0}) (hN : Nat.card N = 2 ^ (a - 1)) :
      Nat.card (MulAut N) ≤ (2 ^ k) ^ k := card_mulAut_le_of_card_two_pow N hN
  have hB (P : FiniteGrp.{0}) (hP : Nat.card P = 2 ^ a) :
      Nat.card {e : MulAut P // e ^ 3 = 1} ≤ (2 ^ a) ^ a := by
    let : Finite (MulAut P) := Finite.of_injective (fun e : MulAut P => (e : P → P))
      DFunLike.coe_injective
    exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
      (card_mulAut_le_of_card_two_pow P hP)
  have h := odd_part_three_classes_le_of_automorphism_bounds a ((2 ^ k) ^ k) ((2 ^ a) ^ a)
    ha hA hB
  have hbudget : (((2 : ℕ) ^ k) ^ k) ^ 2 * 2 ^ k = 2 ^ (k * (2 * k + 1)) := calc
    _ = (2 ^ (k * k)) ^ 2 * 2 ^ k := by simp only [pow_mul]
    _ = 2 ^ (k * k * 2 + k) := by rw [← pow_mul, ← pow_add]
    _ = _ := by congr 1; ring
  rw [← pow_mul, hbudget] at h
  exact h

end Erdos1160

/-- info: 'Erdos1160.odd_part_three_classes_le_of_automorphism_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.odd_part_three_classes_le_of_automorphism_bounds

/-- info: 'Erdos1160.odd_part_three_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.odd_part_three_classes_le
