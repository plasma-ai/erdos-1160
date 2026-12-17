module

public import Erdos1160.HigmanJacobiRank

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum

/-!
# Additional Jacobi equations for an inactive row
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private abbrev OtherTailIndex {d : ℕ} (i : Fin d) := {l : Fin d // 2 ≤ l.val ∧ l ≠ i}

private theorem card_otherTailIndex {d : ℕ} (i : Fin d) (hi : 2 ≤ i.val) :
    Fintype.card (OtherTailIndex i) = d - 3 := by
  let T := {l : Fin d // ¬ l.val < 2}
  let a : T := ⟨i, Nat.not_lt.mpr hi⟩
  let e : OtherTailIndex i ≃ {l : T // ¬ l = a} :=
    { toFun := fun l => ⟨⟨l.val, Nat.not_lt.mpr l.property.1⟩, fun h => l.property.2 (congrArg Subtype.val h)⟩
      invFun := fun l => ⟨l.val.val, Nat.le_of_not_gt l.val.property, fun h => l.property (Subtype.ext h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard : Fintype.card T = d - min d 2 := by
    change Fintype.card {l : Fin d // ¬ l.val < 2} = _
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype, Fin.card_filter_val_lt]
  rw [Fintype.card_congr e, Fintype.card_subtype_compl, hcard]
  simp
  omega

private def firstTwoVector {k : ℕ} (hk : 2 ≤ k) (u v : ZMod 2) : Fin k → ZMod 2 :=
  u • Pi.single ⟨0, by omega⟩ 1 + v • Pi.single ⟨1, by omega⟩ 1

private theorem firstTwoVector_zero {k : ℕ} (hk : 2 ≤ k) (u v : ZMod 2) :
    firstTwoVector hk u v ⟨0, by omega⟩ = u := by
  simp [firstTwoVector, Fin.ext_iff]

private theorem firstTwoVector_one {k : ℕ} (hk : 2 ≤ k) (u v : ZMod 2) :
    firstTwoVector hk u v ⟨1, by omega⟩ = v := by
  simp [firstTwoVector, Fin.ext_iff]

private def supportedJacobiCoeff {d k : ℕ} (hk : 2 ≤ k) (i : Fin d)
    (f : OtherTailIndex i → ZMod 2 × ZMod 2 × ZMod 2) (p : Idx d) : Fin k → ZMod 2 :=
  if h : 2 ≤ p.val.2.val ∧ p.val.2 ≠ i then
    let u := f ⟨p.val.2, h⟩
    if p.val.1.val = 0 then firstTwoVector hk u.1 u.2.1
    else if p.val.1.val = 1 then firstTwoVector hk u.2.1 u.2.2 else 0
  else 0

private theorem supportedJacobiCoeff_eq_zero_of_tail {d k : ℕ} (hk : 2 ≤ k) (i : Fin d)
    (f : OtherTailIndex i → ZMod 2 × ZMod 2 × ZMod 2) (p : Idx d)
    (h : 2 ≤ p.val.1.val) : supportedJacobiCoeff hk i f p = 0 := by
  have h0 : p.val.1.val ≠ 0 := by omega
  have h1 : p.val.1.val ≠ 1 := by omega
  simp [supportedJacobiCoeff, h0, h1]

private theorem supportedJacobiCoeff_mem_ker {d k : ℕ} (hk : 2 ≤ k) (i : Fin d)
    (f : OtherTailIndex i → ZMod 2 × ZMod 2 × ZMod 2) :
    supportedJacobiCoeff hk i f ∈ (jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hk)).ker := by
  apply LinearMap.mem_ker.mpr
  funext t
  rcases t with ⟨⟨u, v, w⟩, ⟨huv, hvw⟩⟩
  have huw := huv.trans hvw
  change diagonalCommutatorPairing hk u (supportedJacobiCoeff hk i f ⟨(v, w), hvw.le⟩) +
    diagonalCommutatorPairing hk v (supportedJacobiCoeff hk i f ⟨(u, w), huw.le⟩) +
    diagonalCommutatorPairing hk w (supportedJacobiCoeff hk i f ⟨(u, v), huv.le⟩) = 0
  have huv' : u.val < v.val := huv
  have hvw' : v.val < w.val := hvw
  by_cases hv : 2 ≤ v.val
  · have hw : ¬ w.val < 2 := by omega
    rw [supportedJacobiCoeff_eq_zero_of_tail hk i f _ hv]
    simp [diagonalCommutatorPairing, Nat.not_lt.mpr hv, hw]
  · have hu : u.val = 0 := by omega
    have hv1 : v.val = 1 := by omega
    have hw : 2 ≤ w.val := by omega
    have hw' : ¬ w.val ≤ 1 := by omega
    by_cases hwi : w = i
    · subst w
      simp [diagonalCommutatorPairing, supportedJacobiCoeff, hu, hv1, hw']
    · have hp : 2 ≤ w.val ∧ w ≠ i := ⟨hw, hwi⟩
      simp [diagonalCommutatorPairing, supportedJacobiCoeff, hu, hv1, hw', hp, firstTwoVector_zero,
        firstTwoVector_one, ← two_mul]
      exact Or.inl (by decide)

private def tailTriple {d : ℕ} (i : Fin d) (hi : 2 ≤ i.val) (l : OtherTailIndex i) (p : Fin 2) :
    JacobiTriple d :=
  let a : Fin d := ⟨p.val, by omega⟩
  have hal : a < l.val := by change p.val < l.val.val; omega
  have hai : a < i := by change p.val < i.val; omega
  if h : i < l.val then ⟨(a, i, l.val), hai, h⟩
  else
    have hli : l.val < i := lt_of_le_of_ne (le_of_not_gt h) l.property.2
    ⟨(a, l.val, i), hal, hli⟩

private theorem jacobiCoefficientMap_supportedJacobiCoeff {d k : ℕ} (hk : 2 ≤ k) (i : Fin d)
    (hi : 2 ≤ i.val) (f : OtherTailIndex i → ZMod 2 × ZMod 2 × ZMod 2)
    (A : Fin d → (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2) (l : OtherTailIndex i) (p : Fin 2) :
    jacobiCoefficientMap A (supportedJacobiCoeff hk i f) (tailTriple i hi l p) =
      if p.val = 0 then A i (firstTwoVector hk (f l).1 (f l).2.1)
      else A i (firstTwoVector hk (f l).2.1 (f l).2.2) := by
  have hl := l.property.1
  have hli := l.property.2
  have hi0 : i.val ≠ 0 := by omega
  have hi1 : i.val ≠ 1 := by omega
  by_cases h : i < l.val <;> by_cases hp : p.val = 0
  · simp [tailTriple, h, jacobiCoefficientMap, supportedJacobiCoeff, hl, hli, hp, hi0, hi1]
  · have hp1 : p.val = 1 := by omega
    simp [tailTriple, h, jacobiCoefficientMap, supportedJacobiCoeff, hl, hli, hp1, hi0, hi1]
  · simp [tailTriple, h, jacobiCoefficientMap, supportedJacobiCoeff, hl, hli, hp]
  · have hp1 : p.val = 1 := by omega
    simp [tailTriple, h, jacobiCoefficientMap, supportedJacobiCoeff, hl, hli, hp1]

private theorem solve_adjacent_two_equations {α β : ZMod 2} (h : α ≠ 0 ∨ β ≠ 0) (z w : ZMod 2) :
    ∃ u : ZMod 2 × ZMod 2 × ZMod 2, α * u.1 + β * u.2.1 = z ∧ α * u.2.1 + β * u.2.2 = w := by
  by_cases ha : α = 0
  · have hb := h.resolve_left (not_not_intro ha)
    exact ⟨(0, β⁻¹ * z, β⁻¹ * w), by simp [ha, hb], by simp [ha, ← mul_assoc, hb]⟩
  · exact ⟨(α⁻¹ * (z - β * (α⁻¹ * w)), α⁻¹ * w, 0),
      by simp [ha], by simp [ha]⟩

/-- A second action nonzero in an inactive row on the first two columns
imposes two more independent Jacobi equations for every other inactive row. -/
theorem two_mul_sub_three_le_finrank_range_restrictedJacobi {d k : ℕ} (hk : 2 ≤ k)
    (A : Fin d → (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2) (i : Fin d) (hi : 2 ≤ i.val)
    (hrow : A i (Pi.single ⟨0, by omega⟩ 1) ≠ 0 ∨ A i (Pi.single ⟨1, by omega⟩ 1) ≠ 0) :
    2 * (d - 3) ≤ Module.finrank (ZMod 2)
      ((jacobiCoefficientMap A).domRestrict
        (jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hk)).ker).range := by
  classical
  let J := (jacobiCoefficientMap A).domRestrict
    (jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hk)).ker
  let res : (JacobiTriple d → ZMod 2) →ₗ[ZMod 2] (OtherTailIndex i × Fin 2 → ZMod 2) :=
    { toFun := fun g q => g (tailTriple i hi q.1 q.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective (res.domRestrict J.range) := by
    intro g
    have hs (l : OtherTailIndex i) := solve_adjacent_two_equations hrow (g (l, 0)) (g (l, 1))
    choose f hf using hs
    let b : (jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hk)).ker :=
      ⟨supportedJacobiCoeff hk i f, supportedJacobiCoeff_mem_ker hk i f⟩
    refine ⟨⟨J b, ⟨b, rfl⟩⟩, ?_⟩
    funext ⟨l, p⟩
    change jacobiCoefficientMap A (supportedJacobiCoeff hk i f) (tailTriple i hi l p) = g (l, p)
    rw [jacobiCoefficientMap_supportedJacobiCoeff]
    by_cases hp : p.val = 0
    · have hp0 : p = 0 := Fin.ext hp
      subst p
      simpa [firstTwoVector, smul_eq_mul, mul_comm] using (hf l).1
    · have hp1 : p = 1 := Fin.ext (by omega)
      subst p
      simpa [firstTwoVector, smul_eq_mul, mul_comm] using (hf l).2
  have hrank := LinearMap.finrank_le_finrank_of_surjective hsurj
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, card_otherTailIndex i hi,
    Nat.mul_comm] at hrank
  exact hrank

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.two_mul_sub_three_le_finrank_range_restrictedJacobi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.two_mul_sub_three_le_finrank_range_restrictedJacobi
