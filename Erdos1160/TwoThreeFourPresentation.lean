module

public import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Group

/-!
# A cardinality bound for the (2, 3, 4) triangle group

The square of the product of the two generators and its conjugates by the
generator of order three generate a normal subgroup of order at most four.
The quotient has at most six elements.
-/

@[expose] public section

namespace Erdos1160

private theorem finite_and_card_le_of_two_three_two {G : Type*} [Group G] (a b : G)
    (ha : a ^ 2 = 1) (hb : b ^ 3 = 1) (hab : (a * b) ^ 2 = 1)
    (hgen : Subgroup.closure ({a, b} : Set G) = ⊤) :
    Finite G ∧ Nat.card G ≤ 6 := by
  have haInv : a⁻¹ = a := inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using ha)
  have hbInv : b⁻¹ = b ^ 2 := inv_eq_of_mul_eq_one_right (calc
    b * b ^ 2 = b ^ (1 + 2) := by rw [pow_add, pow_one]
    _ = 1 := hb)
  have habSwap : a * b = b ^ 2 * a := calc
    a * b = (a * b)⁻¹ := eq_inv_of_mul_eq_one_right (by simpa only [pow_two] using hab)
    _ = b ^ 2 * a := by rw [mul_inv_rev, haInv, hbInv]
  have hpow (n : ℕ) : b ^ (n % 3) = b ^ n := calc
    _ = b ^ (n % 3) * (b ^ 3) ^ (n / 3) := by simp [hb]
    _ = b ^ (n % 3 + 3 * (n / 3)) := by rw [pow_add, pow_mul]
    _ = _ := by rw [Nat.mod_add_div]
  let forms (ij : Fin 3 × Bool) : G := b ^ (ij.1 : ℕ) * (if ij.2 then a else 1)
  have hmulA {x : G} (hx : x ∈ Set.range forms) : x * a ∈ Set.range forms := by
    obtain ⟨⟨i, j⟩, rfl⟩ := hx
    refine ⟨(i, !j), ?_⟩
    cases j <;> simp [forms, mul_assoc, ← pow_two, ha]
  have hmulB {x : G} (hx : x ∈ Set.range forms) : x * b ∈ Set.range forms := by
    obtain ⟨⟨i, j⟩, rfl⟩ := hx
    cases j
    · refine ⟨(Fin.ofNat 3 ((i : ℕ) + 1), false), ?_⟩
      simp only [forms, Bool.false_eq_true, ite_false, mul_one, Fin.val_ofNat, hpow, pow_add, pow_one]
    · refine ⟨(Fin.ofNat 3 ((i : ℕ) + 2), true), ?_⟩
      simp only [forms, ite_true, Fin.val_ofNat, hpow, pow_add, mul_assoc, habSwap]
  have hcover : Function.Surjective forms := by
    intro x
    have hx : x ∈ Subgroup.closure ({a, b} : Set G) := hgen.symm ▸ Subgroup.mem_top x
    refine Subgroup.closure_induction_right (p := fun g _ => g ∈ Set.range forms) ?_ ?_ ?_ hx
    · exact ⟨(0, false), by simp [forms]⟩
    · intro g _ y hy hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact hmulA hg
      · exact hmulB hg
    · intro g _ y hy hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · simpa only [haInv] using hmulA hg
      · simpa only [hbInv, pow_two, ← mul_assoc] using hmulB (hmulB hg)
  refine ⟨Finite.of_surjective forms hcover, ?_⟩
  have hcard : Nat.card (Fin 3 × Bool) = 6 := by
    rw [Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool]
  exact (Nat.card_le_card_of_surjective forms hcover).trans_eq hcard

/-- The (2, 3, 4) relations on two generators bound the group order by twenty-four. -/
theorem finite_and_card_le_of_two_three_four {G : Type*} [Group G] (a b : G)
    (ha : a ^ 2 = 1) (hb : b ^ 3 = 1) (hab : (a * b) ^ 4 = 1)
    (hgen : Subgroup.closure ({a, b} : Set G) = ⊤) :
    Finite G ∧ Nat.card G ≤ 24 := by
  have haa : a * a = 1 := by simpa only [pow_two] using ha
  have haInv : a⁻¹ = a := inv_eq_of_mul_eq_one_right haa
  have hbInv : b⁻¹ = b ^ 2 := inv_eq_of_mul_eq_one_right (calc
    b * b ^ 2 = b ^ (1 + 2) := by rw [pow_add, pow_one]
    _ = 1 := hb)
  have hbbInv : b * b = b⁻¹ := by rw [hbInv, pow_two]
  have hbInvCube : (b⁻¹) ^ 3 = 1 := by rw [inv_pow, hb, inv_one]
  have hbInvMul : b⁻¹ * b⁻¹ = b := by
    rw [← mul_inv_rev, hbbInv, inv_inv]
  let d := (a * b) ^ 2
  let e := b * d * b⁻¹
  let f := b * e * b⁻¹
  have hdd : d * d = 1 := by
    change (a * b) ^ 2 * (a * b) ^ 2 = 1
    rwa [← pow_add]
  have hdInv : d⁻¹ = d := inv_eq_of_mul_eq_one_right hdd
  have hee : e * e = 1 := calc
    _ = b * (d * d) * b⁻¹ := by dsimp [e]; group
    _ = _ := by simp only [hdd, mul_one, mul_inv_cancel]
  have hff : f * f = 1 := calc
    _ = b * (e * e) * b⁻¹ := by dsimp [f]; group
    _ = _ := by simp only [hee, mul_one, mul_inv_cancel]
  have heInv : e⁻¹ = e := inv_eq_of_mul_eq_one_right hee
  have hfInv : f⁻¹ = f := inv_eq_of_mul_eq_one_right hff
  have hbraid : a * b * a = b⁻¹ * a * b⁻¹ * a * b⁻¹ := calc
    _ = d * b⁻¹ := by dsimp [d]; rw [pow_two]; group
    _ = d⁻¹ * b⁻¹ := by rw [hdInv]
    _ = _ := by dsimp [d]; rw [pow_two, mul_inv_rev, mul_inv_rev, haInv]; group
  have hde : d * e = f := calc
    _ = (a * b * a) * (b * b) * (a * b * a) := by
      dsimp [d, e]
      rw [pow_two]
      group
    _ = (a * b * a) * b⁻¹ * (a * b * a) := by rw [hbbInv]
    _ = (b⁻¹ * a * b⁻¹ * a) * (b⁻¹) ^ 3 * (a * b⁻¹ * a * b⁻¹) := by
      rw [hbraid]
      group
    _ = b⁻¹ * a * b⁻¹ * (a * a) * b⁻¹ * a * b⁻¹ := by
      rw [hbInvCube, mul_one]
      group
    _ = b⁻¹ * a * (b⁻¹ * b⁻¹) * a * b⁻¹ := by rw [haa, mul_one]; group
    _ = b⁻¹ * a * b * a * b⁻¹ := by rw [hbInvMul]
    _ = (b * b) * (a * b * a * b) * (b⁻¹ * b⁻¹) := by
      nth_rw 1 [← hbbInv]
      group
    _ = f := by dsimp [f, e, d]; rw [pow_two]; group
  have hed : e * d = f := by
    calc
      _ = (d * e)⁻¹ := by rw [mul_inv_rev, hdInv, heInv]
      _ = _ := by rw [hde, hfInv]
  have hdf : d * f = e := by rw [← hde, ← mul_assoc, hdd, one_mul]
  have hef : e * f = d := by rw [← hed, ← mul_assoc, hee, one_mul]
  have hfd : f * d = e := by rw [← hed, mul_assoc, hdd, mul_one]
  have hfe : f * e = d := by rw [← hde, mul_assoc, hee, mul_one]
  let K : Subgroup G := {
    carrier := {x | x = 1 ∨ x = d ∨ x = e ∨ x = f}
    one_mem' := Or.inl rfl
    mul_mem' := by
      intro x y hx hy
      obtain rfl | rfl | rfl | rfl := hx <;> obtain rfl | rfl | rfl | rfl := hy <;>
        exact by
          simp only [Set.mem_ofPred_eq, one_mul, mul_one, hdd, hee, hff, hde, hed, hdf, hef, hfd, hfe,
            true_or, or_true]
    inv_mem' := by
      intro x hx
      obtain rfl | rfl | rfl | rfl := hx <;>
        exact by simp only [Set.mem_ofPred_eq, inv_one, hdInv, heInv, hfInv, true_or, or_true]
  }
  have hKMem (x : G) : x ∈ K ↔ x = 1 ∨ x = d ∨ x = e ∨ x = f := Iff.rfl
  let kernelForms : Fin 4 → K :=
    ![1, ⟨d, Or.inr (Or.inl rfl)⟩, ⟨e, Or.inr (Or.inr (Or.inl rfl))⟩, ⟨f, Or.inr (Or.inr (Or.inr rfl))⟩]
  have hKCover : Function.Surjective kernelForms := by
    rintro ⟨x, hx⟩
    rcases (hKMem x).mp hx with rfl | rfl | rfl | rfl
    · exact ⟨0, Subtype.ext rfl⟩
    · exact ⟨1, Subtype.ext rfl⟩
    · exact ⟨2, Subtype.ext rfl⟩
    · exact ⟨3, Subtype.ext rfl⟩
  let : Finite K := Finite.of_surjective kernelForms hKCover
  have hKCard : Nat.card K ≤ 4 := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_surjective kernelForms hKCover
  have had : a * d * a⁻¹ = e := calc
    _ = (a * a) * b * a * b * a⁻¹ := by dsimp [d]; rw [pow_two]; group
    _ = b * a * b * a := by rw [haa, one_mul, haInv]
    _ = e := by dsimp [e, d]; rw [pow_two]; group
  have hae : a * e * a⁻¹ = d := calc
    _ = (a * a) * d * (a⁻¹ * a⁻¹) := by rw [← had]; group
    _ = _ := by rw [haInv, haa, one_mul, mul_one]
  have haf : a * f * a⁻¹ = f := calc
    _ = (a * d * a⁻¹) * (a * e * a⁻¹) := by rw [← hde]; group
    _ = _ := by rw [had, hae, hed]
  have hbf : b * f * b⁻¹ = d := calc
    _ = b ^ 3 * d * (b ^ 3)⁻¹ := by
      dsimp [f, e]
      rw [show b ^ 3 = b * b * b by rw [pow_succ, pow_two]]
      group
    _ = _ := by rw [hb, inv_one, one_mul, mul_one]
  have han : a ∈ Subgroup.normalizer (K : Set G) := by
    apply Subgroup.mem_normalizer_fintype
    intro x hx
    change x ∈ K at hx
    change a * x * a⁻¹ ∈ K
    rw [hKMem] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl <;>
      simp only [mul_one, mul_inv_cancel, had, hae, haf, true_or, or_true]
  have hbn : b ∈ Subgroup.normalizer (K : Set G) := by
    apply Subgroup.mem_normalizer_fintype
    intro x hx
    change x ∈ K at hx
    change b * x * b⁻¹ ∈ K
    rw [hKMem] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inl (by rw [mul_one, mul_inv_cancel])
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inl hbf)
  have hnorm : (⊤ : Subgroup G) ≤ Subgroup.normalizer (K : Set G) := by
    rw [← hgen, Subgroup.closure_le]
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨han, hbn⟩
  let : K.Normal := Subgroup.normalizer_eq_top_iff.mp (top_unique hnorm)
  let q := QuotientGroup.mk' K
  have hqgen : Subgroup.closure ({q a, q b} : Set (G ⧸ K)) = ⊤ := calc
    _ = (Subgroup.closure ({a, b} : Set G)).map q := by
      rw [MonoidHom.map_closure]
      simp
    _ = ⊤ := by rw [hgen, Subgroup.map_top, MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective K)]
  have hqa : q a ^ 2 = 1 := by rw [← map_pow, ha, map_one]
  have hqb : q b ^ 3 = 1 := by rw [← map_pow, hb, map_one]
  have hqab : (q a * q b) ^ 2 = 1 := by
    rw [← map_mul, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (Or.inr (Or.inl rfl) : d ∈ K)
  obtain ⟨hqFinite, hqCard⟩ := finite_and_card_le_of_two_three_two _ _ hqa hqb hqab hqgen
  let : Finite (G ⧸ K) := hqFinite
  refine ⟨(Subgroup.finite_iff_finite_and_finiteIndex K).mpr ⟨inferInstance, K.finiteIndex_of_finite_quotient⟩, ?_⟩
  rw [← K.card_mul_index]
  exact Nat.mul_le_mul hKCard hqCard

/-- info: 'Erdos1160.finite_and_card_le_of_two_three_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_and_card_le_of_two_three_four

end Erdos1160
