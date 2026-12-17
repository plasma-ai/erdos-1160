module

public import Erdos1160.AbelianCount
public import Erdos1160.NormalPrime
public import Erdos1160.SmallValues
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform upper bound for finite abelian group counts

Splitting off a nontrivial cyclic direct factor gives a divisor recurrence.
The sum of the reciprocal squares starting at two bounds its total weight.
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

private theorem exists_cyclic_factor (G : FiniteGrp.{0}) (hb : 2 ≤ Nat.card G)
    (hG : IsAbelian G) :
    ∃ (d : ℕ) (H : FiniteGrp.{0}), 2 ≤ d ∧ d * Nat.card H = Nat.card G ∧ IsAbelian H ∧
      Nonempty (G ≃* CyclicPrime d × H) := by
  classical
  let : CommGroup G := { (inferInstance : Group G) with mul_comm := hG }
  obtain ⟨ι, _, f, hf, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  have hi : Nonempty ι := by
    by_contra h
    have : IsEmpty ι := not_nonempty_iff.mp h
    rw [Nat.card_congr e.toEquiv, Nat.card_pi, Finset.univ_eq_empty, Finset.prod_empty] at hb
    omega
  let i := Classical.choice hi
  let A (j : ι) := Multiplicative (ZMod (f j))
  let (j : ι) : NeZero (f j) := ⟨by have := hf j; omega⟩
  let H := FiniteGrp.of ((j : {j // j ≠ i}) → A j)
  let split : ((j : ι) → A j) ≃* (A i × H) :=
    { Equiv.piSplitAt i A with map_mul' := fun _ _ => rfl }
  have hcard : Nat.card G = f i * Nat.card H := by
    rw [Nat.card_congr (e.trans split).toEquiv, Nat.card_prod,
      Nat.card_congr (Multiplicative.toAdd : A i ≃ ZMod (f i)), Nat.card_zmod]
  refine ⟨f i, H, hf i, hcard.symm, ?_, ⟨e.trans split⟩⟩
  intro a b
  change ((j : {j // j ≠ i}) → A j) at a b
  exact mul_comm a b

private theorem count_abelian_by_cyclic_factor {n : ℕ} (hn : 2 ≤ n) :
    gWith IsAbelian n ≤ ∑ d ∈ Icc 2 n with d ∣ n, gWith IsAbelian (n / d) := by
  classical
  let S := (Icc 2 n).filter fun d => d ∣ n
  let Y (d : S) := classesWith IsAbelian (n / d.val)
  let (d : S) : Fintype (Y d) := (classesWith_finite _ _).fintype
  have hrep (d : S) (x : Y d) :
      ∃ H : FiniteGrp.{0}, Nat.card H = n / d.val ∧ IsAbelian H ∧ cls H = x := by
    obtain ⟨H, ⟨hH, ha⟩, he⟩ := x.property
    exact ⟨H, hH, ha, he⟩
  choose H hH ha he using hrep
  let (d : S) : NeZero d.val := ⟨by have := (mem_Icc.mp (mem_filter.mp d.property).1).1; omega⟩
  let code (x : Σ d : S, Y d) := cls (FiniteGrp.of (CyclicPrime x.1.val × H x.1 x.2))
  have hcover : classesWith IsAbelian n ⊆ Set.range code := by
    rintro _ ⟨G, ⟨hG, hab⟩, rfl⟩
    obtain ⟨d, K, hd, hdK, hk, ⟨e⟩⟩ := exists_cyclic_factor G (hG.symm ▸ hn) hab
    have hden : 0 < d := by omega
    have hdv : d ∣ n := ⟨Nat.card K, hG ▸ hdK.symm⟩
    let s : S := ⟨d, mem_filter.mpr ⟨mem_Icc.mpr ⟨hd, Nat.le_of_dvd (by omega) hdv⟩, hdv⟩⟩
    have hcard : Nat.card K = n / d := by
      rw [← hG, ← hdK, Nat.mul_div_cancel_left _ hden]
    let x : Y s := ⟨cls K, ⟨K, ⟨hcard, hk⟩, rfl⟩⟩
    obtain ⟨u⟩ := (cls_eq_iff K (H s x)).1 (he s x).symm
    exact ⟨⟨s, x⟩, (cls_eq_iff _ _).2 ⟨(e.trans ((MulEquiv.refl _).prodCongr u)).symm⟩⟩
  calc
    _ ≤ (Set.range code).ncard := Set.ncard_le_ncard hcover (Set.finite_range code)
    _ ≤ Nat.card (Σ d : S, Y d) :=
      Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := code))
    _ = ∑ d : S, Nat.card (Y d) := Nat.card_sigma
    _ = _ := by
      simp only [Y, Nat.card_coe_set_eq]
      exact S.sum_attach (fun d => gWith IsAbelian (n / d))

private theorem sum_reciprocal_squares_le (n : ℕ) :
    (∑ i ∈ range n, (1 : ℝ) / ((i : ℝ) + 2) ^ 2) ≤ 1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have hterm : (1 : ℝ) / ((n : ℝ) + 2) ^ 2 ≤
        1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := calc
      _ ≤ 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      _ = _ := by field_simp; ring
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
    linarith

/-- There are at most `n²` abelian group classes of order `n`. -/
theorem gWith_abelian_le_sq (n : ℕ) : gWith IsAbelian n ≤ n ^ 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 2 ≤ n
    · let S := (Icc 2 n).filter fun d => d ∣ n
      have hsum : (∑ d ∈ S, (1 : ℝ) / (d : ℝ) ^ 2) ≤ 1 := by
        let U := (range n).image (fun i => i + 2)
        have hsub : S ⊆ U := by
          intro d hd
          obtain ⟨hd2, hdn⟩ := mem_Icc.mp (mem_filter.mp hd).1
          exact mem_image.mpr ⟨d - 2, mem_range.mpr (by omega), by omega⟩
        calc
          _ ≤ ∑ d ∈ U, (1 : ℝ) / (d : ℝ) ^ 2 := sum_le_sum_of_subset_of_nonneg hsub
            (fun d _ _ => by positivity)
          _ = ∑ i ∈ range n, (1 : ℝ) / ((i : ℝ) + 2) ^ 2 := by
            unfold U
            rw [sum_image (fun i _ j _ heq => Nat.add_right_cancel heq)]
            push_cast
            rfl
          _ ≤ _ := (sum_reciprocal_squares_le n).trans (sub_le_self _ (by positivity))
      have hcount : (gWith IsAbelian n : ℝ) ≤ (n : ℝ) ^ 2 := by
        calc
          _ ≤ ∑ d ∈ S, (gWith IsAbelian (n / d) : ℝ) := by
            exact_mod_cast count_abelian_by_cyclic_factor hn
          _ ≤ ∑ d ∈ S, (n : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2) := by
            apply sum_le_sum
            intro d hd
            obtain ⟨hdi, hdvd⟩ := mem_filter.mp hd
            have hd2 := (mem_Icc.mp hdi).1
            have hsmall : n / d < n := Nat.div_lt_self (by omega) hd2
            have hrec : (gWith IsAbelian (n / d) : ℝ) ≤ ((n / d : ℕ) : ℝ) ^ 2 := by
              exact_mod_cast ih (n / d) hsmall
            have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
            have hdiv : ((n / d : ℕ) : ℝ) = (n : ℝ) / (d : ℝ) :=
              (eq_div_iff hdpos.ne').2 (by exact_mod_cast Nat.div_mul_cancel hdvd)
            rw [hdiv, div_pow] at hrec
            simpa only [div_eq_mul_inv, one_mul] using hrec
          _ = (n : ℝ) ^ 2 * ∑ d ∈ S, (1 : ℝ) / (d : ℝ) ^ 2 := (mul_sum _ _ _).symm
          _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hsum (by positivity)
      exact_mod_cast hcount
    · have hcover : classesWith IsAbelian n ⊆ cls '' {G : FiniteGrp.{0} | Nat.card G = n} := by
        rintro _ ⟨G, ⟨hG, _⟩, rfl⟩
        exact ⟨G, hG, rfl⟩
      have hg : gWith IsAbelian n ≤ g n := Set.ncard_le_ncard hcover (classes_finite n)
      interval_cases n
      · simpa [g_zero] using hg
      · simpa [g_one] using hg

end Erdos1160

/-- info: 'Erdos1160.gWith_abelian_le_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_abelian_le_sq
