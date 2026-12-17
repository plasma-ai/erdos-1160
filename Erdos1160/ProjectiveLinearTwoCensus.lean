module

public import Erdos1160.ProjectiveLinearTwoOrder
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.Linarith

/-!
# Exact-order census of two-dimensional projective special linear groups
-/

@[expose] public section

open scoped MatrixGroups

namespace Erdos1160

/-- A finite field model of size at least four and given cardinality parity. -/
def IsProjectiveLinearTwoOverField (F : Type) [Field F] (b : Fin 2)
    (G : FiniteGrp.{0}) : Prop :=
  4 ≤ Nat.card F ∧ Nat.card F % 2 = b.val ∧ Nonempty (G ≃* PSL(2, F))

/-- The coefficient field can be any finite field represented in universe zero. -/
def IsProjectiveLinearTwoParity (b : Fin 2) (G : FiniteGrp.{0}) : Prop :=
  ∃ (F : Type) (f : Field F), @IsProjectiveLinearTwoOverField F f b G

/-- A projective special linear group of dimension two over a field of at least four elements. -/
def IsProjectiveLinearTwoType (G : FiniteGrp.{0}) : Prop :=
  ∃ b : Fin 2, IsProjectiveLinearTwoParity b G

private theorem projectiveLinearTwo_numerator_strict {q r : ℕ} (hq : 4 ≤ q) (hqr : q < r) :
    q * (q ^ 2 - 1) < r * (r ^ 2 - 1) := by
  have hsq : 1 < q ^ 2 := one_lt_pow₀ (by omega) (by decide)
  calc
    _ < r * (q ^ 2 - 1) := Nat.mul_lt_mul_of_pos_right hqr (by omega)
    _ ≤ _ := Nat.mul_le_mul_left r (Nat.sub_le_sub_right (Nat.pow_le_pow_left hqr.le 2) 1)

/-- At each group order and field parity, the order formula determines
the size of the field, hence the isomorphism class of the group. -/
theorem gWith_projective_linear_two_parity_le_one (b : Fin 2) (s : ℕ) :
    gWith (IsProjectiveLinearTwoParity b) s ≤ 1 := by
  apply (Set.ncard_le_one_iff (classesWith_finite _ s)).mpr
  rintro _ _ ⟨G, ⟨hG, F, f, hf, hFb, ⟨eG⟩⟩, rfl⟩
    ⟨H, ⟨hH, K, k, hk, hKb, ⟨eH⟩⟩, rfl⟩
  let : Field F := f
  let : Field K := k
  let : Finite F := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card F)).2
  let : Finite K := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card K)).2
  have hF := card_projective_linear_two_mul_denominator F
  have hK := card_projective_linear_two_mul_denominator K
  rw [← Nat.card_congr eG.toEquiv, hG, hFb] at hF
  rw [← Nat.card_congr eH.toEquiv, hH, hKb] at hK
  have hnum := hF.symm.trans hK
  have heq : Nat.card F = Nat.card K := by
    rcases lt_trichotomy (Nat.card F) (Nat.card K) with h | h | h
    · exact ((projectiveLinearTwo_numerator_strict hf h).ne hnum).elim
    · exact h
    · exact ((projectiveLinearTwo_numerator_strict hk h).ne hnum.symm).elim
  obtain ⟨e⟩ := nonempty_projectiveLinearTwoEquiv_of_field_card_eq heq
  exact (cls_eq_iff G H).mpr ⟨(eG.trans e).trans eH.symm⟩

/-- At every positive or zero group order there are at most two
projective linear simple types of dimension two. -/
theorem gWith_projective_linear_two_type_le_two (s : ℕ) :
    gWith IsProjectiveLinearTwoType s ≤ 2 := by
  classical
  calc
    _ ≤ ∑ b : Fin 2, gWith (IsProjectiveLinearTwoParity b) s :=
      Higman.gWith_le_sum_of_order_cover _ (fun _ _ h => h)
    _ ≤ ∑ _ : Fin 2, 1 := Finset.sum_le_sum (fun b _ => gWith_projective_linear_two_parity_le_one b s)
    _ = 2 := by simp

theorem isSimpleGroup_of_projective_linear_two_type {G : FiniteGrp.{0}}
    (h : IsProjectiveLinearTwoType G) : IsSimpleGroup G := by
  obtain ⟨b, F, f, hf, _, ⟨e⟩⟩ := h
  let : Field F := f
  let : IsSimpleGroup PSL(2, F) := Matrix.ProjectiveSpecialLinearGroup.rank_two_simple hf
  exact e.isSimpleGroup

/-- Every order in this family has at least three prime factors counted
with multiplicity. The three factors come directly from the order formula. -/
theorem three_le_primeFactorsList_length_of_projective_linear_two_type {G : FiniteGrp.{0}}
    (h : IsProjectiveLinearTwoType G) : 3 ≤ (Nat.card G).primeFactorsList.length := by
  obtain ⟨_, F, f, hf, _, ⟨e⟩⟩ := h
  let : Field F := f
  let : Finite F := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card F)).2
  let q := Nat.card F
  change 4 ≤ q at hf
  have horder := card_projective_linear_two_mul_denominator F
  rw [← Nat.card_congr e.toEquiv] at horder
  change Nat.card G * (1 + q % 2) = q * (q ^ 2 - 1) at horder
  have hsq : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hsub := Nat.sub_add_cancel hsq
  have hfac : ∃ t : ℕ, 2 ≤ t ∧ Nat.card G = q * t * (q + 1) := by
    by_cases he : q % 2 = 0
    · refine ⟨q - 1, by omega, ?_⟩
      rw [he, Nat.add_zero, Nat.mul_one] at horder
      have hpred : q - 1 + 1 = q := Nat.sub_add_cancel (by omega)
      nlinarith only [horder, congrArg (q * ·) hsub, congrArg (q * (q + 1) * ·) hpred]
    · refine ⟨q / 2, by omega, ?_⟩
      have hp : q % 2 = 1 := by omega
      rw [hp] at horder
      have hhalf : 2 * (q / 2) + 1 = q := by omega
      nlinarith only [horder, congrArg (q * ·) hsub, congrArg (q * (q + 1) * ·) hhalf]
  obtain ⟨t, ht, hs⟩ := hfac
  have hlen (m : ℕ) (hm : 1 < m) : 0 < m.primeFactorsList.length :=
    List.length_pos_of_ne_nil ((Nat.primeFactorsList_ne_nil m).mpr hm)
  have hfirst := (Nat.perm_primeFactorsList_mul (by omega : q ≠ 0) (by omega : t ≠ 0)).length_eq
  have hlast := (Nat.perm_primeFactorsList_mul
    (mul_ne_zero (by omega : q ≠ 0) (by omega : t ≠ 0)) (by omega : q + 1 ≠ 0)).length_eq
  rw [List.length_append] at hfirst hlast
  rw [hs, hlast, hfirst]
  have := hlen q (by omega)
  have := hlen t (by omega)
  have := hlen (q + 1) (by omega)
  omega

/-- The exact-order census satisfies the simple-type estimate used to
sum all product socle profiles. -/
theorem gWith_projective_linear_two_type_le_census_budget (d : ℕ) :
    gWith IsProjectiveLinearTwoType d ≤ d ^ (2 * d.primeFactorsList.length - 4) := by
  by_cases h : (classesWith IsProjectiveLinearTwoType d).Nonempty
  · obtain ⟨_, G, ⟨hG, htype⟩, rfl⟩ := h
    have hlen := three_le_primeFactorsList_length_of_projective_linear_two_type htype
    rw [hG] at hlen
    have hd : 1 < d := (Nat.primeFactorsList_ne_nil d).mp
      (List.length_pos_iff.mp (by omega))
    have hpow := Nat.pow_le_pow_right (by omega : 0 < d)
      (by omega : 1 ≤ 2 * d.primeFactorsList.length - 4)
    rw [pow_one] at hpow
    exact (gWith_projective_linear_two_type_le_two d).trans ((show 2 ≤ d from hd).trans hpow)
  · change (classesWith IsProjectiveLinearTwoType d).ncard ≤ _
    rw [Set.not_nonempty_iff_eq_empty.mp h, Set.ncard_empty]
    exact Nat.zero_le _

end Erdos1160

/-- info: 'Erdos1160.gWith_projective_linear_two_type_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_projective_linear_two_type_le_two
