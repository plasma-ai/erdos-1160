module

public import Erdos1160.TernaryLargeCenterCount
public import Erdos1160.Order6561Count
import Erdos1160.PrimeIndexExtensionCount
import Erdos1160.PrimePowerSylowAutBound
import Mathlib.GroupTheory.Nilpotent

public section

open Subgroup

namespace Erdos1160.TernaryCenter

private abbrev C3 := Multiplicative (ZMod 3)

private theorem card_c3 : Nat.card C3 = 3 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private theorem exists_kernel {k : ℕ} (G : FiniteGrp.{0}) (hG : Nat.card G = 3 ^ (k + 1)) :
    ExtensionOfKernelOrder (3 ^ k) C3 G := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hGp : IsPGroup 3 G := IsPGroup.of_card hG
  let : Group.IsNilpotent G := hGp.isNilpotent
  have hdvd : 3 ∣ Nat.card G := by rw [hG, pow_succ]; exact dvd_mul_left ..
  obtain ⟨K, hi, hK⟩ := Group.IsNilpotent.exists_normal_index_eq_of_dvd_card hdvd
  let : K.Normal := hK
  have hk := K.card_mul_index
  rw [hi, hG] at hk
  have hk' : Nat.card K = 3 ^ k := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 3) (hk.trans (pow_succ 3 k))
  have hq : Nat.card (G ⧸ K) = 3 := K.index_eq_card ▸ hi
  let e : (G ⧸ K) ≃* C3 := mulEquivOfPrimeCardEq hq card_c3
  exact hk' ▸ extensionOfKernelOrder_of_quotient K e

/-- Index-three extensions with small centers use actions modulo inner automorphisms.
Large centers supply an abelian kernel with a quotient of order 27. -/
theorem g_three_pow_succ_le (a : ℕ) :
    g (3 ^ (a + 5)) ≤
      g (3 ^ (a + 4)) * (3 ^ (a + 4).choose 2 * (3 ^ a) ^ 2 / 3 ^ (a + 4)) +
      ((3 ^ (a + 1)) ^ 2 * (5 * (3 ^ (a + 1)) ^ 6)) * (3 ^ (a + 4).choose 2 * 3 ^ (a + 4)) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P (N G : FiniteGrp.{0}) := Nonempty (GroupExtension N G C3)
  let A (G : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 3 ^ (a + 4) ∧
    Nat.card (center N) ≤ 3 ^ a ∧ P N G
  let B (G : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 3 ^ (a + 4) ∧
    3 ^ a < Nat.card (center N) ∧ P N G
  have htransport (N N' E : FiniteGrp.{0}) (e : N' ≃* N) (h : P N E) : P N' E :=
    ⟨changeKernel e h.some⟩
  have hA := gWith_by_restricted_kernel_le (fun N => Nat.card (center N) ≤ 3 ^ a) P
    (3 ^ (a + 4)) (3 ^ (a + 5)) (3 ^ (a + 4).choose 2 * (3 ^ a) ^ 2 / 3 ^ (a + 4)) htransport (by
      intro N hN hz
      let R : Sylow 3 (MulAut N) := default
      have ha := card_sylow_mulAut_prime_pow_le_choose_two (p := 3) hN R
      have ht := gWith_prime_index_extension_mul_card_le N C3 hN card_c3 R
      rw [hN, ← pow_succ] at ht
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      exact ht.trans (Nat.mul_le_mul ha (Nat.pow_le_pow_left hz 2)))
  have hB := gWith_by_restricted_kernel_le (fun N => 3 ^ a < Nat.card (center N)) P
    (3 ^ (a + 4)) (3 ^ (a + 5)) (3 ^ (a + 4).choose 2 * 3 ^ (a + 4)) htransport (by
      intro N hN _
      let R : Sylow 3 (MulAut N) := default
      have ha := card_sylow_mulAut_prime_pow_le_choose_two (p := 3) hN R
      have ht := gWith_prime_index_extension_le N C3 hN card_c3 R
      have hz := Nat.card_le_card_of_injective (center N).subtype Subtype.val_injective
      rw [hN, ← pow_succ] at ht
      rw [hN] at hz
      exact ht.trans (Nat.mul_le_mul ha hz))
  have ha : gWith (fun N => Nat.card (center N) ≤ 3 ^ a) (3 ^ (a + 4)) ≤ g (3 ^ (a + 4)) :=
    Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite _)
  have hcover : (cls '' {G : FiniteGrp.{0} | Nat.card G = 3 ^ (a + 5)}) ⊆
      classesWith A (3 ^ (a + 5)) ∪ classesWith B (3 ^ (a + 5)) := by
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨N, hN, hP⟩ := exists_kernel (k := a + 4) G hG
    by_cases hZ : Nat.card (center N) ≤ 3 ^ a
    · exact Or.inl ⟨G, ⟨hG, N, hN, hZ, hP⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, N, hN, lt_of_not_ge hZ, hP⟩, rfl⟩
  calc
    g (3 ^ (a + 5)) ≤ (classesWith A (3 ^ (a + 5)) ∪ classesWith B (3 ^ (a + 5))).ncard :=
      Set.ncard_le_ncard hcover ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ gWith A (3 ^ (a + 5)) + gWith B (3 ^ (a + 5)) := Set.ncard_union_le _ _
    _ ≤ _ := Nat.add_le_add (hA.trans (Nat.mul_le_mul_right _ ha))
      (hB.trans (Nat.mul_le_mul_right _ (large_center_classes_le a)))

private theorem bound_step {a u v A B : ℕ} (hu : 3 ^ (a + 4) = u) (hv : 3 ^ (a + 5) = v)
    (hA : g u ≤ A)
    (hB : A * (3 ^ (a + 4).choose 2 * (3 ^ a) ^ 2 / 3 ^ (a + 4)) +
      ((3 ^ (a + 1)) ^ 2 * (5 * (3 ^ (a + 1)) ^ 6)) * (3 ^ (a + 4).choose 2 * 3 ^ (a + 4)) ≤ B) :
    g v ≤ B := by
  have h := g_three_pow_succ_le a
  rw [hv, hu] at h
  rw [hu] at hB
  exact h.trans ((Nat.add_le_add_right (Nat.mul_le_mul_right _ hA) _).trans hB)

/-- Three pure ternary orders in the dyadic interval use the same center-count recurrence. -/
theorem finite_pure_ternary_bounds :
    g 19683 ≤ 2 ^ 135 ∧ g 59049 ≤ 2 ^ 194 ∧ g 177147 ≤ 2 ^ 269 := by
  have h₉ : g 19683 ≤ 41943036346774580832347809711033581424185 :=
    bound_step (a := 4) (u := 6561) (by decide +kernel) (by decide +kernel)
      Order6561.order6561_count_le (by decide +kernel)
  have h₁₀ : g 59049 ≤ 18886274231154905468198718993110861519833925654010525019770 :=
    bound_step (a := 5) (u := 19683) (by decide +kernel) (by decide +kernel) h₉ (by decide +kernel)
  exact ⟨h₉.trans (by decide +kernel), h₁₀.trans (by decide +kernel),
    bound_step (a := 6) (u := 59049) (by decide +kernel) (by decide +kernel) h₁₀ (by decide +kernel)⟩

end Erdos1160.TernaryCenter

/-- info: 'Erdos1160.TernaryCenter.finite_pure_ternary_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.TernaryCenter.finite_pure_ternary_bounds
