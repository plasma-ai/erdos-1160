module

public import Erdos1160.HigmanBound
public import Erdos1160.HigmanNormalCyclicFourBadCount
public import Erdos1160.NormalThreeReplacementExceptional

/-!
# Higman groups outside the cyclic order-four replacement family

A normal cyclic order-four generator forces the polarized quadratic map in
its direction to take values in the line spanned by the square of the generator.
-/

@[expose] public section

open Finset

namespace Erdos1160.Higman

private theorem normal_cyclic_four_direction_of_chart {d k : ℕ}
    (b : Idx d → Fin k → ZMod 2)
    (h : HasNormalCyclicFourOutsideFrattini (FiniteGrp.of (HG b))) :
    ∃ v : Fin d → ZMod 2, v ≠ 0 ∧ NormalCyclicFourBadDirection b v := by
  obtain ⟨x, hx, hn, _⟩ := h
  let x' : HG b := x
  have hx₂ : x' ^ 2 ≠ 1 := by
    intro hs
    have hd := orderOf_dvd_of_pow_eq_one hs
    exact (by decide : ¬ 4 ∣ 2) (hx ▸ hd)
  have hv : x'.v ≠ 0 := by
    intro hzero
    apply hx₂
    apply HG.ext
    · exact sq_v b x'
    · rw [sq_w, hzero]
      simp [quad, beta_zero_left, one_def]
  have hadd (u : Fin k → ZMod 2) : u + u = 0 := by
    ext i
    exact CharTwo.add_self_eq_zero (u i)
  refine ⟨x'.v, hv, fun w => ?_⟩
  have hpolar : quad b (x'.v + w) + quad b x'.v + quad b w =
      beta b x'.v w + beta b w x'.v := by
    rw [quad_add]
    calc
      _ = (quad b x'.v + quad b x'.v) + (quad b w + quad b w) +
          (beta b x'.v w + beta b w x'.v) := by abel
      _ = _ := by rw [hadd, hadd, zero_add, zero_add]
  rw [hpolar]
  let y : HG b := ⟨w, 0⟩
  rcases conj_eq_self_or_cube_of_normal_zpowers_order_four (x := x') hx hn y with hconj | hconj
  · have hprod := congrArg HG.w (mul_inv_eq_iff_eq_mul.mp hconj)
    have hβ : beta b w x'.v = beta b x'.v w := by
      apply add_left_cancel (a := x'.w)
      simpa [y, mul_w] using hprod
    exact Or.inl (by rw [hβ, hadd])
  · have hv₃ : (x' ^ 3).v = x'.v := by
      rw [show 3 = 2 + 1 by decide, pow_succ, mul_v, sq_v, zero_add]
    have hw₃ : (x' ^ 3).w = quad b x'.v + x'.w := by
      rw [show 3 = 2 + 1 by decide, pow_succ, mul_w, sq_v, sq_w, beta_zero_left, add_zero]
    have hprod := congrArg HG.w (mul_inv_eq_iff_eq_mul.mp hconj)
    have hβ : beta b w x'.v = quad b x'.v + beta b x'.v w := by
      apply add_left_cancel (a := x'.w)
      simpa [y, mul_w, hv₃, hw₃, add_assoc, add_left_comm] using hprod
    exact Or.inr (calc
      _ = quad b x'.v + (beta b x'.v w + beta b x'.v w) := by rw [hβ]; abel
      _ = quad b x'.v := by rw [hadd, add_zero])

/-- The exact chart count, discarding nonspanning charts and directions
that could supply a normal cyclic order-four generator. -/
theorem normal_cyclic_four_free_chart_count (d k : ℕ) :
    2 ^ (k * (d * (d + 1) / 2)) ≤ glCard d * glCard k *
        gWith (fun G => ¬ HasNormalCyclicFourOutsideFrattini G) (2 ^ (d + k)) +
      (2 ^ d - 1) * 2 ^ (k * (d * (d + 1) / 2 - d) + k + (d - 1)) +
      2 ^ k * 2 ^ ((k - 1) * (d * (d + 1) / 2)) := by
  classical
  let S := spanning d k
  let T := S.filter fun b => ¬ ∃ v ≠ 0, NormalCyclicFourBadDirection b v
  let U := (univ : Finset (Idx d → Fin k → ZMod 2)).filter fun b =>
    ∃ v ≠ 0, NormalCyclicFourBadDirection b v
  let Y := classesWith (fun G => ¬ HasNormalCyclicFourOutsideFrattini G) (2 ^ (d + k))
  have hsub : S \ T ⊆ U := by
    intro b hb
    obtain ⟨hs, ht⟩ := mem_sdiff.mp hb
    have hbad : ∃ v ≠ 0, NormalCyclicFourBadDirection b v := by
      by_contra hgood
      exact ht (mem_filter.mpr ⟨hs, hgood⟩)
    exact mem_filter.mpr ⟨mem_univ _, hbad⟩
  have hclasses : (↑(T.image (hclass d k)) : Set _) ⊆ Y := by
    intro z hz
    obtain ⟨b, hb, rfl⟩ := mem_image.mp (mem_coe.mp hz)
    exact ⟨FiniteGrp.of (HG b), ⟨card_HG b, fun h =>
      (mem_filter.mp hb).2 (normal_cyclic_four_direction_of_chart b h)⟩, rfl⟩
  have hcount : #T ≤ glCard d * glCard k * Y.ncard := by
    apply (card_le_mul_card_image (f := hclass d k) _ _ ?_).trans (Nat.mul_le_mul_left _ ?_)
    · intro z hz
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hz
      exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
        (card_fiber_le d k b (mem_filter.mp hb).1)
    · rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hclasses (classesWith_finite _ _)
  have htotal : #(univ : Finset (Idx d → Fin k → ZMod 2)) = 2 ^ (k * (d * (d + 1) / 2)) := by
    rw [← card_idx, card_univ, Fintype.card_pi]
    simp [prod_const, ← pow_mul]
  have hnon := card_not_spanning_le d k
  rw [card_idx] at hnon
  calc
    _ = #S + #((univ : Finset (Idx d → Fin k → ZMod 2)) \ S) := by
      rw [add_comm #S, card_sdiff_add_card_eq_card (subset_univ _), htotal]
    _ = #T + #(S \ T) + #((univ : Finset (Idx d → Fin k → ZMod 2)) \ S) := by
      rw [add_comm #T, card_sdiff_add_card_eq_card (filter_subset _ _)]
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add hcount
      ((card_le_card hsub).trans (card_normalCyclicFour_bad_families_le d k))) hnon

/-- Evaluate the restricted chart lower bound using the exact orbit factors. -/
def normalCyclicFourFreeLowerEval (m : ℕ) : ℕ :=
  (range (m + 1)).sup fun d =>
    let k := m - d
    let D := d * (d + 1) / 2
    (2 ^ (k * D) - ((2 ^ d - 1) * 2 ^ (k * (D - d) + k + (d - 1)) +
      2 ^ k * 2 ^ ((k - 1) * D))) / (glCard d * glCard k)

/-- The evaluated lower bound counts only groups outside the cyclic
order-four replacement family. -/
theorem normalCyclicFourFreeLowerEval_le (m : ℕ) :
    normalCyclicFourFreeLowerEval m ≤
      gWith (fun G => ¬ HasNormalCyclicFourOutsideFrattini G) (2 ^ m) := by
  unfold normalCyclicFourFreeLowerEval
  apply Finset.sup_le
  intro d hd
  let k := m - d
  let D := d * (d + 1) / 2
  have hdk : d + k = m := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hd))
  have hgl (j : ℕ) : 0 < glCard j := by
    unfold glCard
    exact prod_pos fun i _ => Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide) i.isLt)
  have h := normal_cyclic_four_free_chart_count d k
  rw [hdk] at h
  have hsub : 2 ^ (k * D) - ((2 ^ d - 1) * 2 ^ (k * (D - d) + k + (d - 1)) +
      2 ^ k * 2 ^ ((k - 1) * D)) ≤ glCard d * glCard k *
        gWith (fun G => ¬ HasNormalCyclicFourOutsideFrattini G) (2 ^ m) :=
    Nat.sub_le_iff_le_add.mpr (by simpa only [D, add_assoc] using h)
  exact (Nat.div_le_div_right hsub).trans_eq (Nat.mul_div_cancel_left _ (Nat.mul_pos (hgl d) (hgl k)))

/-- At least half of the charts may be retained when the two dimension
conditions make each discarded family at most a quarter of all charts. -/
theorem normal_cyclic_four_free_higman_half {d k : ℕ} (hd : 4 ≤ d) (hk : 3 ≤ k)
    (hD : k + 2 ≤ d * (d + 1) / 2) :
    2 ^ (k * (d * (d + 1) / 2)) ≤ 2 * (2 ^ (d * d) * 2 ^ (k * k) *
      gWith (fun G => ¬ HasNormalCyclicFourOutsideFrattini G) (2 ^ (d + k))) := by
  let D := d * (d + 1) / 2
  let B := gWith (fun G => ¬ HasNormalCyclicFourOutsideFrattini G) (2 ^ (d + k))
  have hdD : d ≤ D := by
    dsimp [D]
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (Nat.mul_le_mul_left d (by omega))
  have hmul : k * (D - d) + k * d = k * D := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hdD]
  have hgap : 2 * d + 1 ≤ k * (d - 1) := by
    have h := Nat.mul_le_mul_right (d - 1) hk
    omega
  have hdk : k * (d - 1) + k = k * d := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  let J := (2 ^ d - 1) * 2 ^ (k * (D - d) + k + (d - 1))
  let K := 2 ^ k * 2 ^ ((k - 1) * D)
  have hJ : 4 * J ≤ 2 ^ (k * D) := by
    refine (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (Nat.sub_le (2 ^ d) 1))).trans ?_
    rw [show 4 = 2 ^ 2 by decide, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right Nat.two_pos (by omega)
  have hks : (k - 1) * D + D = k * D := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have hK : 4 * K ≤ 2 ^ (k * D) := by
    change 2 ^ 2 * (2 ^ k * 2 ^ ((k - 1) * D)) ≤ _
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right Nat.two_pos (by omega)
  have hcount : 2 ^ (k * D) ≤ glCard d * glCard k * B + J + K :=
    normal_cyclic_four_free_chart_count d k
  have hhalf : 2 ^ (k * D) ≤ 2 * (glCard d * glCard k * B) := by omega
  exact hhalf.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (glCard_le d) (glCard_le k))))

private theorem restricted_higman_exponent_le {m d k D : ℕ} (hm : m = d + k)
    (hDd : D * 2 = d * (d + 1))
    (h : higmanExponent m ≤ k * D - 1 - d * d - k * k) (hd : 4 ≤ d) (hk : 3 ≤ k)
    (hD : k + 2 ≤ D) :
    (2 : ℝ) ^ higmanExponent m ≤ gWith (fun G => ¬ HasNormalCyclicFourOutsideFrattini G) (2 ^ m) := by
  have hDdef : d * (d + 1) / 2 = D := by omega
  have hnat := normal_cyclic_four_free_higman_half hd hk (hDdef ▸ hD)
  rw [hDdef, ← hm] at hnat
  let B := gWith (fun G => ¬ HasNormalCyclicFourOutsideFrattini G) (2 ^ m)
  have hreal : (2 : ℝ) ^ (k * D) ≤ 2 * (2 ^ (d * d) * 2 ^ (k * k) * B) := by exact_mod_cast hnat
  have hexp : ((k * D : ℕ) : ℝ) - ((1 + d * d + k * k : ℕ) : ℝ) = k * D - 1 - d * d - k * k := by
    push_cast
    ring
  calc
    _ ≤ (2 : ℝ) ^ ((k * D : ℝ) - 1 - d * d - k * k) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h
    _ = (2 : ℝ) ^ (k * D) / 2 ^ (1 + d * d + k * k) := by
      rw [← hexp, Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_natCast]
    _ ≤ (B : ℝ) := by
      rw [div_le_iff₀ (by positivity), pow_add, pow_add, pow_one]
      nlinarith only [hreal]

/-- Higman's lower bound holds even after removing the binary groups used by
the cyclic order-four replacement. -/
theorem higman_lower_bound_outside_normal_cyclic_four {m : ℕ} (hm : 7 ≤ m) :
    (2 : ℝ) ^ higmanExponent m ≤ gWith (fun G => ¬ HasNormalCyclicFourOutsideFrattini G) (2 ^ m) := by
  obtain ⟨t, ht | ht | ht⟩ : ∃ t, m = 3 * t + 3 ∨ m = 3 * t + 1 ∨ m = 3 * t + 2 :=
    ⟨(m - 1) / 3, by omega⟩
  · have ht2 : 2 ≤ t := by omega
    refine restricted_higman_exponent_le (d := 2 * t + 1) (k := t + 2) (D := (2 * t + 1) * (t + 1))
      (by omega) (by ring) ?_ (by omega) (by omega) (by nlinarith)
    have htr : (2 : ℝ) ≤ t := by exact_mod_cast ht2
    rw [ht, higmanExponent]
    push_cast
    nlinarith
  · have ht2 : 2 ≤ t := by omega
    refine restricted_higman_exponent_le (d := 2 * t) (k := t + 1) (D := t * (2 * t + 1))
      (by omega) (by ring) ?_ (by omega) (by omega) (by nlinarith)
    have htr : (2 : ℝ) ≤ t := by exact_mod_cast ht2
    rw [ht, higmanExponent]
    push_cast
    nlinarith
  · have ht2 : 2 ≤ t := by omega
    refine restricted_higman_exponent_le (d := 2 * t + 1) (k := t + 1) (D := (2 * t + 1) * (t + 1))
      (by omega) (by ring) ?_ (by omega) (by omega) (by nlinarith)
    have htr : (2 : ℝ) ≤ t := by exact_mod_cast ht2
    rw [ht, higmanExponent]
    push_cast
    nlinarith

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.higman_lower_bound_outside_normal_cyclic_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.higman_lower_bound_outside_normal_cyclic_four

/-- info: 'Erdos1160.Higman.normalCyclicFourFreeLowerEval_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.normalCyclicFourFreeLowerEval_le
