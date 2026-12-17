module

public import Erdos1160.ActiveSwapFixedSquare
public import Erdos1160.FrattiniQuotientStructure

import Erdos1160.OrderThreeExtensionCount
import all Erdos1160.CoupledActiveExtension
import Mathlib.Tactic.Group

/-!
# A common fixed subgroup in a Frattini chart

If every nontrivial lift action has the same fixed subgroup, the lift
squares and swaps lie in it. The resulting elementary abelian quotient
then forces that subgroup to be the whole Frattini kernel.
-/

@[expose] public section

open GroupExtension Subgroup

namespace Erdos1160

private theorem chart_swap {N E Q : Type*} [Group N] [Group E] [CommGroup Q]
    (S : GroupExtension N E Q) (x y : E) :
    ∃ b : N, y * x = S.inl b * (x * y) := by
  have hk : y * x * (x * y)⁻¹ ∈ S.rightHom.ker := by
    change S.rightHom (y * x * (x * y)⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [mul_comm (S.rightHom y) (S.rightHom x), mul_inv_cancel]
  obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hk)
  exact ⟨b, by rw [hb, inv_mul_cancel_right]⟩

private theorem commute_mapped_list_prod {G ι : Type*} [Group G] (X : ι → G) (u : G)
    (h : ∀ i, Commute u (X i)) (w : List ι) : Commute u (w.map X).prod := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h a).mul_right ih

/-- A common fixed subgroup of the nontrivial actions in an elementary
Frattini chart is the entire kernel. -/
theorem common_fixed_subgroup_eq_top_of_frattini_chart {N E Q ι : Type*}
    [CommGroup N] [Group E] [Finite E] [CommGroup Q] [LT ι]
    (S : GroupExtension N E Q) (x : ι → E) (W : Subgroup N)
    (hE : IsPGroup 2 E) (hΦ : S.inl.range = frattini E)
    (hN2 : ∀ b : N, b ^ 2 = 1) (hQ : ∀ q : Q, q ^ 2 = 1)
    (hchart : Function.Bijective (elementaryExtensionWord S x))
    (hfix : ∀ i, S.conjAct (x i) = 1 ∨ ∀ b : N, b ∈ W ↔ S.conjAct (x i) b = b)
    (hex : ∃ i, S.conjAct (x i) ≠ 1) : W = ⊤ := by
  classical
  obtain ⟨j₀, hj₀⟩ := hex
  have hW (i : ι) (hi : S.conjAct (x i) ≠ 1) (b : N) :
      b ∈ W ↔ S.conjAct (x i) b = b := (hfix i).resolve_left hi b
  have hw (i : ι) (b : N) (hb : b ∈ W) : S.conjAct (x i) b = b := by
    rcases hfix i with hi | hi
    · rw [hi, MulAut.one_apply]
    · exact (hi b).mp hb
  have hkerAction (a : N) : S.conjAct (S.inl a) = 1 := by
    rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, S.rightHom_inl, map_one]
  have hsquare (i : ι) : ∃ a : N, x i ^ 2 = S.inl a := by
    have hk : x i ^ 2 ∈ S.rightHom.ker := by
      change S.rightHom (x i ^ 2) = 1
      rw [map_pow, hQ]
    obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hk)
    exact ⟨a, ha.symm⟩
  choose a ha using hsquare
  have haW (i : ι) : a i ∈ W := by
    by_cases hi : S.conjAct (x i) = 1
    · obtain ⟨b, hb⟩ := chart_swap S (x j₀) (x i)
      have h := activePairRelation_of_lifts S (x j₀) (x i) (S.conjAct (x j₀)) rfl hi (a i) b (ha i) hb
      change S.conjAct (x j₀) (a i) * (a i)⁻¹ * b ^ 2 = 1 at h
      rw [hN2, mul_one, mul_inv_eq_one] at h
      exact (hW j₀ hj₀ _).mpr h
    · exact (hW i hi _).mpr (fixed_square_of_active_lift S (x i) (a i) (ha i))
  have hactive (i j : ι) (hi : S.conjAct (x i) ≠ 1) (b : N)
      (hb : x j * x i = S.inl b * (x i * x j)) : b ∈ W :=
    (hW i hi b).mpr (activeSwap_fixed_of_fixed_square S (x i) (x j) (a i) b
      (ha i) (hw j (a i) (haW i)) hb (hN2 b))
  have hpassive (i j : ι) (hi : S.conjAct (x i) = 1) (hj : S.conjAct (x j) = 1)
      (b : N) (hb : x j * x i = S.inl b * (x i * x j)) : b ∈ W :=
    (hW j₀ hj₀ b).mpr (fixed_swap_of_passive_lifts S (x j₀) (x i) (x j) hi hj b hb)
  let H := W.map S.inl
  have hcentral : H ≤ center E := by
    rintro _ ⟨b, hb, rfl⟩
    have hword (w : List ι) : S.conjAct ((w.map x).prod) b = b := by
      induction w with
      | nil => simp
      | cons i w ih =>
        simp only [List.map_cons, List.prod_cons, map_mul, MulAut.mul_apply, ih, hw i b hb]
    apply mem_center_iff.mpr
    intro g
    obtain ⟨⟨c, w⟩, rfl⟩ := hchart.2 g
    have hact : S.conjAct (elementaryExtensionWord S x (c, w)) b = b := by
      simp only [elementaryExtensionWord, map_mul, hkerAction c, one_mul, hword w.val]
    have hc := S.inl_conjAct_comm (e := elementaryExtensionWord S x (c, w)) (n := b)
    rw [hact] at hc
    exact (eq_mul_inv_iff_mul_eq.mp hc).symm
  let : H.Normal := normal_of_le_center hcentral
  let q := QuotientGroup.mk' H
  have hkill (b : N) (hb : b ∈ W) : q (S.inl b) = 1 :=
    (QuotientGroup.eq_one_iff (N := H) (S.inl b)).mpr ⟨b, hb, rfl⟩
  have hq2 (i : ι) : q (x i) ^ 2 = 1 := by rw [← map_pow, ha, hkill _ (haW i)]
  have hqswap (i j : ι) (b : N) (hWb : b ∈ W)
      (hb : x j * x i = S.inl b * (x i * x j)) : Commute (q (x i)) (q (x j)) := by
    have h := congrArg q hb
    rw [map_mul, map_mul, hkill _ hWb, one_mul, map_mul] at h
    exact h.symm
  have hqcomm (i j : ι) : Commute (q (x i)) (q (x j)) := by
    by_cases hi : S.conjAct (x i) = 1
    · by_cases hj : S.conjAct (x j) = 1
      · obtain ⟨b, hb⟩ := chart_swap S (x i) (x j)
        exact hqswap i j b (hpassive i j hi hj b hb) hb
      · obtain ⟨b, hb⟩ := chart_swap S (x j) (x i)
        exact (hqswap j i b (hactive j i hj b hb) hb).symm
    · obtain ⟨b, hb⟩ := chart_swap S (x i) (x j)
      exact hqswap i j b (hactive i j hi b hb) hb
  have hinv (b : N) : b⁻¹ = b :=
    inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using hN2 b)
  have hdev (i : ι) (b : N) : S.conjAct (x i) b * b⁻¹ ∈ W := by
    by_cases hi : S.conjAct (x i) = 1
    · simpa only [hi, MulAut.one_apply, mul_inv_cancel] using W.one_mem
    · apply (hW i hi _).mpr
      have h2 : (S.conjAct (x i)) ^ 2 = 1 := by
        rw [← map_pow, ha, hkerAction]
      have h2b : S.conjAct (x i) (S.conjAct (x i) b) = b := by
        simpa only [pow_two, MulAut.mul_apply, MulAut.one_apply] using DFunLike.congr_fun h2 b
      rw [map_mul, map_inv, h2b, hinv (S.conjAct (x i) b), hinv b, mul_comm]
  have hqinlcomm (b : N) (i : ι) : Commute (q (S.inl b)) (q (x i)) := by
    have hdev' := hkill _ (hdev i b)
    rw [map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one] at hdev'
    have hm := S.inl_conjAct_comm (e := x i) (n := b)
    have hm' := congrArg q (eq_mul_inv_iff_mul_eq.mp hm)
    show q (S.inl b) * q (x i) = q (x i) * q (S.inl b)
    simpa only [map_mul, hdev'] using hm'
  let v (i : ι) := q (x i)
  have hwordsq (w : List ι) : ((w.map v).prod) ^ 2 = 1 := by
    induction w with
    | nil => simp
    | cons i w ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [(commute_mapped_list_prod v (v i) (hqcomm i) w).mul_pow, hq2 i, ih, one_mul]
  have hsq (g : E) : q g ^ 2 = 1 := by
    obtain ⟨⟨b, w⟩, rfl⟩ := hchart.2 g
    change (q (S.inl b * (w.val.map x).prod)) ^ 2 = 1
    rw [map_mul, map_list_prod, List.map_map]
    change (q (S.inl b) * (w.val.map v).prod) ^ 2 = 1
    rw [(commute_mapped_list_prod v (q (S.inl b)) (hqinlcomm b) w.val).mul_pow,
      hwordsq w.val, mul_one, ← map_pow, ← map_pow, hN2, map_one, map_one]
  have hqinv (g : E) : (q g)⁻¹ = q g :=
    inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using hsq g)
  have hcomm (g h : E) : Commute (q g) (q h) := by
    have hh := hqinv (g * h)
    rw [map_mul, mul_inv_rev, hqinv g, hqinv h] at hh
    exact hh.symm
  have hsub := exponentTwoLayer_top_le_ker q hcomm hsq
  rw [exponentTwoLayer_top_eq_frattini hE, ← hΦ] at hsub
  apply top_unique
  intro b _
  have hb := hsub (show S.inl b ∈ S.inl.range from ⟨b, rfl⟩)
  change q (S.inl b) = 1 at hb
  obtain ⟨c, hc, hcb⟩ := (QuotientGroup.eq_one_iff (N := H) (S.inl b)).mp hb
  exact (S.inl_injective hcb) ▸ hc

end Erdos1160

/-- info: 'Erdos1160.common_fixed_subgroup_eq_top_of_frattini_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.common_fixed_subgroup_eq_top_of_frattini_chart
