module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The common image of four-dimensional Frattini deviations

If the square coefficients span the kernel and satisfy the square-deviation
relations, then pairwise products of zero force every deviation image into
one line.
-/

@[expose] public section

open Submodule

namespace Erdos1160

/-- In dimension four, deviations with pairwise zero products have a common
image of dimension at most one under the square-deviation relations. -/
theorem common_line_of_four_dimensional_square_deviations
    {K V ι : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (hdim : Module.finrank K V = 4)
    (D : ι → V →ₗ[K] V) (s : ι → V) (hspan : span K (Set.range s) = ⊤)
    (hprod : ∀ x y v, D x (D y v) = 0) (hfix : ∀ x, D x (s x) = 0)
    (hdeviation : ∀ x y, D y (s x) ∈ LinearMap.range (D x)) :
    ∃ L : Submodule K V, Module.finrank K L ≤ 1 ∧ ∀ x, LinearMap.range (D x) ≤ L := by
  let W : Submodule K V := ⨅ x, LinearMap.ker (D x)
  have hWker (x : ι) : W ≤ LinearMap.ker (D x) := iInf_le _ x
  have hRangeW (x : ι) : LinearMap.range (D x) ≤ W := by
    rintro _ ⟨v, rfl⟩
    exact (Submodule.mem_iInf _).mpr fun y => LinearMap.mem_ker.mpr (hprod y x v)
  by_cases hWsmall : Module.finrank K W ≤ 1
  · exact ⟨W, hWsmall, hRangeW⟩
  by_cases hWtop : W = ⊤
  · refine ⟨⊥, by simp, fun x => ?_⟩
    have hker : LinearMap.ker (D x) = ⊤ := top_unique (hWtop ▸ hWker x)
    rw [LinearMap.ker_eq_top.mp hker, LinearMap.range_zero]
  have hs_out (U : Submodule K V) (hU : U ≠ ⊤) : ∃ x, s x ∉ U := by
    by_contra! hall
    apply hU
    apply top_unique
    rw [← hspan]
    exact span_le.mpr (Set.range_subset_iff.mpr hall)
  have hnonzero (x : ι) (hx : s x ∉ W) : D x ≠ 0 := by
    intro he
    apply hx
    apply (Submodule.mem_iInf _).mpr
    intro y
    obtain ⟨v, hv⟩ := hdeviation x y
    rw [he, LinearMap.zero_apply] at hv
    exact LinearMap.mem_ker.mpr hv.symm
  have hSpanKer (x : ι) : W ⊔ span K {s x} ≤ LinearMap.ker (D x) :=
    sup_le (hWker x) ((span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr (hfix x)))
  obtain ⟨x, hx⟩ := hs_out W hWtop
  let A := W ⊔ span K {s x}
  have hArank : Module.finrank K A = Module.finrank K W + 1 := finrank_sup_span_singleton hx
  have hAproper : A ≠ ⊤ := by
    intro he
    apply hnonzero x hx
    exact LinearMap.ker_eq_top.mp (top_unique (he ▸ hSpanKer x))
  have hAlt : Module.finrank K A < 4 := by
    have h := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_top hAproper)
    rwa [finrank_top, hdim] at h
  have hWrank : Module.finrank K W = 2 := by omega
  obtain ⟨y, hy⟩ := hs_out A hAproper
  have hWA : W ≤ A := le_sup_left
  have hyW : s y ∉ W := fun hy' => hy (hWA hy')
  let B := A ⊔ span K {s y}
  have hBtop : B = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hBrank : Module.finrank K B = Module.finrank K A + 1 := finrank_sup_span_singleton hy
    omega
  have hsmall_range (z : ι) (hz : s z ∉ W) : Module.finrank K (LinearMap.range (D z)) ≤ 1 := by
    have h₁ : Module.finrank K (W ⊔ span K {s z} : Submodule K V) = Module.finrank K W + 1 :=
      finrank_sup_span_singleton hz
    have h₂ := Submodule.finrank_mono (hSpanKer z)
    have h₃ := (D z).finrank_range_add_finrank_ker
    omega
  have hcross : D y (s x) ≠ 0 := by
    intro hc
    have hb : B ≤ LinearMap.ker (D y) :=
      sup_le (sup_le (hWker y) ((span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr hc)))
        ((span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr (hfix y)))
    exact hnonzero y hyW (LinearMap.ker_eq_top.mp (top_unique (hBtop ▸ hb)))
  let L := span K {D y (s x)}
  have hLrank : Module.finrank K L = 1 := finrank_span_singleton hcross
  have hLx : L = LinearMap.range (D x) :=
    Submodule.eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr (hdeviation x y))
      (hLrank ▸ hsmall_range x hx)
  have hLy : L = LinearMap.range (D y) :=
    Submodule.eq_of_le_of_finrank_le
      ((span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_range_self (D y) (s x)))
      (hLrank ▸ hsmall_range y hyW)
  refine ⟨L, hLrank.le, fun z => ?_⟩
  have hWz : W ≤ L.comap (D z) := by
    intro v hv
    change D z v ∈ L
    rw [LinearMap.mem_ker.mp (hWker z hv)]
    exact L.zero_mem
  have hxz : D z (s x) ∈ L := hLx ▸ hdeviation x z
  have hyz : D z (s y) ∈ L := hLy ▸ hdeviation y z
  have hb : B ≤ L.comap (D z) :=
    sup_le (sup_le hWz ((span_singleton_le_iff_mem _ _).mpr hxz))
      ((span_singleton_le_iff_mem _ _).mpr hyz)
  rw [hBtop] at hb
  rintro _ ⟨v, rfl⟩
  exact hb (Submodule.mem_top : v ∈ (⊤ : Submodule K V))

end Erdos1160

/-- info: 'Erdos1160.common_line_of_four_dimensional_square_deviations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.common_line_of_four_dimensional_square_deviations
