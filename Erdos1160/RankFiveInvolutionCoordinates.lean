module

public import Erdos1160.RankFiveThirtyTwoLineChart
public import Erdos1160.RankFivePivotProfiles
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Binary involutions with two independent deviations in dimension five
-/

@[expose] public section

namespace Erdos1160

private abbrev F := ZMod 2
private abbrev V := Fin 5 → F
private abbrev X := (F × F) × (F × F) × F

private theorem binary_cases (a : F) : a = 0 ∨ a = 1 :=
  (by decide +kernel : ∀ c : F, c = 0 ∨ c = 1) a

private theorem pair_indep {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v)
    (a b : F) (h : a • u + b • v = 0) : a = 0 ∧ b = 0 := by
  rcases binary_cases a with rfl | rfl <;> rcases binary_cases b with rfl | rfl
  · exact ⟨rfl,rfl⟩
  · exact (hv (by simpa using h)).elim
  · exact (hu (by simpa using h)).elim
  · simp only [one_smul] at h
    exact (huv ((eq_neg_of_add_eq_zero_left h).trans (by ext i; exact CharTwo.neg_eq _))).elim

/-- Independent deviations of an involution give double-transposition coordinates. -/
theorem exists_rankFivePivot_coordinates (A : MulAut RankFiveThirtyTwoLineKernel)
    (hA : ∀ x, A (A x) = x) (u v : Fin 5 → ZMod 2)
    (hu : rankFiveThirtyTwoDeviation A u ≠ 0) (hv : rankFiveThirtyTwoDeviation A v ≠ 0)
    (huv : rankFiveThirtyTwoDeviation A u ≠ rankFiveThirtyTwoDeviation A v) :
    ∃ e : RankFivePivotKernel ≃* RankFiveThirtyTwoLineKernel,
      ∀ x, A (e x) = e (rankFivePivot x) := by
  let D := rankFiveThirtyTwoDeviation A
  let T := rankFiveThirtyTwoLinearAction A
  have hT (z : V) : T z = D z + z := by change _ = T z - z + z; rw [sub_add_cancel]
  have hD (z : V) : D (D z) = 0 := by
    change T (T z - z) - (T z - z) = 0
    rw [map_sub, show T (T z) = z from hA (Multiplicative.ofAdd z)]
    ext i
    change (z i - T z i) - (T z i - z i) = 0
    rw [CharTwo.sub_eq_add,CharTwo.sub_eq_add,CharTwo.sub_eq_add,add_comm (T z i) (z i),CharTwo.add_self_eq_zero]
  have hle : D.range ≤ D.ker := by
    rintro _ ⟨z,rfl⟩
    exact hD z
  have hstrict : D.range < D.ker := by
    apply Submodule.lt_of_le_of_finrank_lt_finrank hle
    have hdim := D.finrank_range_add_finrank_ker
    have hmono := Submodule.finrank_mono hle
    have hV : Module.finrank F V = 5 := by simp
    rw [hV] at hdim
    omega
  obtain ⟨w,hw,hout⟩ := IsConcreteLE.exists_of_lt hstrict
  have hw0 : D w = 0 := hw
  let left : X →ₗ[F] F × F := LinearMap.fst _ _ _
  let right : X →ₗ[F] (F × F) × F := LinearMap.snd _ _ _
  let mid := (LinearMap.fst F (F × F) F).comp right
  let a := (LinearMap.fst F F F).comp left
  let b := (LinearMap.snd F F F).comp left
  let c := (LinearMap.fst F F F).comp mid
  let d := (LinearMap.snd F F F).comp mid
  let e := (LinearMap.snd F (F × F) F).comp right
  let f : X →ₗ[F] V := (a+c).smulRight u + (b+d).smulRight v +
    c.smulRight (D u) + d.smulRight (D v) + e.smulRight w
  have hread (a b c d e : F) : f ((a,b),(c,d),e) =
      (a+c) • u + (b+d) • v + c • D u + d • D v + e • w := rfl
  have hdev (a b c d e : F) : D (f ((a,b),(c,d),e)) = (a+c) • D u + (b+d) • D v := by
    rw [hread]
    simp only [map_add,map_smul,hD,hw0,smul_zero,add_zero]
  have hinj : Function.Injective f := by
    apply (LinearMap.ker_eq_bot).mp
    apply eq_bot_iff.mpr
    rintro ⟨⟨a,b⟩,⟨c,d⟩,e⟩ he
    change f ((a,b),(c,d),e) = 0 at he
    have h := hdev a b c d e
    rw [he,map_zero] at h
    obtain ⟨hac,hbd⟩ := pair_indep hu hv huv _ _ h.symm
    simp only [hread,hac,hbd,zero_smul,zero_add] at he
    have he0 : e = 0 := by
      rcases binary_cases e with h | h
      · exact h
      · rw [h,one_smul] at he
        apply (hout ?_).elim
        rw [eq_neg_of_add_eq_zero_left ((add_comm _ _).trans he)]
        exact D.range.neg_mem (D.range.add_mem (D.range.smul_mem _ ⟨u,rfl⟩) (D.range.smul_mem _ ⟨v,rfl⟩))
    rw [he0,zero_smul,add_zero] at he
    obtain ⟨hc,hd⟩ := pair_indep hu hv huv _ _ he
    subst c; subst d; subst e
    simp only [add_zero] at hac hbd
    subst a; subst b
    rfl
  have hcard : Fintype.card X = Fintype.card V := by simp [X,V,F,Fintype.card_prod]
  let L := LinearEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj,hcard⟩)
  refine ⟨L.toAddEquiv.toMultiplicative, ?_⟩
  rintro ⟨⟨a,b⟩,⟨c,d⟩,e⟩
  change T (f ((a,b),(c,d),e)) = f ((c,d),(a,b),e)
  rw [hT,hdev,hread,hread]
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring_nf
  simp [show (2 : ZMod 2) = 0 by decide]

end Erdos1160

/-- info: 'Erdos1160.exists_rankFivePivot_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_rankFivePivot_coordinates
