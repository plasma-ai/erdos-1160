module

public import Erdos1160.RankFiveFourTwoThreeLineMark
import Erdos1160.RankFiveMixedSixteenInversionCount
import Mathlib.Tactic.Group

/-!
# The invariant subgroups on the two sides of the mixed action split
-/

@[expose] public section

namespace Erdos1160.FourTwoThree

local notation "𝔽" => ZMod 2
local notation "N" => InversionFourTwoThreeKernel
local notation "Q" => RankFiveInversionBinaryQuotient
local notation "B" => Multiplicative (Fin 3 → 𝔽)
local notation "C" => Multiplicative (Fin 2 → 𝔽)

def lineProjection : N →* B := AddMonoidHom.toMultiplicative
  { toFun := fun z => ![ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) z.1, z.2 1, z.2 2]
    map_zero' := by ext i; fin_cases i <;> rfl
    map_add' := by
      intro x y
      ext i
      fin_cases i
      · exact map_add (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) _ _
      all_goals rfl }

def lineInclusion : C →* N := AddMonoidHom.toMultiplicative
  { toFun := fun v => (doubleBit (v 0), ![v 1,0,0])
    map_zero' := by
      apply Prod.ext
      · rfl
      · ext i; fin_cases i <;> rfl
    map_add' := by
      intro a b
      apply Prod.ext
      · exact map_add doubleBit _ _
      · ext i; fin_cases i <;> rfl }

theorem lineProjection_surjective : Function.Surjective lineProjection := by decide +kernel
theorem lineInclusion_injective : Function.Injective lineInclusion := by decide +kernel

theorem lineProjection_inclusion : ∀ c : C, lineProjection (lineInclusion c) = 1 := by decide +kernel

theorem lineProjection_ker : lineProjection.ker = lineInclusion.range := by
  ext z
  exact (by decide +kernel : ∀ x : N, lineProjection x = 1 ↔ ∃ c : C, lineInclusion c = x) z

private def l : N := squareInclusion (Multiplicative.ofAdd 1)
private def m : N := Multiplicative.ofAdd (0,Pi.single 0 1)

private theorem line_four : ∀ z : N, lineProjection z = 1 → z = 1 ∨ z = l ∨ z = m ∨ z = l*m := by
  decide +kernel

private theorem squareProjection_eq_one_iff : ∀ z : N, squareProjection z = 1 ↔ z = 1 ∨ z = l := by
  decide +kernel

private theorem square_one_of_line : ∀ z : N, lineProjection z = 1 → z = z⁻¹ := by decide +kernel

private theorem fix_line_of {α : MulAut N} (h : α m = m) (z : N) (hz : lineProjection z = 1) :
    α z = z := by
  rcases line_four z hz with rfl | rfl | rfl | rfl
  · exact map_one _
  · exact aut_fix_squareInclusion _ _
  · exact h
  · rw [map_mul,h,show α l = l from aut_fix_squareInclusion _ _]

private theorem fix_m_of {α : MulAut N} {t : N} (ht : t = m ∨ t = l*m) (h : α t = t) : α m = m := by
  rcases ht with rfl | rfl
  · exact h
  · rw [map_mul,show α l = l from aut_fix_squareInclusion _ _] at h
    exact mul_left_cancel h

/-- A common line in the projected action lifts to a plane fixed pointwise whenever it moves. -/
theorem fixes_line_of_nonflat (φ : Q →* MulAut N)
    (hproj : ∀ q z, lineProjection (φ q z) = lineProjection z)
    (hn : ¬ ∀ q z, squareProjection (φ q z) = squareProjection z) :
    ∀ q c, φ q (lineInclusion c) = lineInclusion c := by
  classical
  push Not at hn
  obtain ⟨a,x,hn⟩ := hn
  let τ := φ a
  let t := τ x / x
  have ht : lineProjection t = 1 := by rw [show t = τ x / x from rfl,map_div,hproj,div_self']
  have hπ : squareProjection t ≠ 1 := by
    intro he
    apply hn
    change squareProjection (τ x / x) = 1 at he
    rw [map_div] at he
    exact div_eq_one.mp he
  have hnot := (squareProjection_eq_one_iff t).not.mp hπ
  have hors : t = m ∨ t = l*m := ((line_four t ht).resolve_left fun h => hnot (Or.inl h)).resolve_left
    fun h => hnot (Or.inr h)
  have hτ : τ (τ x) = x := congrArg (fun f : MulAut N => f x) (show τ * τ = 1 by
    rw [show τ = φ a from rfl,← map_mul,← pow_two,rankFiveInversionBinaryQuotient_square,map_one])
  have hf : τ t = t := by
    change τ (τ x / x) = t
    rw [map_div,hτ]
    exact (inv_div _ _).symm.trans (square_one_of_line t ht).symm
  have hτm := fix_m_of hors hf
  intro b c
  let g := φ b
  let k := g x / x
  have hk : lineProjection k = 1 := by rw [show k = g x / x from rfl,map_div,hproj,div_self']
  have hx : g x = k*x := (div_mul_cancel _ _).symm
  have hcomm : g (τ x) = τ (g x) := congrArg (fun f : MulAut N => f x) ((Commute.all b a).map φ).eq
  have hgt : g t = t := by
    change g (τ x / x) = τ x / x
    rw [map_div,hcomm,hx,map_mul,fix_line_of hτm k hk]
    exact mul_div_mul_left_eq_div _ _ _
  exact fix_line_of (fix_m_of hors hgt) (lineInclusion c) (lineProjection_inclusion c)

/-- A suitable marking realizes one flat four-parameter action or one nonflat six-parameter action. -/
theorem exists_kernelShear_split {E : Type} [Group E] [Finite E] (hE : IsPGroup 2 E)
    (S : GroupExtension N E Q) (hΦ : S.inl.range = frattini E) :
    ∃ T : GroupExtension N E Q, T.inl.range = frattini E ∧
      (T.quotientActionOfCommKernel.range ≤ flatAction.range ∨
        (¬ ∀ q z, squareProjection (T.quotientActionOfCommKernel q z) = squareProjection z) ∧
        T.quotientActionOfCommKernel.range ≤
          (abelianKernelShearAction lineProjection lineInclusion lineProjection_inclusion).range) := by
  classical
  obtain ⟨T,hT,ht⟩ := exists_singleLineMarking hE S hΦ
  let φ := T.quotientActionOfCommKernel
  refine ⟨T,hT,?_⟩
  by_cases h : ∀ q z, squareProjection (φ q z) = squareProjection z
  · exact Or.inl fun _ ⟨q,hq⟩ => hq ▸ mem_flatAction_range (φ q) (h q)
  have hproj (q z) : lineProjection (φ q z) = lineProjection z := by
    apply Multiplicative.toAdd.injective
    ext i
    fin_cases i
    · exact parity_aut _ _
    · exact ht q z 1 (by decide)
    · exact ht q z 2 (by decide)
  refine Or.inr ⟨h,fun _ ⟨q,hq⟩ => hq ▸ ?_⟩
  exact mem_abelianKernelShearAction_range _ _ lineProjection_inclusion lineProjection_surjective
    lineInclusion_injective lineProjection_ker (φ q) (fixes_line_of_nonflat φ hproj h q) (hproj q)

end Erdos1160.FourTwoThree
