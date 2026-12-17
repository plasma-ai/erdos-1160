module

public import Erdos1160.FrattiniExtensionQuotientAction
public import Erdos1160.RankFiveFourTwoThreeInversionCount
import Erdos1160.ElementaryFrattiniSquareAction
import Mathlib.Data.Fin.VecNotation

/-!
# Projection of the rank-five action modulo the kernel squares
-/

@[expose] public section

namespace Erdos1160.FourTwoThree

local notation "N" => InversionFourTwoThreeKernel
local notation "V" => ElementaryFrattiniSixteenKernel
local notation "Q" => RankFiveInversionBinaryQuotient

def squareProjection : N →* V := AddMonoidHom.toMultiplicative
  { toFun := fun z => ![ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) z.1, z.2 0, z.2 1, z.2 2]
    map_zero' := by ext i; fin_cases i <;> rfl
    map_add' := by
      intro x y
      ext i
      fin_cases i
      · exact map_add (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) _ _
      all_goals rfl }

theorem squareProjection_surjective : Function.Surjective squareProjection := by
  intro v
  let z : N := Multiplicative.ofAdd (v.toAdd 0 |>.val, ![v.toAdd 1, v.toAdd 2, v.toAdd 3])
  refine ⟨z, Multiplicative.toAdd.injective ?_⟩
  ext i
  fin_cases i
  · exact (by decide +kernel : ∀ a : ZMod 2, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
      (a.val : ZMod 4) = a) _
  all_goals rfl

private theorem projection_ker_square (z : N) : squareProjection z = 1 ↔ ∃ w : N, z = w ^ 2 := by
  constructor
  · intro hz
    have hz₀ := congrArg (fun v : V => v.toAdd 0) hz
    obtain ⟨a, ha⟩ := (by decide +kernel : ∀ a : ZMod 4,
      ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) a = 0 → ∃ b : ZMod 4, a = 2 • b) _ hz₀
    refine ⟨Multiplicative.ofAdd (a, 0), Multiplicative.toAdd.injective ?_⟩
    apply Prod.ext
    · exact ha
    · ext i
      fin_cases i
      · exact congrArg (fun v : V => v.toAdd 1) hz
      · exact congrArg (fun v : V => v.toAdd 2) hz
      · exact congrArg (fun v : V => v.toAdd 3) hz
  · rintro ⟨w, rfl⟩
    rw [map_pow]
    apply Multiplicative.toAdd.injective
    ext i
    change (2 • (squareProjection w).toAdd) i = 0
    rw [two_nsmul]
    exact CharTwo.add_self_eq_zero _

private theorem parity_zero_iff (z : N) : inversionFourTwoThreeParity z = 0 ↔ z ^ 2 = 1 := by
  constructor
  · intro h
    apply Multiplicative.toAdd.injective
    apply Prod.ext
    · exact (by decide +kernel : ∀ a : ZMod 4, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) a = 0 →
        2 • a = 0) _ h
    · ext i
      change (2 • z.toAdd.2) i = 0
      rw [two_nsmul]
      exact CharTwo.add_self_eq_zero _
  · intro h
    exact (by decide +kernel : ∀ a : ZMod 4, 2 • a = 0 →
      ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) a = 0) _
        (congrArg (fun a : N => a.toAdd.1) h)

theorem parity_aut (e : MulAut N) (z : N) : inversionFourTwoThreeParity (e z) = inversionFourTwoThreeParity z := by
  apply (by decide +kernel : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b) _ _
  rw [parity_zero_iff, parity_zero_iff, ← map_pow, map_eq_one_iff e e.injective]

theorem exists_projectedAction {E : Type} [Group E] [Finite E] (hE : IsPGroup 2 E)
    (S : GroupExtension N E Q) (hΦ : S.inl.range = frattini E) :
    ∃ φ : Q →* MulAut V,
      (∀ q z, φ q (squareProjection z) = squareProjection (S.quotientActionOfCommKernel q z)) ∧
      Nat.card φ.range ≠ 2 ∧
      (φ = 1 ∨ ∃ w : ElementaryFrattiniSixteenSpace, w ≠ 0 ∧ w 0 = 0 ∧
        ∀ q, LinearMap.range (elementarySixteenDeviation (φ q)) ≤ Submodule.span (ZMod 2) {w} ∧
          elementarySixteenDeviation (φ q) w = 0) := by
  obtain ⟨P, _, T, _, hP, hT, _, _, hact⟩ := exists_frattiniExtension_quotientAction S hE hΦ
    squareProjection squareProjection_surjective (by
      intro g z h
      obtain ⟨b, rfl⟩ := (projection_ker_square _).mp h
      exact (projection_ker_square _).mpr ⟨S.conjAct g b, map_pow _ _ _⟩)
  let φ := T.quotientActionOfCommKernel
  have hbinary (v : V) : v ^ 2 = 1 := by
    apply Multiplicative.toAdd.injective
    ext i
    change (2 • v.toAdd) i = 0
    rw [two_nsmul]
    exact CharTwo.add_self_eq_zero _
  refine ⟨φ, hact, elementary_frattini_action_card_ne_two hP T hT hbinary rankFiveInversionBinaryQuotient_square, ?_⟩
  by_cases ht : φ = 1
  · exact Or.inl ht
  right
  obtain ⟨w, hw, hline⟩ := elementary_frattini_sixteen_quotient_action_line hP T hT
    rankFiveInversionBinaryQuotient_square ht
  refine ⟨w, hw, ?_, hline⟩
  by_contra h
  apply ht
  apply MonoidHom.ext
  intro q
  apply MulEquiv.ext
  intro v
  change φ q v = v
  obtain ⟨z, rfl⟩ := squareProjection_surjective v
  let D := elementarySixteenDeviation (φ q)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((hline q).1 (LinearMap.mem_range_self D (squareProjection z).toAdd))
  have hd : D (squareProjection z).toAdd 0 = 0 := by
    change (φ q (squareProjection z)).toAdd 0 - (squareProjection z).toAdd 0 = 0
    rw [hact, sub_eq_zero]
    exact parity_aut _ _
  have hc₀ := congrFun hc 0
  change c * w 0 = D (squareProjection z).toAdd 0 at hc₀
  have hcz := (mul_eq_zero.mp (hc₀.trans hd)).resolve_right h
  rw [hcz, zero_smul] at hc
  apply Multiplicative.toAdd.injective
  exact sub_eq_zero.mp hc.symm

end Erdos1160.FourTwoThree
