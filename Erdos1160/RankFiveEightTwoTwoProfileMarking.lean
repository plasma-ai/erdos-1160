module

public import Erdos1160.RankFiveEightTwoTwoNormCount
public import Erdos1160.EightTwoTwoPackedActionProfiles
import Erdos1160.BinaryActionFour
import Erdos1160.ElementaryBinaryWordChart
import Erdos1160.RankSevenFrattiniAction

/-!
# Marking lift coordinates from a binary action profile
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup

namespace Erdos1160

local notation "N" => EightTwoTwoKernel
local notation "Q" => RankFiveInversionBinaryQuotient

private abbrev Binary (r : ℕ) := Multiplicative (Fin r → ZMod 2)

private def vector (i : Fin 5) : Q := Multiplicative.ofAdd (Pi.single i 1)

/-- Reading a standard quotient coordinate returns the corresponding marked action. -/
theorem EightTwoTwoPackedActionRow.word_standard {w r : ℕ}
    (row : EightTwoTwoPackedActionRow w r) (hr : r ≤ 5) (i : Fin 5) :
    row.word (fun k : Fin r => (Pi.single i (1 : ZMod 2) : Fin 5 → ZMod 2)
      (Fin.castLE hr k)) = row.action i := by
  rw [← row.word_actionCoefficients]
  congr 1
  funext k
  rw [row.actionCoefficients_apply]
  simp [Pi.single_apply, Fin.ext_iff, eq_comm]

/-- A basis for the action image and its padding determine the marked
action on the five standard quotient lifts. -/
theorem rankFiveEightTwoTwo_markedChart_of_profile {P : FiniteGrp.{0}} {w r : ℕ}
    (S : GroupExtension N P Q) (row : EightTwoTwoPackedActionRow w r)
    (f : Fin (2 ^ w) → MulAut N) (f₀ : f ⟨0, Nat.two_pow_pos w⟩ = 1)
    (fmul : ∀ i j, f (i ^^^ j) = f i * f j) (hf : Function.Injective f)
    (value : (Fin r → ZMod 2) → Fin (2 ^ w))
    (h₀ : value 0 = ⟨0, Nat.two_pow_pos w⟩)
    (hmul : ∀ v u, value (v + u) = value v ^^^ value u) (hi : Function.Injective value)
    (hstd : ∀ (hr : r ≤ 5) (i : Fin 5),
      value (fun k : Fin r => (Pi.single i (1 : ZMod 2) : Fin 5 → ZMod 2)
        (Fin.castLE hr k)) = row.action i)
    (hrep : ∀ a ∈ S.quotientActionOfCommKernel.range, ∃ i, f i = a)
    (hcover : ∀ i, f i ∈ S.quotientActionOfCommKernel.range ↔ ∃ v, value v = i) :
    RankFiveEightTwoTwoMarkedChart (fun i => f (row.action i)) P := by
  let φ := S.quotientActionOfCommKernel
  let β : Binary r →* MulAut N :=
    { toFun := fun v => f (value v.toAdd)
      map_one' := by change f (value 0) = 1; rw [h₀, f₀]
      map_mul' := by
        intro v u
        change f (value (v.toAdd + u.toAdd)) = f (value v.toAdd) * f (value u.toAdd)
        rw [hmul, fmul] }
  have hβ : Function.Injective β := fun v u h =>
    Multiplicative.toAdd.injective (hi (hf h))
  have hRange : φ.range = β.range := by
    ext a
    constructor
    · intro ha
      obtain ⟨i, rfl⟩ := hrep a ha
      obtain ⟨v, rfl⟩ := (hcover _).mp ha
      exact ⟨Multiplicative.ofAdd v, rfl⟩
    · rintro ⟨v, rfl⟩
      exact (hcover _).mpr ⟨v.toAdd, rfl⟩
  let e : Binary r ≃* β.range := MonoidHom.ofInjective hβ
  let k : φ.range ≃* Binary r := (MulEquiv.subgroupCongr hRange).trans e.symm
  obtain ⟨hr, wq, hwq⟩ := exists_binary_action_coordinates φ k
  choose x hx using fun i : Fin 5 => S.rightHom_surjective (wq (vector i))
  let U := remarkExtensionQuotient S wq.symm
  have hU (i : Fin 5) : U.rightHom (x i) = vector i := by
    change wq.symm (S.rightHom (x i)) = _
    rw [hx i, wq.symm_apply_apply]
  refine ⟨U, x, elementaryExtensionWord_bijective_of_binary_lifts U x hU, fun i => ?_⟩
  let q := φ.rangeRestrict (wq (vector i))
  have hkq : (k q).toAdd =
      fun j : Fin r => (Pi.single i (1 : ZMod 2) : Fin 5 → ZMod 2) (Fin.castLE hr j) :=
    funext (hwq (Pi.single i 1))
  have hback : β (k q) = q.val := by
    change β (e.symm (MulEquiv.subgroupCongr hRange q)) = _
    exact congrArg Subtype.val (e.apply_symm_apply _)
  rw [remarkExtensionQuotient_conjAct, S.conjAct_eq_quotientActionOfCommKernel_comp,
    MonoidHom.comp_apply, hx i]
  change q.val = _
  rw [← hback]
  change f (value (k q).toAdd) = _
  rw [hkq, hstd hr i]

end Erdos1160
