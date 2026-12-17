module

public import Erdos1160.HigmanCentralThirdLayerSixteenMiddleScalarEffective
public import Erdos1160.HigmanCentralThirdLayerSixteenRankOneEffective
public import Erdos1160.HigmanCentralThirdLayerSixteenRankTwoTail
public import Erdos1160.HigmanCentralThirdLayerSixteenTail

import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# The effective count for a central elementary third layer of order sixteen
-/

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped BigOperators commutatorElement

namespace Erdos1160.Higman

local notation "𝔽₂" => ZMod 2

/-- The second layer is noncentral and the third layer is central elementary
abelian of order sixteen. -/
def HasNoncentralSecondLayerAndCentralElementaryThirdLayerOrderSixteen (G : FiniteGrp.{0}) : Prop :=
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  ¬ R ≤ center G ∧ K ≤ center G ∧ Nat.card K = 16 ∧ ∀ x ∈ K, x ^ 2 = 1

/-- A noncentral second layer has a nonzero mixed pairing. Its maximum
scalar rank belongs to one of the four counted cases. -/
theorem centralElementaryThirdLayerOrderSixteen_cover {G : FiniteGrp.{0}}
    (h : HasNoncentralSecondLayerAndCentralElementaryThirdLayerOrderSixteen G) :
    HasCentralThirdLayerSixteenRankOne G ∨ HasCentralThirdLayerSixteenMaximumScalarRank 2 G ∨
      HasCentralThirdLayerSixteenMiddleScalar G ∨ HasCentralThirdLayerSixteenHighScalar G := by
  classical
  obtain ⟨hncent, hcent, hcard, hsq⟩ := h
  obtain ⟨e, c, hc⟩ := exists_sixteenLayer_pairing hcent hcard hsq
  have hne : c ≠ 0 := by
    intro hz
    apply hncent
    intro y hy
    rw [mem_center_iff]
    intro x
    have hcomm : ⁅y, x⁆ = 1 := by simpa [hz] using (hc ⟨y, hy⟩ x).symm
    exact (commutatorElement_eq_one_iff_mul_comm.mp hcomm).symm
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))
  let L := (Fin 4 → 𝔽₂) →ₗ[𝔽₂] 𝔽₂
  let : Finite L := Finite.of_injective (fun l : L => (l : (Fin 4 → 𝔽₂) → 𝔽₂)) DFunLike.coe_injective
  let : Fintype L := Fintype.ofFinite L
  let rank (l : L) := Module.finrank 𝔽₂ (c.compr₂ l).flip.range
  obtain ⟨l, _, hl⟩ := Finset.exists_max_image (Finset.univ : Finset L) rank Finset.univ_nonempty
  have hcap (a : L) : rank a ≤ rank l := hl a (Finset.mem_univ a)
  let : Finite V := finite_exponentTwoLayerSpace (⊤ : Subgroup G)
  let : Module.Finite 𝔽₂ V := Module.Finite.of_finite
  have hpos : 0 < rank l := by
    by_contra! hzero
    have hz : rank l = 0 := Nat.eq_zero_of_le_zero hzero
    apply hne
    apply LinearMap.ext
    intro w
    apply LinearMap.ext
    intro v
    funext i
    have hi : (c.compr₂ (LinearMap.proj i)).flip = 0 :=
      LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp
        (Nat.eq_zero_of_le_zero ((hcap (LinearMap.proj i)).trans_eq hz)))
    exact congrArg (fun f : V →ₗ[𝔽₂] W →ₗ[𝔽₂] 𝔽₂ => f v w) hi
  have hMax : HasCentralThirdLayerSixteenMaximumScalarRank (rank l) G :=
    ⟨hcent, e, c, l, hc, rfl, hcap⟩
  rcases (show rank l = 1 ∨ rank l = 2 ∨ 3 ≤ rank l ∧ rank l ≤ 6 ∨ 7 ≤ rank l by omega) with
    h₁ | h₂ | hmid | hhigh
  · exact Or.inl ⟨hcent, e, c, hc, hne, fun a => (hcap a).trans_eq h₁⟩
  · exact Or.inr (Or.inl (h₂ ▸ hMax))
  · exact Or.inr (Or.inr (Or.inl ⟨rank l, hmid.1, hmid.2, hMax⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hcent, e, c, l, hc, hhigh⟩))

/-- The sum over all maximum scalar ranks fits the effective allowance
for central elementary third layers of order sixteen. -/
theorem gWith_noncentralSecondLayerAndCentralElementaryThirdLayerOrderSixteen_le_effective
    (n : ℕ) (hn : 256 ≤ n) :
    (gWith HasNoncentralSecondLayerAndCentralElementaryThirdLayerOrderSixteen (2 ^ n) : ℝ) ≤
      (131 / 65536 : ℝ) * (2 : ℝ) ^ (higmanExponent (n + 1) - (n : ℝ)) := by
  let Q : Fin 4 → FiniteGrp.{0} → Prop := ![HasCentralThirdLayerSixteenRankOne,
    HasCentralThirdLayerSixteenMaximumScalarRank 2, HasCentralThirdLayerSixteenMiddleScalar,
    HasCentralThirdLayerSixteenHighScalar]
  have hsum := gWith_le_sum_of_order_cover Q
    (n := 2 ^ n) (P := HasNoncentralSecondLayerAndCentralElementaryThirdLayerOrderSixteen)
    (fun G _ h => by
      rcases centralElementaryThirdLayerOrderSixteen_cover h with h₁ | h₂ | h₃ | h₄
      · exact ⟨0, h₁⟩
      · exact ⟨1, h₂⟩
      · exact ⟨2, h₃⟩
      · exact ⟨3, h₄⟩)
  have h₁ := gWith_centralThirdLayerSixteenRankOne_le_effective n hn
  have h₂ := gWith_sixteenMaximumScalarRankTwo_le_effective n hn
  have h₃ := gWith_middleScalarSixteenThirdLayer_le_effective n hn
  have h₄ := gWith_highScalarSixteenThirdLayer_le_effective n hn
  let A := higmanExponent (n + 1) - (n : ℝ)
  calc
    _ ≤ (gWith HasCentralThirdLayerSixteenRankOne (2 ^ n) : ℝ) +
          gWith (HasCentralThirdLayerSixteenMaximumScalarRank 2) (2 ^ n) +
          gWith HasCentralThirdLayerSixteenMiddleScalar (2 ^ n) +
          gWith HasCentralThirdLayerSixteenHighScalar (2 ^ n) := by
      rw [Fin.sum_univ_four] at hsum
      exact_mod_cast hsum
    _ ≤ (2 : ℝ) ^ (A - 10) + 2 ^ (A - 16) + 2 ^ (A - 15) + 2 ^ (A - 10) :=
      add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄
    _ = _ := by
      change (2 : ℝ) ^ (A - 10) + 2 ^ (A - 16) + 2 ^ (A - 15) + 2 ^ (A - 10) =
        (131 / 65536 : ℝ) * 2 ^ A
      simp only [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_ofNat]
      ring

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.centralElementaryThirdLayerOrderSixteen_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.centralElementaryThirdLayerOrderSixteen_cover

/-- info: 'Erdos1160.Higman.gWith_noncentralSecondLayerAndCentralElementaryThirdLayerOrderSixteen_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_noncentralSecondLayerAndCentralElementaryThirdLayerOrderSixteen_le_effective
