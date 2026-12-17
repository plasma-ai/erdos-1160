module

public import Erdos1160.HigmanCentralElementaryThirdLayerCappedChart
public import Erdos1160.HigmanCentralElementaryThirdLayerRankOne

/-!
# Covering central elementary third layers by their maximum scalar rank
-/

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

/-- The second layer is noncentral and the third layer is central elementary
abelian of dimension `t + 1`. -/
def HasNoncentralSecondLayerAndCentralElementaryThirdLayer (t : ℕ) (G : FiniteGrp.{0}) : Prop :=
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  ¬ R ≤ center G ∧ K ≤ center G ∧ Nat.card K = 2 ^ (t + 1) ∧ ∀ x ∈ K, x ^ 2 = 1

private theorem exists_maximumScalar {G : Type*} [Group G] {t : ℕ}
    (c : CentralElementaryThirdLayerPairing t G) :
    ∃ l : (Fin (t + 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2,
      ∀ a : (Fin (t + 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2,
        Module.finrank (ZMod 2) (c.compr₂ a).flip.range ≤
          Module.finrank (ZMod 2) (c.compr₂ l).flip.range := by
  classical
  let U := Fin (t + 1) → ZMod 2
  let L := U →ₗ[ZMod 2] ZMod 2
  let : Finite L := Finite.of_injective (fun l : L => (l : U → ZMod 2)) DFunLike.coe_injective
  let : Fintype L := Fintype.ofFinite L
  let rank (l : L) := Module.finrank (ZMod 2) (c.compr₂ l).flip.range
  obtain ⟨l, _, hl⟩ := Finset.exists_max_image (Finset.univ : Finset L) rank Finset.univ_nonempty
  exact ⟨l, fun a => hl a (Finset.mem_univ a)⟩

/-- A family with a scalar rank at least `q` splits at the chosen upper
rank of the capped charts. -/
theorem centralElementaryThirdLayer_scalarAtLeast_cover {G : FiniteGrp.{0}} {t q b : ℕ}
    (h : HasCentralElementaryThirdLayerScalarAtLeast t q G) :
    (∃ r, q ≤ r ∧ r ≤ b ∧ HasCentralElementaryThirdLayerMaximumScalarRank t r G) ∨
      HasCentralElementaryThirdLayerScalarAtLeast t (b + 1) G := by
  obtain ⟨hcent, e, c, l, hc, hl⟩ := h
  obtain ⟨l₀, hcap⟩ := exists_maximumScalar c
  let r := Module.finrank (ZMod 2) (c.compr₂ l₀).flip.range
  by_cases hle : r ≤ b
  · exact Or.inl ⟨r, hl.trans (hcap l), hle, hcent, e, c, l₀, hc, rfl, hcap⟩
  · exact Or.inr ⟨hcent, e, c, l₀, hc, Nat.succ_le_of_lt (Nat.lt_of_not_ge hle)⟩

/-- A noncentral second layer has a nonzero pairing. Its scalar ranks are
covered by the rank-one chart, capped charts, or the high-rank chart. -/
theorem centralElementaryThirdLayer_noncentral_cover {G : FiniteGrp.{0}} {t b : ℕ}
    (h : HasNoncentralSecondLayerAndCentralElementaryThirdLayer t G) :
    HasCentralElementaryThirdLayerRankOne t G ∨
      (∃ r, 2 ≤ r ∧ r ≤ b ∧ HasCentralElementaryThirdLayerMaximumScalarRank t r G) ∨
      HasCentralElementaryThirdLayerScalarAtLeast t (b + 1) G := by
  obtain ⟨hncent, hcent, hcard, hsq⟩ := h
  obtain ⟨e, c, hc⟩ := exists_centralElementaryThirdLayer_pairing hcent hcard hsq
  have hne : c ≠ 0 := by
    intro hz
    apply hncent
    intro y hy
    rw [mem_center_iff]
    intro x
    have hcomm : ⁅y, x⁆ = 1 := by simpa [hz] using (hc ⟨y, hy⟩ x).symm
    exact (commutatorElement_eq_one_iff_mul_comm.mp hcomm).symm
  by_cases hLow : ∀ a : (Fin (t + 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2,
      Module.finrank (ZMod 2) (c.compr₂ a).flip.range ≤ 1
  · exact Or.inl ⟨hcent, e, c, hc, hne, hLow⟩
  · push Not at hLow
    obtain ⟨a, ha⟩ := hLow
    exact Or.inr (centralElementaryThirdLayer_scalarAtLeast_cover
      ⟨hcent, e, c, a, hc, Nat.succ_le_of_lt ha⟩)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.centralElementaryThirdLayer_noncentral_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.centralElementaryThirdLayer_noncentral_cover
