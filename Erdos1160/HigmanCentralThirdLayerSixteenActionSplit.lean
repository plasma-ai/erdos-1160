module

public import Erdos1160.HigmanCentralThirdLayerSixteenActionCount

import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# The supported and exterior cases of the bounded scalar-rank count
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

/-- A rank-bounded chart uses only the leading columns or has an exterior entry. -/
theorem sixteenJointChart_supported_or_exterior {d k r : ℕ} (hk : r ≤ k) {G : FiniteGrp.{0}}
    (h : HasSixteenJointChart d hk (fun A => ∀ l, HasBinaryArrayRankAtMost r (A l)) G) :
    HasSixteenSupportedChart d hk G ∨ HasSixteenExteriorChart d hk G := by
  obtain ⟨c, hc, hchart⟩ := h
  by_cases hExterior : ∃ (l : Fin 3) (i : Fin d) (j : Fin k), r ≤ j.val ∧ c.action i j l.succ = 1
  · exact Or.inr ⟨c, ⟨hc.1, ⟨hc.2.1, hExterior⟩, hc.2.2⟩, hchart⟩
  refine Or.inl ⟨c, ⟨hc.1, ?_, hc.2.2⟩, hchart⟩
  intro l i j hj
  have hb : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide +kernel
  exact (hb (c.action i j l.succ)).resolve_right fun he => hExterior ⟨l, i, j, hj, he⟩

/-- The two chart counts cover all charts whose additional action ranks are bounded. -/
theorem gWith_sixteenRankBoundedChart_le {d k r : ℕ} (hd : r ≤ d) (hk : r ≤ k) :
    gWith (HasSixteenJointChart d hk (fun A => ∀ l, HasBinaryArrayRankAtMost r (A l)))
      (2 ^ ((4 + k) + d)) ≤
      2 ^ ((k + 4) * (d * (d + 1) / 2) + 4 * k + 3 * d * r - (d.choose 3 - (d - r).choose 3)) +
      2 ^ ((k + 4) * (d * (d + 1) / 2) + 4 * k + min (3 * r * (d + k)) (3 * d * k) -
        (d.choose 3 - (d - r).choose 3) - (d - 1).choose 2) := by
  let Q : Fin 2 → FiniteGrp.{0} → Prop := ![HasSixteenSupportedChart d hk, HasSixteenExteriorChart d hk]
  have h : gWith (HasSixteenJointChart d hk (fun A => ∀ l, HasBinaryArrayRankAtMost r (A l)))
      (2 ^ ((4 + k) + d)) ≤ ∑ i : Fin 2, gWith (Q i) (2 ^ ((4 + k) + d)) := by
    apply gWith_le_sum_of_order_cover Q
    intro G _ hG
    rcases sixteenJointChart_supported_or_exterior hk hG with hS | hE
    · exact ⟨0, hS⟩
    · exact ⟨1, hE⟩
  rw [Fin.sum_univ_two] at h
  exact h.trans (Nat.add_le_add (gWith_sixteenSupportedChart_le hd hk) (gWith_sixteenExteriorChart_le hd hk))

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_sixteenRankBoundedChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_sixteenRankBoundedChart_le
