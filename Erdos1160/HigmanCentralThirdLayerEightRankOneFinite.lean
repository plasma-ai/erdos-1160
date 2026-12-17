module

public import Erdos1160.HigmanCentralThirdLayerEightIntrinsic
public import Erdos1160.HigmanCentralThirdLayerEightRankOneChart
public import Erdos1160.HigmanCentralThirdLayerEightRankOneProfiles
public import Erdos1160.TwoGroupTable

import Erdos1160.HigmanThirdLayerRankOneUnion

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped BigOperators

namespace Erdos1160.Higman

private def rankOneEightProfileExponent (n d : ℕ) : ℕ :=
  let k := n - d - 3
  let D := d * (d + 1) / 2
  k * D - 2 * ((d - 1) * (d - 1 - 1) / 2) + 3 * D + 3 * k + 9

private theorem rankOneEightProfileCertificate :
    ∀ n : Fin 52, 47 ≤ n.val → 36 ≤ twoGroupBound n.val / 4 ∧
      ∀ d : Fin 52, 2 ≤ d.val → d.val + 5 ≤ n.val →
        rankOneEightProfileExponent n.val d.val ≤ twoGroupBound n.val / 4 - 36 := by
  decide +kernel

/-- The low scalar rank order-eight family fits finite rows 47 through 51
with thirty bits in reserve. -/
theorem gWith_centralThirdLayerEightRankAtMostOne_le_finite_rows (n : ℕ)
    (hn : 47 ≤ n) (hn' : n ≤ 51) :
    gWith (fun G => 2 ≤ Group.rank G ∧ HasCentralThirdLayerEightRankAtMostOne G) (2 ^ n) ≤
      2 ^ (twoGroupBound n / 4 - 30) := by
  classical
  let I := {d : Fin (n + 1) // 2 ≤ d.val ∧ d.val + 5 ≤ n}
  let Q (i : I) (G : FiniteGrp.{0}) :=
    ∃ hk : 2 ≤ n - i.val.val - 3, HasSupportedRankOneThreeScalarChart i.val.val hk G
  have hcover := gWith_le_sum_of_order_cover Q
    (P := fun G => 2 ≤ Group.rank G ∧ HasCentralThirdLayerEightRankAtMostOne G) (n := 2 ^ n)
    (by
      rintro G hG ⟨hRank, hp⟩
      obtain ⟨e, c, a, B, b₀, b₁, hc, ha, hb₀, hb₁, hb, hfac, hB, _, hfirst, hsecond⟩ :=
        exists_rankOneEightThirdLayer_supported_data hp
      obtain ⟨d, k, hdk, hRankEq, hd, hk⟩ :=
        exists_eightLayer_dimensions_of_order hG (thirdLayer_card_of_three_coordinates e)
      obtain ⟨hk', hChart⟩ := exists_supportedRankOneThreeScalarChart_of_pairing hd hk hp.1 e c hc
        a B b₀ b₁ ha hb₀ hb₁ hb hfac hB hfirst hsecond
      have hRank' : 2 ≤ d := hRankEq.symm ▸ hRank
      have hdn : d + 5 ≤ n := by omega
      have hdfin : d < n + 1 := by omega
      let i : I := ⟨⟨d, hdfin⟩, hRank', hdn⟩
      refine ⟨i, ?_⟩
      change ∃ h : 2 ≤ n - d - 3, HasSupportedRankOneThreeScalarChart d h G
      rw [show n - d - 3 = k by omega]
      exact ⟨hk', hChart⟩)
  have hcert := rankOneEightProfileCertificate ⟨n, by omega⟩ hn
  let E := twoGroupBound n / 4 - 36
  have hcount (i : I) : gWith (Q i) (2 ^ n) ≤ 2 ^ E := by
    let d := i.val.val
    let k := n - d - 3
    have hd : 2 ≤ d := i.property.1
    have hdn : d + 5 ≤ n := i.property.2
    have hk : 2 ≤ k := by dsimp [k]; omega
    have horder : (3 + k) + d = n := by dsimp [k]; omega
    have hclass := gWith_le_of_order_cover (P := Q i) (Q := HasSupportedRankOneThreeScalarChart d hk)
      (n := 2 ^ ((3 + k) + d)) (fun _ _ ⟨_, h⟩ => h)
    have h := hclass.trans (gWith_supportedRankOneThreeScalarChart_le (by omega) hk)
    rw [horder] at h
    have hE := hcert.2 ⟨d, by omega⟩ hd hdn
    change rankOneEightProfileExponent n d ≤ E at hE
    refine h.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ?_)
    simpa only [rankOneEightProfileExponent, k, Nat.choose_two_right] using hE
  have hI : Fintype.card I ≤ n + 1 := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_fin (n + 1)]
    exact Finite.card_subtype_le _
  have hsize : Fintype.card I ≤ 2 ^ 6 := hI.trans (by omega)
  calc
    _ ≤ ∑ i, gWith (Q i) (2 ^ n) := hcover
    _ ≤ ∑ _i : I, 2 ^ E := Finset.sum_le_sum fun i _ => hcount i
    _ = Fintype.card I * 2 ^ E := by simp
    _ ≤ 2 ^ 6 * 2 ^ E := Nat.mul_le_mul_right _ hsize
    _ = _ := by
      rw [← pow_add]
      congr 1
      have hlarge : 36 ≤ twoGroupBound n / 4 := hcert.1
      dsimp [E]
      omega

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_centralThirdLayerEightRankAtMostOne_le_finite_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_centralThirdLayerEightRankAtMostOne_le_finite_rows
