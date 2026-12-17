module

public import Erdos1160.SmallSolvableCentralizerCensus
public import Erdos1160.OddCenterExtensionCoverage
import all Erdos1160.BinaryLinearCoreCoverage

/-! # The terminal census for bounded solvable centralizer images -/

public section

namespace Erdos1160

/-- The actual centralizer image supplies the represented group, including when it has even order. -/
theorem hasSmallCentralizerTerminal_of_card_le (C : FiniteGrp.{0} → Prop)
    {G : FiniteGrp.{0}} (P : Sylow 2 G) {n s R : ℕ} (hG : Nat.card G = n)
    (hC : C (FiniteGrp.of (binaryCoreCentralizerImage P)))
    (hw : Nat.card (binaryCoreCentralizerImage P) ≤ 2 ^ s) (hr : Group.rank (G ⧸ P.normalCore) ≤ R) :
    HasBinaryCoreTerminalIn (HasSmallCentralizerTerminal C (n.factorization 2) s R) G := by
  classical
  let K := P.normalCore
  let W := binaryCoreCentralizerImage P
  let N := Subgroup.center W
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨z⟩ := frattini_binary_coordinates (P.isPGroup'.to_le P.normalCore_le)
  obtain ⟨T, ho, ⟨S⟩⟩ := exists_binary_core_centralizer_extension P
  have hd : Group.rank K ≤ n.factorization 2 := by simpa only [K, hG] using rank_binary_core_le P
  have hc : Nat.card N * Nat.card T = Nat.card (G ⧸ K) := by
    simpa only [Nat.card_prod] using Nat.card_congr S.normalizedSection.coordinateEquiv
  have hv : Nat.card (G ⧸ K) / Nat.card N = Nat.card T := by
    rw [← hc, Nat.mul_div_cancel_left _ Nat.card_pos]
  have hwmem : Nat.card W ∈ (Finset.Icc 1 (2 ^ s)).filter (· ∣ Nat.card (G ⧸ K)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.card_pos, hw⟩, W.card_subgroup_dvd_card⟩
  let u := (MulAut.congr z).prodCongr (MulEquiv.refl (MulAut W))
  have hRT : Group.rank T ≤ R := (Group.rank_le_of_surjective S.rightHom S.rightHom_surjective).trans hr
  exact ⟨P, Nat.card W, hwmem, Group.rank K, hd, FiniteGrp.of W, rfl, ⟨hC, ho⟩,
    FiniteGrp.of T, hv.symm, ⟨⟨u.toMonoidHom.comp T.subtype, u.injective.comp T.subtype_injective⟩, hRT⟩, hr, ⟨S⟩⟩

theorem hasSmallSolvableCentralizerTerminal_of_card_le {G : FiniteGrp.{0}} (P : Sylow 2 G)
    {n s R : ℕ} (hG : Nat.card G = n)
    (hsolvable : Group.IsSolvable (binaryCoreCentralizerImage P))
    (hw : Nat.card (binaryCoreCentralizerImage P) ≤ 2 ^ s) (hr : Group.rank (G ⧸ P.normalCore) ≤ R) :
    HasBinaryCoreTerminalIn (HasSmallSolvableCentralizerTerminal (n.factorization 2) s R) G :=
  hasSmallCentralizerTerminal_of_card_le (fun W => Group.IsSolvable W) P hG hsolvable hw hr

end Erdos1160

/-- info: 'Erdos1160.hasSmallSolvableCentralizerTerminal_of_card_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.hasSmallSolvableCentralizerTerminal_of_card_le
