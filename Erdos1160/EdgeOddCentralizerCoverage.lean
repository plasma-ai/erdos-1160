module

public import Erdos1160.EdgeOddCentralizerCensus
public import Erdos1160.EdgeOddAutCoverage
import all Erdos1160.BinaryLinearCoreCoverage
import OddOrder.FeitThompson

/-! # The terminal census for odd canonical centralizers -/

public section

namespace Erdos1160

/-- Every odd centralizer image is counted directly, with all Sylow factors of its center. -/
theorem hasOddCentralizerTerminal_of_odd_centralizer {G : FiniteGrp.{0}} (P : Sylow 2 G) {n R : ℕ}
    (hG : Nat.card G=n) (ho : Odd (Nat.card (binaryCoreCentralizerImage P)))
    (hr : Group.rank (G ⧸ P.normalCore) ≤ R) :
    HasBinaryCoreTerminalIn (HasOddCentralizerTerminal (n.factorization 2) (oddPart n) R) G := by
  classical
  let K := P.normalCore
  let W := binaryCoreCentralizerImage P
  let N := Subgroup.center W
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨z⟩ := frattini_binary_coordinates (P.isPGroup'.to_le P.normalCore_le)
  obtain ⟨T,_,⟨S⟩⟩ := exists_binary_core_centralizer_extension P
  have hd : Group.rank K ≤ n.factorization 2 := by simpa only [K,hG] using rank_binary_core_le P
  have hc : Nat.card N * Nat.card T=Nat.card (G ⧸ K) := by
    simpa only [Nat.card_prod] using Nat.card_congr S.normalizedSection.coordinateEquiv
  have hv : Nat.card (G ⧸ K) / Nat.card N=Nat.card T := by rw [←hc,Nat.mul_div_cancel_left _ Nat.card_pos]
  have hw : Nat.card W ∣ oddPart n := by
    have hdiv : Nat.card W ∣ n :=
      W.card_subgroup_dvd_card.trans ((K.index_eq_card ▸ K.index_dvd_card).trans (dvd_of_eq hG))
    apply ((Nat.coprime_two_right.mpr ho).pow_right (n.factorization 2)).dvd_of_dvd_mul_left
    rwa [two_pow_mul_oddPart]
  let u := (MulAut.congr z).prodCongr (MulEquiv.refl (MulAut W))
  have hRT : Group.rank T ≤ R := (Group.rank_le_of_surjective S.rightHom S.rightHom_surjective).trans hr
  refine ⟨P,Nat.card W,Nat.mem_divisors.mpr ⟨hw,(odd_oddPart (hG ▸ Nat.card_pos.ne')).pos.ne'⟩,
    Group.rank K,hd,FiniteGrp.of W,rfl,OddOrder.feitThompson ho,FiniteGrp.of T,hv.symm,
    ⟨⟨u.toMonoidHom.comp T.subtype,u.injective.comp T.subtype_injective⟩,hRT⟩,hr,⟨S⟩⟩

end Erdos1160

/-- info: 'Erdos1160.hasOddCentralizerTerminal_of_odd_centralizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.hasOddCentralizerTerminal_of_odd_centralizer
