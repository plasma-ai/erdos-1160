module

public import Erdos1160.EdgeOddAutCensus
public import Erdos1160.OddCenterExtensionCoverage
import all Erdos1160.BinaryLinearCoreCoverage

/-! # The automorphism census for an abelian binary-core centralizer image -/

public section

namespace Erdos1160

/-- When the centralizer image is abelian, the actual joint quotient acts on its own kernel and on the binary Frattini quotient. -/
theorem hasEdgeOddAutTerminal_of_abelian_centralizer {G : FiniteGrp.{0}} (P : Sylow 2 G) {n R H : ℕ}
    (hG : Nat.card G = n) (hab : IsMulCommutative (binaryCoreCentralizerImage P))
    (hr : Group.rank (G ⧸ P.normalCore) ≤ R)
    (hf : let W := binaryCoreCentralizerImage P
          let k := Nat.card W
          let v := Nat.card (G ⧸ P.normalCore) / k
          k^(Group.rank W*(v-1)+(v-1)^2) ≤ 2^H ∨
            ∃ p : ℕ, p.Prime ∧ k.Coprime (v / p^v.factorization p) ∧
              k^(Group.rank W * R + (v.factorization p + 1).choose 2) ≤ 2^H) :
    HasBinaryCoreTerminalIn (HasEdgeOddAutTerminal (n.factorization 2) (oddPart n) R H) G := by
  classical
  let K := P.normalCore
  let W := binaryCoreCentralizerImage P
  let N := Subgroup.center W
  let : IsMulCommutative W := hab
  have e : N ≃* W := (MulEquiv.subgroupCongr (Subgroup.center_eq_top (G:=W))).trans Subgroup.topEquiv
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨z⟩ := frattini_binary_coordinates (P.isPGroup'.to_le P.normalCore_le)
  obtain ⟨T,ho,⟨S⟩⟩ := exists_binary_core_centralizer_extension P
  let S' := changeKernel e.symm S
  have hd : Group.rank K ≤ n.factorization 2 := by simpa only [K,hG] using rank_binary_core_le P
  have hcard : Nat.card W * Nat.card T = Nat.card (G ⧸ K) := by
    simpa only [Nat.card_prod] using Nat.card_congr S'.normalizedSection.coordinateEquiv
  have hv : Nat.card (G ⧸ K) / Nat.card W = Nat.card T := by
    rw [← hcard,Nat.mul_div_cancel_left _ Nat.card_pos]
  have hdiv : Nat.card W ∣ oddPart n := by
    rw [← hG,← Nat.card_congr e.toEquiv]
    exact card_binary_core_center_dvd_oddPart P
  let u := (MulAut.congr z).prodCongr (MulEquiv.refl (MulAut W))
  have hRT : Group.rank T ≤ R := (Group.rank_le_of_surjective S'.rightHom S'.rightHom_surjective).trans hr
  refine ⟨P,Nat.card W,Nat.mem_divisors.mpr ⟨hdiv,(odd_oddPart (hG ▸ Nat.card_pos.ne')).pos.ne'⟩,
    Group.rank K,hd,FiniteGrp.of W,rfl,?_,FiniteGrp.of T,hv.symm,
    ⟨⟨⟨u.toMonoidHom.comp T.subtype,u.injective.comp T.subtype_injective⟩,hRT⟩,?_⟩,⟨S'⟩⟩
  · change ∀ x y : W, x*y=y*x
    exact hab.is_comm.comm
  · change Nat.card W ^ (Group.rank W * (Nat.card (G ⧸ K) / Nat.card W - 1) +
        (Nat.card (G ⧸ K) / Nat.card W - 1)^2) ≤ 2^H ∨ _ at hf
    rw [hv] at hf
    rcases hf with h | ⟨p,hp,hcop,hb⟩
    · exact Or.inl h
    · let : Fact p.Prime := ⟨hp⟩
      let U : Sylow p T := default
      refine Or.inr ⟨p,(Nat.card T).factorization p,hp,U.toSubgroup,U.card_eq_multiplicity,?_,?_⟩
      · change (Nat.card W).Coprime U.toSubgroup.index
        rwa [Subgroup.index_eq_card_div,U.card_eq_multiplicity]
      · exact (Nat.pow_le_pow_right Nat.card_pos (Nat.add_le_add_right (Nat.mul_le_mul_left _ hRT) _)).trans hb

end Erdos1160

/-- info: 'Erdos1160.hasEdgeOddAutTerminal_of_abelian_centralizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.hasEdgeOddAutTerminal_of_abelian_centralizer
