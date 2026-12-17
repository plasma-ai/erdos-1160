module

public import Erdos1160.OddCenterExtensionTail
public import Erdos1160.OddCenterDetectedImage
import all Erdos1160.BinaryLinearCoreCoverage
import Erdos1160.GroupExtensionCount

/-! # Intrinsic coverage from the odd center of the canonical centralizer image -/

@[expose] public section

namespace Erdos1160

/-- The center of the binary core centralizer image has order dividing the odd part of the group order. -/
theorem card_binary_core_center_dvd_oddPart {G : Type} [Group G] [Finite G] (P : Sylow 2 G) :
    Nat.card (Subgroup.center (binaryCoreCentralizerImage P)) ∣ oddPart (Nat.card G) := by
  let K := P.normalCore
  let W := binaryCoreCentralizerImage P
  let N := Subgroup.center W
  obtain ⟨_,ho,_⟩ := exists_binary_core_centralizer_extension P
  have hD : Nat.card (G ⧸ K) ∣ Nat.card G := K.index_eq_card ▸ K.index_dvd_card
  have h : Nat.card N ∣ Nat.card G := N.card_subgroup_dvd_card.trans (W.card_subgroup_dvd_card.trans hD)
  apply ((Nat.coprime_two_right.mpr ho).pow_right ((Nat.card G).factorization 2)).dvd_of_dvd_mul_left
  rwa [two_pow_mul_oddPart]

/-- The exact kernel and quotient orders, ranks, and supplementary degree determine this row test. -/
def OddCenterProfileFits (a t q k r v l d e : ℕ) : Prop :=
  let b := binaryCoreMatrixBudget a t
  let c := e + 1 + binaryCoreProductGeneratorBits d e * l
  let f := oddCenterFiberAllowance q b k c
  c ≤ b ∧ (k ^ (r * (v - 1) + (v - 1) ^ 2) ≤ f ∨
    ∃ p : ℕ, p.Prime ∧ k.Coprime (v / p ^ v.factorization p) ∧
      k ^ (r * l + (v.factorization p + 1).choose 2) ≤ f)

/-- The detected image and its actual odd abelian kernel satisfy the extension census whenever their numerical row test holds. -/
theorem oddCenterExtensionClass_of_center_data {G : FiniteGrp.{0}} (P : Sylow 2 G) {m n e : ℕ}
    (hG : Nat.card G = n)
    (hj : ∃ j : (MulAut.conjNormal (H := binaryCoreCentralizerImage P)).range →* Equiv.Perm (Fin e), Function.Injective j)
    (ht : 256 ≤ m - (n.factorization 2 + 1))
    (hfit : let N := Subgroup.center (binaryCoreCentralizerImage P)
            let D := G ⧸ P.normalCore
            OddCenterProfileFits (n.factorization 2) (m - (n.factorization 2 + 1)) (oddPart n)
              (Nat.card N) (Group.rank N) (Nat.card D / Nat.card N) (Group.rank D) (Group.rank P.normalCore) e) :
    OddCenterExtensionClass m n G := by
  classical
  let K := P.normalCore
  let D := G ⧸ K
  let W := binaryCoreCentralizerImage P
  let N := Subgroup.center W
  let k := Nat.card N
  let q := oddPart n
  let a := n.factorization 2
  let b := binaryCoreMatrixBudget a (m - (a+1))
  let c := e + 1 + binaryCoreProductGeneratorBits (Group.rank K) e * Group.rank D
  let f := oddCenterFiberAllowance q b k c
  obtain ⟨j,hj⟩ := hj
  obtain ⟨T,hodd,⟨S⟩⟩ := exists_odd_center_detected_image P j hj
  have hcard : k * Nat.card T = Nat.card D := by
    simpa only [Nat.card_prod] using Nat.card_congr S.normalizedSection.coordinateEquiv
  have hv : Nat.card D / k = Nat.card T := by rw [← hcard,Nat.mul_div_cancel_left _ Nat.card_pos]
  have hkq : k ∣ q := by simpa only [q,← hG] using card_binary_core_center_dvd_oddPart P
  have hq : 0 < q := (odd_oddPart (hG ▸ Nat.card_pos.ne')).pos
  have hr := Group.rank_le_of_surjective S.rightHom S.rightHom_surjective
  change c ≤ b ∧ (k ^ (Group.rank N * (Nat.card D / k - 1) + (Nat.card D / k - 1) ^ 2) ≤ f ∨
    ∃ p : ℕ, p.Prime ∧ k.Coprime (Nat.card D / k / p ^ (Nat.card D / k).factorization p) ∧
      k ^ (Group.rank N * Group.rank D + ((Nat.card D / k).factorization p + 1).choose 2) ≤ f) at hfit
  rw [hv] at hfit
  refine ⟨ht,P,k,Nat.mem_divisors.mpr ⟨hkq,hq.ne'⟩,c,hfit.1,FiniteGrp.of N,rfl,?_,FiniteGrp.of T,
      hv.symm,⟨?_,?_⟩,⟨S⟩⟩
  · change ∀ x y : Subgroup.center W, x * y = y * x
    exact fun x y => Subtype.ext (Subgroup.mem_center_iff.mp y.property x.val)
  · refine ⟨Group.rank K,?_,e,?_,⟨T.subtype,T.subtype_injective⟩⟩
    · simpa only [K,a,hG] using rank_binary_core_le P
    · exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hr) _
  · rcases hfit.2 with h | ⟨p,hp,hcop,hb⟩
    · exact Or.inl h
    · let : Fact p.Prime := ⟨hp⟩
      let U : Sylow p T := default
      refine Or.inr ⟨p,(Nat.card T).factorization p,hp,U.toSubgroup,U.card_eq_multiplicity,?_,?_⟩
      · change k.Coprime U.toSubgroup.index
        rwa [Subgroup.index_eq_card_div,U.card_eq_multiplicity]
      · exact (Nat.pow_le_pow_right Nat.card_pos (Nat.add_le_add_right (Nat.mul_le_mul_left _ hr) _)).trans hb

/-- Every centralizer automorphism acts faithfully on the elements of the centralizer image itself. -/
theorem oddCenterExtensionClass_of_regular_center_data {G : FiniteGrp.{0}} (P : Sylow 2 G) {m n : ℕ}
    (hG : Nat.card G = n) (ht : 256 ≤ m - (n.factorization 2 + 1))
    (hfit : let W := binaryCoreCentralizerImage P
            let N := Subgroup.center W
            let D := G ⧸ P.normalCore
            OddCenterProfileFits (n.factorization 2) (m - (n.factorization 2 + 1)) (oddPart n)
              (Nat.card N) (Group.rank N) (Nat.card D / Nat.card N) (Group.rank D) (Group.rank P.normalCore) (Nat.card W)) :
    OddCenterExtensionClass m n G := by
  let W := binaryCoreCentralizerImage P
  let z := Finite.equivFin W
  have hj : Function.Injective (MulAut.toPerm W) := fun _ _ h =>
    MulEquiv.ext (fun x => congrArg (fun g : Equiv.Perm W => g x) h)
  let C := (MulAut.conjNormal (H := W)).range
  exact oddCenterExtensionClass_of_center_data P hG
    ⟨(z.permCongrHom.toMonoidHom.comp (MulAut.toPerm W)).comp C.subtype,
      z.permCongrHom.injective.comp (hj.comp C.subtype_injective)⟩ ht hfit

/-- A central image requires no supplementary permutation coordinates, including for nonsplit extensions. -/
theorem oddCenterExtensionClass_of_central_image {G : FiniteGrp.{0}} (P : Sylow 2 G) {m n : ℕ}
    (hG : Nat.card G = n) (hc : binaryCoreCentralizerImage P ≤ Subgroup.center (G ⧸ P.normalCore))
    (ht : 256 ≤ m - (n.factorization 2 + 1))
    (hfit : let N := Subgroup.center (binaryCoreCentralizerImage P)
            let D := G ⧸ P.normalCore
            OddCenterProfileFits (n.factorization 2) (m - (n.factorization 2 + 1)) (oddPart n)
              (Nat.card N) (Group.rank N) (Nat.card D / Nat.card N) (Group.rank D) (Group.rank P.normalCore) 0) :
    OddCenterExtensionClass m n G :=
  oddCenterExtensionClass_of_center_data P hG (exists_degree_zero_conjugation_of_central _ hc) ht hfit

end Erdos1160

/-- info: 'Erdos1160.oddCenterExtensionClass_of_regular_center_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.oddCenterExtensionClass_of_regular_center_data
