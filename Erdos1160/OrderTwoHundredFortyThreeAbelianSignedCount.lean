module

public import Erdos1160.OrderTwoHundredFortyThreeAbelianSignedModels
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The central abelian quotient contribution at order 243
-/

@[expose] public section

namespace Erdos1160

/-- The abelian central quotient branch at order 243 contributes at most 442 classes. -/
theorem gWith_order243_abelian_central_quotient_le_442 :
    gWith (fun G => ∃ Q : FiniteGrp.{0}, Nat.card Q = 81 ∧ IsAbelian Q ∧
      HasCentralExtension (Multiplicative (ZMod 3)) Q G) 243 ≤ 442 := by
  obtain ⟨model, hmodel⟩ := exists_orderTwoHundredFortyThreeAbelianSignedModels
  let P (G : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = 81 ∧ IsAbelian Q ∧
    HasCentralExtension (Multiplicative (ZMod 3)) Q G
  have hcover : classesWith P 243 ⊆ Set.range (cls ∘ model) := by
    rintro _ ⟨G, ⟨hG, Q, _, hab, S, hcent⟩, rfl⟩
    let K := S.inl.range
    have hK : Nat.card K = 3 := by
      let e : Multiplicative (ZMod 3) ≃ K := Equiv.ofBijective S.inl.rangeRestrict
        ⟨MonoidHom.rangeRestrict_injective_iff.mpr S.inl_injective, S.inl.rangeRestrict_surjective⟩
      rw [← Nat.card_congr e, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hcentral : K ≤ Subgroup.center G := by
      rintro g ⟨n, rfl⟩
      exact Subgroup.mem_center_iff.mpr fun a => (hcent n a).symm.eq
    let : K.Normal := Subgroup.normal_of_le_center hcentral
    let e : G ⧸ K ≃* Q := (QuotientGroup.quotientMulEquivOfEq S.range_inl_eq_ker_rightHom).trans
      (QuotientGroup.quotientKerEquivOfSurjective (φ := S.rightHom) S.rightHom_surjective)
    have hcomm (a b : G ⧸ K) : a * b = b * a := e.injective (by rw [map_mul, map_mul, hab])
    obtain ⟨i, hi⟩ := hmodel G K hG hK hcentral hcomm
    exact ⟨i, ((cls_eq_iff G _).mpr hi).symm⟩
  calc
    gWith P 243 ≤ (Set.range (cls ∘ model)).ncard := Set.ncard_le_ncard hcover (Set.finite_range _)
    _ ≤ Nat.card (Fin 442) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = 442 := Nat.card_fin _

end Erdos1160

/-- info: 'Erdos1160.gWith_order243_abelian_central_quotient_le_442' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order243_abelian_central_quotient_le_442
