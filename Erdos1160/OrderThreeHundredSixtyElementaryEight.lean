module

public import Erdos1160.HigmanLinearAutOrder
public import Erdos1160.SplitActionCount

import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.OrderFortyFive
import Erdos1160.SylowCore

/-!
# An elementary abelian normal subgroup of order eight at order 360

A complement of order 45 acts through a subgroup of order dividing three.
After conjugation, the action is determined by its restriction to a Sylow
three subgroup with at most two generators.
-/

@[expose] public section

open CategoryTheory SemidirectProduct
open scoped Pointwise

namespace Erdos1160

private abbrev ElementaryEight := Multiplicative (Fin 3 → ZMod 2)

private abbrev EightGroup := FiniteGrp.of ElementaryEight

private theorem card_elementary_eight : Nat.card EightGroup = 8 := by
  change Nat.card ElementaryEight = 8
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  decide

private theorem card_mulAut_elementary_eight : Nat.card (MulAut EightGroup) = 168 := by
  change Nat.card (MulAut ElementaryEight) = 168
  rw [Nat.card_congr AddEquiv.toMultiplicative.symm, Higman.card_addAut_eq_glCard]
  decide +kernel

private theorem split_elementary_eight_order_three_hundred_sixty_le
    (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 45) : gWith (HasSplitPresentation EightGroup Q) 360 ≤ 9 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Finite (MulAut EightGroup) := Finite.of_injective
    (fun e : MulAut EightGroup => (e : EightGroup → EightGroup)) DFunLike.coe_injective
  let S : Sylow 3 (MulAut EightGroup) := default
  let P : Sylow 3 Q := default
  let R : Sylow 5 Q := default
  have hP : Nat.card P = 9 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 5) hQ (by decide)).1
  have hR : Nat.card R = 5 :=
    (sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 9) hQ (by decide)).1
  have hS : Nat.card S = 3 := by
    rw [S.card_eq_multiplicity, card_mulAut_elementary_eight]
    decide +kernel
  let K : Subgroup Q := (P : Subgroup Q) ⊔ (R : Subgroup Q)
  have h9 : 9 ∣ Nat.card K := hP ▸ Subgroup.card_dvd_of_le le_sup_left
  have h5 : 5 ∣ Nat.card K := hR ▸ Subgroup.card_dvd_of_le le_sup_right
  have h45 : 45 ∣ Nat.card K := Nat.lcm_dvd h9 h5
  have hK : K = ⊤ := K.eq_top_of_card_eq (Nat.dvd_antisymm K.card_subgroup_dvd_card (hQ ▸ h45))
  have hgen : Subgroup.closure ((P : Set Q) ∪ (R : Set Q)) = ⊤ := by
    rw [Subgroup.closure_union]
    change Subgroup.closure ((P : Subgroup Q) : Set Q) ⊔
      Subgroup.closure ((R : Subgroup Q) : Set Q) = ⊤
    simpa only [Subgroup.closure_eq] using hK
  let : Finite (Q →* S) := Finite.of_injective
    (fun f : Q →* S => (f : Q → S)) DFunLike.coe_injective
  let : Finite (P →* S) := Finite.of_injective
    (fun f : P →* S => (f : P → S)) DFunLike.coe_injective
  have hkill (φ : Q →* S) {x : Q} (hx : x ∈ (R : Subgroup Q)) : φ x = 1 := by
    have h5 : orderOf (φ x) ∣ 5 := (orderOf_map_dvd φ x).trans
      (hR ▸ (R : Subgroup Q).orderOf_dvd_natCard hx)
    have h3 : orderOf (φ x) ∣ 3 := by
      have hcard := orderOf_dvd_natCard (φ x)
      rwa [hS] at hcard
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (by decide) h5 h3)
  let restrict (φ : Q →* S) : P →* S := φ.comp (P : Subgroup Q).subtype
  have hrestrict : Function.Injective restrict := by
    intro φ ψ h
    apply MonoidHom.eq_of_eqOn_dense hgen
    intro x hx
    rcases hx with hx | hx
    · exact DFunLike.congr_fun h ⟨x, hx⟩
    · exact (hkill φ hx).trans (hkill ψ hx).symm
  have hsize : Nat.card (Q →* S) ≤ 9 := calc
    _ ≤ Nat.card (P →* S) := Nat.card_le_card_of_injective restrict hrestrict
    _ ≤ Nat.card S ^ Group.rank P := card_monoidHom_le_card_pow_rank
    _ ≤ 9 := by
      rw [hS]
      exact Nat.pow_le_pow_right (by decide : 0 < 3) (rank_le_of_card_prime_pow P (a := 2) Nat.prime_three hP)
  apply gWith_split_le_of_representatives EightGroup Q 360 9
  refine ⟨Q →* S, inferInstance, S.toSubgroup.subtype.comp, hsize, ?_⟩
  intro φ
  have hdiv : Nat.card φ.range ∣ 3 := by
    have hdQ : Nat.card φ.range ∣ 45 := hQ ▸ Subgroup.card_range_dvd φ
    have hdAut : Nat.card φ.range ∣ 168 :=
      card_mulAut_elementary_eight ▸ φ.range.card_subgroup_dvd_card
    exact Nat.dvd_gcd hdQ hdAut
  have hr : IsPGroup 3 φ.range := IsPGroup.of_card_dvd_pow (n := 1) (by simpa using hdiv)
  obtain ⟨T, hT⟩ := hr.exists_le_sylow
  obtain ⟨e, he⟩ := MulAction.exists_smul_eq (MulAut EightGroup) T S
  have hmap := congrArg (fun U : Sylow 3 (MulAut EightGroup) => (U : Subgroup (MulAut EightGroup))) he
  rw [Sylow.coe_subgroup_smul] at hmap
  let χ := (MulAut.conj e).toMonoidHom.comp φ
  have hχ : χ.range ≤ S := by
    change ((MulAut.conj e).toMonoidHom.comp φ).range ≤ S
    rw [MonoidHom.range_comp]
    change T.toSubgroup.map (MulAut.conj e).toMonoidHom = S.toSubgroup at hmap
    exact hmap ▸ Subgroup.map_mono hT
  let ψ := χ.codRestrict S (fun x => hχ ⟨x, rfl⟩)
  have hψ : S.toSubgroup.subtype.comp ψ = χ := MonoidHom.ext fun _ => rfl
  refine ⟨ψ, ⟨?_⟩⟩
  rw [hψ]
  exact SemidirectProduct.congr' (φ₁ := φ) e (MulEquiv.refl Q)

/-- At most 18 groups of order 360 have a normal elementary abelian subgroup
of order eight, up to isomorphism. -/
theorem gWith_normal_elementary_eight_order_three_hundred_sixty_le :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧
      Nonempty (N ≃* Multiplicative (Fin 3 → ZMod 2))) 360 ≤ 18 := by
  let A (G : FiniteGrp.{0}) := ∃ N : Subgroup G, N.Normal ∧ Nonempty (N ≃* ElementaryEight)
  let B (G : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = 45 ∧ HasSplitPresentation EightGroup Q G
  have hcover : classesWith A 360 ⊆ classesWith B 360 := by
    rintro _ ⟨G, ⟨hG, N, hnormal, ⟨u⟩⟩, rfl⟩
    let : N.Normal := hnormal
    have hN : Nat.card N = 8 := (Nat.card_congr u.toEquiv).trans card_elementary_eight
    have hindex : N.index = 45 := by
      have h := N.card_mul_index
      rw [hN, hG] at h
      omega
    have hcop : (Nat.card N).Coprime N.index := by rw [hN, hindex]; decide
    obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime hcop
    let v := (SemidirectProduct.mulEquivSubgroup hQ).symm.trans
      (SemidirectProduct.congr' u (MulEquiv.refl Q))
    exact ⟨G, ⟨hG, FiniteGrp.of Q, hQ.symm.index_eq_card.symm.trans hindex, _, ⟨v⟩⟩, rfl⟩
  have hB : gWith B 360 ≤ g 45 * 9 := by
    apply gWith_by_kernel_le (fun Q E => HasSplitPresentation EightGroup Q E)
    · rintro Q Q' E e ⟨φ, ⟨u⟩⟩
      exact ⟨_, ⟨u.trans (SemidirectProduct.congr' (MulEquiv.refl EightGroup) e.symm)⟩⟩
    · exact split_elementary_eight_order_three_hundred_sixty_le
  calc
    _ ≤ gWith B 360 := Set.ncard_le_ncard hcover (classesWith_finite _ _)
    _ ≤ g 45 * 9 := hB
    _ ≤ 18 := Nat.mul_le_mul_right 9 g_forty_five_le_two

end Erdos1160

/-- info: 'Erdos1160.gWith_normal_elementary_eight_order_three_hundred_sixty_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_normal_elementary_eight_order_three_hundred_sixty_le
