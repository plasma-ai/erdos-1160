module

public import Erdos1160.OddHallQuotientCatalog
import Erdos1160.TernaryPlaneAutEquiv
import Erdos1160.SelfCentralizingOddHall
import all Erdos1160.OrderTwicePrimeSquare
import all Erdos1160.TernarySylowTwoMatrices
import all Erdos1160.TernarySylowTwoFourActionCertificate
import all Erdos1160.TernarySylowTwoSubgroupCharts

/-!
# Core-free binary quotients of order 36

A self-centralizing Hall subgroup must be the ternary plane. Its complement
appears among five order-four subgroups in a fixed Sylow two-subgroup.
-/

public section

open CategoryTheory Finset
open scoped MatrixGroups

namespace Erdos1160

local instance order36CorePrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance order36CorePrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private theorem card_order_four_ternary_subgroups :
    Nat.card {U : Subgroup ternaryTwoSubgroup // Nat.card U = 4} ≤ 5 := by
  classical
  let A := {U : Subgroup ternaryTwoSubgroup // Nat.card U = 4}
  have hchart (U : A) : ∃ d : Fin 15, ∀ a : Code, a ∈ subgroupCodes d ↔ codeEquiv a ∈ U.val := by
    obtain ⟨r, b, hb, hb2, h⟩ := exists_ternaryWordCodes_of_subgroup U.val
    obtain ⟨d, hd⟩ := subgroupCode_chart r b hb hb2
    exact ⟨d, hd ▸ h⟩
  choose d hd using hchart
  have hcard (U : A) : (subgroupCodes (d U)).card = 4 := by
    let e : ↥(subgroupCodes (d U)) ≃ U.val := codeEquiv.subtypeEquiv (hd U)
    calc
      (subgroupCodes (d U)).card = Nat.card ↥(subgroupCodes (d U)) := by simp
      _ = Nat.card U.val := Nat.card_congr e
      _ = 4 := U.property
  let f (U : A) : {i : Fin 15 // (subgroupCodes i).card = 4} := ⟨d U, hcard U⟩
  have hf : Function.Injective f := by
    intro U V he
    have hij : d U = d V := congrArg Subtype.val he
    apply Subtype.ext
    ext x
    obtain ⟨a, rfl⟩ := codeEquiv.surjective x
    rw [← hd U, ← hd V, hij]
  have hk : Fintype.card {i : Fin 15 // (subgroupCodes i).card = 4} = 5 := by decide +kernel
  exact (Nat.card_le_card_of_injective f hf).trans_eq ((Nat.card_eq_fintype_card).trans hk)

private theorem plane_two_subgroup_catalog :
    ∃ S : Sylow 2 (MulAut (Multiplicative (ZMod 3 × ZMod 3))),
      Nat.card {U : Subgroup S // Nat.card U = 4} ≤ 5 := by
  classical
  have hp : IsPGroup 2 ternaryTwoSubgroup := IsPGroup.of_card (n := 4) card_ternaryTwoSubgroup
  have hL : Nat.card (GL (Fin 2) (ZMod 3)) = 48 :=
    (Matrix.card_GL_field (𝔽 := ZMod 3) 2).trans (by decide +kernel)
  have hindex : ternaryTwoSubgroup.index = 3 := by
    have h := ternaryTwoSubgroup.card_mul_index
    rw [card_ternaryTwoSubgroup, hL] at h
    omega
  let T := hp.toSylow (by rw [hindex]; decide)
  let e := ternaryPlaneAutEquiv
  let S := T.mapSurjective (f := e.toMonoidHom) e.surjective
  let h : T ≃* S := T.toSubgroup.equivMapOfInjective e.toMonoidHom e.injective
  let f (U : {U : Subgroup S // Nat.card U = 4}) :
      {U : Subgroup ternaryTwoSubgroup // Nat.card U = 4} :=
    ⟨h.symm.mapSubgroup U.val, (Subgroup.card_map_of_injective h.symm.injective).trans U.property⟩
  refine ⟨S, (Nat.card_le_card_of_injective f ?_).trans card_order_four_ternary_subgroups⟩
  intro U V hUV
  exact Subtype.ext (h.symm.mapSubgroup.injective (congrArg Subtype.val hUV))

/-- At most five solvable groups of order 36 have trivial normal two-core. -/
theorem gWith_order36_core_free_le_five :
    gWith (fun G => Group.IsSolvable G ∧ ∀ K : Subgroup G, K.Normal → IsPGroup 2 K → K = ⊥) 36 ≤ 5 := by
  classical
  let A := Multiplicative (ZMod 3 × ZMod 3)
  have hA : Nat.card A = 9 := by
    change Nat.card (ZMod 3 × ZMod 3) = 9
    rw [Nat.card_prod, Nat.card_zmod]
  obtain ⟨S, hS⟩ := plane_two_subgroup_catalog
  let model (U : {U : Subgroup S // Nat.card U = 4}) := cls (oddHallCatalogModel S U.val)
  have hcover : classesWith (fun G => Group.IsSolvable G ∧
      ∀ K : Subgroup G, K.Normal → IsPGroup 2 K → K = ⊥) 36 ⊆ Set.range model := by
    rintro _ ⟨G, ⟨hG, hs, hfree⟩, rfl⟩
    let : Group.IsSolvable G := hs
    obtain ⟨H, hn, hH, _, hc⟩ := exists_normal_abelian_odd_hall_of_card_two_pow_mul_nine_or_fifteen
      (a := 2) (q := 9) (Or.inl rfl) hG hfree
    let : H.Normal := hn
    rcases order_prime_square_models Nat.prime_three (FiniteGrp.of H) hH with h | h
    · obtain ⟨e⟩ := h
      let : IsCyclic H := isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective
      have hq : Nat.card (G ⧸ H) = 4 := by
        rw [← H.index_eq_card, H.index_eq_card_div, hG, hH]
      have hdiv := card_quotient_dvd_card_mulAut_of_selfCentralizing H hc
      rw [hq, IsCyclic.card_mulAut, hH] at hdiv
      exact ((by decide : ¬ 4 ∣ Nat.totient 9) hdiv).elim
    · obtain ⟨e⟩ := h
      obtain ⟨U, ⟨u⟩⟩ := exists_mulEquiv_oddHallCatalogModel S H (a := 2) hG hH (by decide) hc e
      have hu : Nat.card U = 4 := by
        have he := (Nat.card_congr u.toEquiv).symm.trans hG
        change Nat.card (A ⋊[oddHallCatalogAction S U] U) = 36 at he
        rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hA] at he
        omega
      exact ⟨⟨U, hu⟩, (cls_eq_iff _ _).2 ⟨u.symm⟩⟩
  exact (Set.ncard_le_ncard hcover (Set.finite_range _)).trans
    ((Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans hS)

end Erdos1160
