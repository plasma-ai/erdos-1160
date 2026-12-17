module

public import Erdos1160.OrderTwoFiftySixHighRank
import Erdos1160.BinaryAlternatingBasis
import Erdos1160.HigmanQuadraticAction

/-!
# Counting rank-seven groups of order 256

An alternating basis puts the polar form into one of four tables. The
seven squares then determine the binary quadratic form.
-/

@[expose] public section

namespace Erdos1160

open CategoryTheory Higman

private abbrev V := Fin 7 → ZMod 2
private abbrev W := Fin 1 → ZMod 2

private def standardFamily (j : Fin 4) (s : V) (p : Idx 7) : W :=
  fun _ => if p.val.1 = p.val.2 then s p.val.1
    else binaryAlternatingEntry j.val p.val.1.val p.val.2.val

private theorem exists_order256_rank_seven_standard_family (b : Idx 7 → W) :
    ∃ (j : Fin 4) (s : V), Nonempty (HG (standardFamily j s) ≃* HG b) := by
  let Q := (betaBilin b).toQuadraticMap
  let P : QuadraticForm (ZMod 2) V := (LinearMap.proj (0 : Fin 1)).compQuadraticMap Q
  have hAlt : P.polarBilin.IsAlt := by
    intro x
    change QuadraticMap.polar P x x = 0
    rw [QuadraticMap.polar_self, two_nsmul, CharTwo.add_self_eq_zero]
  obtain ⟨r, hr, e, he⟩ := exists_binaryAlternatingBasis 7 (by simp [V]) P.polarBilin hAlt
  let A := (Pi.basisFun (ZMod 2) (Fin 7)).equiv e (Equiv.refl _)
  have hA (i : Fin 7) : A (Pi.single i 1) = e i := by
    simpa only [A, Pi.basisFun_apply, Equiv.refl_apply] using
      (Pi.basisFun (ZMod 2) (Fin 7)).equiv_apply e (Equiv.refl _) (i := i)
  let s : V := fun i => P (e i)
  let j : Fin 4 := ⟨r, by omega⟩
  have hs : decode (Q.comp A.toLinearMap) = standardFamily j s := by
    funext ⟨⟨i, k⟩, hik⟩ w
    have hw : w = 0 := Subsingleton.elim _ _
    subst w
    by_cases h : i = k
    · subst k
      simp only [decode, standardFamily, ↓reduceIte, QuadraticMap.comp_apply,
        LinearEquiv.coe_coe, hA, s]
      rfl
    · simp only [decode, standardFamily, h, ↓reduceIte, Pi.sub_apply, QuadraticMap.comp_apply,
        LinearEquiv.coe_coe, map_add, hA]
      exact he i k
  have hq (v : V) : quad (standardFamily j s) v = quad b (A v) := by
    rw [← hs, quad_decode_quadratic]
    rfl
  exact ⟨j, s, nonempty_mulEquiv_of_quad_equiv A.toAddEquiv (AddEquiv.refl W) hq⟩

/-- Four polar tables and seven square values cover the order-256 groups of rank seven. -/
theorem g_two_fifty_six_rank_seven_le_five_hundred_twelve :
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 7) 256 ≤ 512 := by
  let c (p : Fin 4 × V) := cls (FiniteGrp.of (HG (standardFamily p.1 p.2)))
  have hcover : classesWith (fun G : FiniteGrp.{0} => Group.rank G = 7) 256 ⊆ Set.range c := by
    rintro _ ⟨G, ⟨hG, hr⟩, rfl⟩
    obtain ⟨b, _, ⟨e⟩⟩ := order_two_fifty_six_rank_seven_higman hG hr
    obtain ⟨j, s, ⟨e'⟩⟩ := exists_order256_rank_seven_standard_family b
    exact ⟨⟨j, s⟩, (cls_eq_iff _ _).2 ⟨e'.trans e⟩⟩
  calc
    _ ≤ (Set.range c).ncard := Set.ncard_le_ncard hcover (Set.finite_range c)
    _ ≤ Nat.card (Fin 4 × V) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = 512 := by
      rw [Nat.card_prod, Nat.card_fin, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
      decide

end Erdos1160

/-- info: 'Erdos1160.g_two_fifty_six_rank_seven_le_five_hundred_twelve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_two_fifty_six_rank_seven_le_five_hundred_twelve
