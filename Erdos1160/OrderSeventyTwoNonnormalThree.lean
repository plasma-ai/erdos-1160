module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import all Erdos1160.OrderFourAndSix
import Erdos1160.NormalPermThreeSplit
import Erdos1160.OrderSeventyTwoLift
import Erdos1160.OrderSeventyTwoSylow
import Erdos1160.SymmetricFourKleinComplement

/-!
# Order seventy-two with nonnormal Sylow three

The alternating quotient gives a normal Sylow two subgroup when its kernel
is cyclic and a direct product when the kernel is symmetric. In the symmetric
quotient case the inverse image of a point stabilizer complements the lifted
normal Klein four subgroup.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Equiv

private abbrev Klein := Multiplicative (ZMod 2 × ZMod 2)

private theorem split_over_normal_four_of_symmetric_quotient {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 72) (f : G →* Perm (Fin 4)) (hf : Function.Surjective f)
    (hK : Nat.card f.ker = 3) :
    ∃ Q : Subgroup G, Nat.card Q = 18 ∧ ∃ φ : Q →* MulAut Klein,
      Nonempty (G ≃* Klein ⋊[φ] Q) := by
  obtain ⟨R, hRn, hR, hRL⟩ := order_seventy_two_normal_four_of_symmetric_quotient hG f hf hK
  let : R.Normal := hRn
  let L := symmetricFourKlein
  let T := MulAction.stabilizer (Perm (Fin 4)) (0 : Fin 4)
  let Q := T.comap f
  have hRK : Disjoint R f.ker := Subgroup.disjoint_of_coprime_natCard (by rw [hR, hK]; decide)
  have hLT : Disjoint L T := symmetric_four_klein_isComplement'_point_stabilizer.disjoint
  have hRQ : Disjoint R Q := by
    apply Subgroup.disjoint_def.mpr
    intro x hx hQ
    exact Subgroup.disjoint_def.mp hRK hx (MonoidHom.mem_ker.mpr
      (Subgroup.disjoint_def.mp hLT (hRL hx) hQ))
  have hS : Nat.card (Perm (Fin 4)) = 24 := by rw [Nat.card_perm, Nat.card_fin]; decide
  have hT := T.card_mul_index
  rw [show Nat.card T = 6 from symmetric_four_point_stabilizer_card, hS] at hT
  have hQi : Q.index = T.index := T.index_comap_of_surjective hf
  have hQ := Q.card_mul_index
  rw [hQi, show T.index = 4 by omega, hG] at hQ
  have hQc : Nat.card Q = 18 := by omega
  have hcomp : R.IsComplement' Q := Subgroup.isComplement'_of_card_mul_and_disjoint
    (by rw [hR, hQc, hG]) hRQ
  let fR : R →* L := (f.comp R.subtype).codRestrict L (fun x => hRL x.property)
  have hfR : Function.Injective fR := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    refine le_antisymm ?_ bot_le
    intro x hx
    apply Subgroup.mem_bot.mpr
    apply Subtype.ext
    exact Subgroup.disjoint_def.mp hRK x.property (MonoidHom.mem_ker.mpr
      (congrArg Subtype.val (MonoidHom.mem_ker.mp hx)))
  have hL : Nat.card L = 4 := symmetric_four_klein_card
  let e := (Finite.equivFin R).trans ((finCongr (hR.trans hL.symm)).trans (Finite.equivFin L).symm)
  let eR := MulEquiv.ofBijective fR ⟨hfR, hfR.surjective_of_finite e⟩
  let A := alternatingGroup (Fin 4)
  let L' := alternatingGroup.kleinFour (Fin 4)
  let eL := (Subgroup.equivMapOfInjective L' A.subtype A.subtype_injective).symm
  let : IsKleinFour L' := alternatingGroup.kleinFour_isKleinFour (by simp)
  obtain ⟨eK⟩ := IsKleinFour.nonempty_mulEquiv (G₁ := L') (G₂ := Klein)
  let eR' := eR.trans (eL.trans eK)
  exact ⟨Q, hQc, _, ⟨(SemidirectProduct.mulEquivSubgroup hcomp).symm.trans
    (SemidirectProduct.congr' eR' (MulEquiv.refl Q))⟩⟩

/-- An order-seventy-two group without a normal subgroup of order nine has
normal Sylow two, is a product of S3 and A4, or is a split extension of an
order-eighteen group by a Klein four subgroup. -/
theorem order_seventy_two_nonnormal_three_cases {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 72) (hN : ¬ ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) :
    (∃ R : Subgroup G, R.Normal ∧ Nat.card R = 8) ∨
      Nonempty (G ≃* Perm (Fin 3) × alternatingGroup (Fin 4)) ∨
      (∃ Q : Subgroup G, Nat.card Q = 18 ∧
        ∃ φ : Q →* MulAut (Multiplicative (ZMod 2 × ZMod 2)),
          Nonempty (G ≃* (Multiplicative (ZMod 2 × ZMod 2)) ⋊[φ] Q)) := by
  rcases order_seventy_two_sylow_three_action hG hN with ⟨f, hf, hk⟩ | ⟨f, hf, hk⟩
  · rcases order_six_models f.ker hk with hc | hs
    · obtain ⟨e⟩ := hc
      let : IsCyclic f.ker := e.isCyclic.mpr inferInstance
      exact Or.inl (order_seventy_two_normal_eight_of_cyclic_six_quotient hG f hf hk)
    · obtain ⟨eG⟩ := exists_mulEquiv_prod_quotient_of_normal_perm_three f.ker hs
      obtain ⟨eK⟩ := hs
      exact Or.inr (Or.inl ⟨eG.trans (MulEquiv.prodCongr eK
        (QuotientGroup.quotientKerEquivOfSurjective f hf))⟩)
  · exact Or.inr (Or.inr (split_over_normal_four_of_symmetric_quotient hG f hf hk))

/-- info: 'Erdos1160.order_seventy_two_nonnormal_three_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order_seventy_two_nonnormal_three_cases

end Erdos1160
