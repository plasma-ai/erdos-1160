module

public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Erdos1160.SylowCore
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Complement

/-!
# The Klein four normalizer at order three hundred twenty-four

The preimage of the Klein four group is the product of its order-27 kernel
and a Sylow two subgroup. Frattini's argument reduces the ambient group to
the kernel and the normalizer of that Sylow subgroup.
-/

@[expose] public section

set_option autoImplicit false

open scoped commutatorElement

namespace Erdos1160

private theorem inf_normalizer_eq_inf_centralizer_of_disjoint
    {G : Type*} [Group G] (K R : Subgroup G) [K.Normal] (hDisj : Disjoint K R) :
    K ⊓ Subgroup.normalizer (R : Set G) = K ⊓ Subgroup.centralizer (R : Set G) := by
  refine le_antisymm ?_ (inf_le_inf le_rfl (Subgroup.centralizer_le_normalizer _))
  intro x hx
  refine ⟨hx.1, Subgroup.mem_centralizer_iff.mpr ?_⟩
  intro r hr
  have hK : ⁅x, r⁆ ∈ K :=
    Subgroup.commutator_le_left K R (Subgroup.commutator_mem_commutator hx.1 hr)
  have hR : ⁅x, r⁆ ∈ R :=
    R.mul_mem ((Subgroup.mem_normalizer_iff.mp hx.2 r).mp hr) (R.inv_mem hr)
  exact (commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.disjoint_def.mp hDisj hK hR)).symm

/-- A Sylow two subgroup of the Klein four preimage maps onto the Klein
four group, and its normalizer meets the kernel only in centralizers. -/
theorem order_three_hundred_twenty_four_klein_normalizer {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 324) (f : G →* alternatingGroup (Fin 4))
    (hf : Function.Surjective f) (hKernel : Nat.card f.ker = 27) :
    ∃ R : Subgroup G, Nat.card R = 4 ∧ R.map f = alternatingGroup.kleinFour (Fin 4) ∧
      Disjoint f.ker R ∧ f.ker ⊔ Subgroup.normalizer (R : Set G) = ⊤ ∧
      f.ker ⊓ Subgroup.normalizer (R : Set G) = f.ker ⊓ Subgroup.centralizer (R : Set G) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let L := alternatingGroup.kleinFour (Fin 4)
  let H := L.comap f
  let : L.Normal := alternatingGroup.normal_kleinFour (by simp)
  let : H.Normal := inferInstance
  have hKH : f.ker ≤ H := by
    intro x hx
    change f x ∈ L
    rw [MonoidHom.mem_ker.mp hx]
    exact L.one_mem
  have hL : Nat.card L = 4 := alternatingGroup.kleinFour_card_of_card_eq_four (by simp)
  have hLi : L.index = 3 := by
    have h := L.card_mul_index
    rw [hL, alternatingGroup.card_of_card_eq_four (by simp)] at h
    omega
  have hH : Nat.card H = 108 := by
    have h := H.card_mul_index
    rw [L.index_comap_of_surjective hf, hLi, hG] at h
    omega
  let P : Sylow 2 H := Classical.choice inferInstance
  have hP : Nat.card P = 4 := (sylow_card_index_of_card_eq_prime_pow_mul P
    (a := 2) (k := 27) hH (by decide)).1
  let R : Subgroup G := (P : Subgroup H).map H.subtype
  have hR : Nat.card R = 4 := (Subgroup.card_map_of_injective H.subtype_injective).trans hP
  have hKR : f.ker ⊔ R = H := by
    let K' := f.ker.subgroupOf H
    have hK' : Nat.card K' = 27 := (Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe hKH).toEquiv).trans hKernel
    have hc : K'.IsComplement' (P : Subgroup H) :=
      Subgroup.isComplement'_of_coprime (by rw [hK', hP, hH]) (by rw [hK', hP]; decide)
    have h := congrArg (fun S : Subgroup H => S.map H.subtype) hc.sup_eq_top
    rw [Subgroup.map_sup, show K'.map H.subtype = f.ker by
      rw [Subgroup.subgroupOf_map_subtype, inf_of_le_left hKH], Subgroup.map_top,
      Subgroup.range_subtype] at h
    exact h
  have hRmap : R.map f = L := by
    have h := congrArg (fun S : Subgroup G => S.map f) hKR
    rw [Subgroup.map_sup, Subgroup.map_ker_self, bot_sup_eq,
      show H.map f = L from Subgroup.map_comap_eq_self_of_surjective hf L] at h
    exact h
  have hDisj : Disjoint f.ker R := Subgroup.disjoint_of_coprime_natCard (by rw [hKernel, hR]; decide)
  have hTop : f.ker ⊔ Subgroup.normalizer (R : Set G) = ⊤ := by
    have hFrattini : Subgroup.normalizer (R : Set G) ⊔ H = ⊤ := P.normalizer_sup_eq_top
    apply top_unique
    rw [← hFrattini, ← hKR]
    exact sup_le le_sup_right (sup_le le_sup_left (Subgroup.le_normalizer.trans le_sup_right))
  exact ⟨R, hR, hRmap, hDisj, hTop, inf_normalizer_eq_inf_centralizer_of_disjoint _ _ hDisj⟩

end Erdos1160

/-- info: 'Erdos1160.order_three_hundred_twenty_four_klein_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_three_hundred_twenty_four_klein_normalizer
