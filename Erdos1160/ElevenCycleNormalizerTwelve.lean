module

public import Erdos1160.ElevenCycleInvolutionSign
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The normalizer of an order-eleven subgroup on twelve points
-/

@[expose] public section

open Equiv

namespace Erdos1160

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem card_centralizer_eleven_cycle (hX : Fintype.card X = 12) (a : Perm X)
    (ha : orderOf a = 11) : Nat.card (Subgroup.centralizer ({a} : Set (Perm X))) = 11 := by
  have hcycle := Perm.isCycle_of_prime_order' (σ := a)
    (ha.symm ▸ (by decide : Nat.Prime 11)) (by rw [hX, ha]; decide)
  have htype : a.cycleType = {11} := by rw [hcycle.cycleType, ← hcycle.orderOf, ha]
  rw [Perm.nat_card_centralizer, htype, hX]
  decide

private theorem card_centralizer_eleven_subgroup_dvd (hX : Fintype.card X = 12)
    (C : Subgroup (Perm X)) (hC : Nat.card C = 11) :
    Nat.card (Subgroup.centralizer (C : Set (Perm X))) ∣ 11 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := C) 11 (hC.symm ▸ dvd_rfl)
  have horder : orderOf (a : Perm X) = 11 := (Subgroup.orderOf_coe a).trans ha
  exact card_centralizer_eleven_cycle hX a horder ▸ Subgroup.card_dvd_of_le
    (Subgroup.centralizer_le (Set.singleton_subset_iff.mpr a.property))

/-- A subgroup of order eleven in degree twelve has normalizer order dividing 110. -/
theorem card_normalizer_eleven_perm_twelve_dvd (hX : Fintype.card X = 12)
    (C : Subgroup (Perm X)) (hC : Nat.card C = 11) :
    Nat.card (Subgroup.normalizer (C : Set (Perm X))) ∣ 110 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : IsCyclic C := isCyclic_of_prime_card hC
  let f := C.normalizerMonoidHom
  have hker : Nat.card f.ker ∣ 11 := by
    change Nat.card C.normalizerMonoidHom.ker ∣ 11
    rw [Subgroup.normalizerMonoidHom_ker, Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe (Subgroup.centralizer_le_normalizer (C : Set (Perm X)))).toEquiv]
    exact card_centralizer_eleven_subgroup_dvd hX C hC
  have hAut : Nat.card (MulAut C) = 10 := by rw [IsCyclic.card_mulAut, hC]; decide
  have hRange : Nat.card f.range ∣ 10 := hAut ▸ f.range.card_subgroup_dvd_card
  rw [← Subgroup.card_ker_mul_card_range f]
  exact Nat.mul_dvd_mul hker hRange

/-- A subgroup of order 22 of this normalizer contains an odd involution. -/
theorem exists_odd_mem_order_twenty_two_eleven_normalizer (hX : Fintype.card X = 12)
    (C D : Subgroup (Perm X)) (hC : Nat.card C = 11) (hD : Nat.card D = 22)
    (hle : D ≤ Subgroup.normalizer (C : Set (Perm X))) :
    ∃ b : D, Perm.sign (b : Perm X) = -1 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : IsCyclic C := isCyclic_of_prime_card hC
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := D) 2 (by rw [hD]; decide)
  let f := C.normalizerMonoidHom
  let t : Subgroup.normalizer (C : Set (Perm X)) := ⟨b, hle b.property⟩
  let α := f t
  have hbCard : orderOf (b : Perm X) = 2 := (Subgroup.orderOf_coe b).trans hb
  have hαne : α ≠ 1 := by
    intro ha
    have hc : t ∈ f.ker := MonoidHom.mem_ker.mpr ha
    have hc' : (b : Perm X) ∈ Subgroup.centralizer (C : Set (Perm X)) := by
      rwa [show f = C.normalizerMonoidHom from rfl, Subgroup.normalizerMonoidHom_ker] at hc
    let z : Subgroup.centralizer (C : Set (Perm X)) := ⟨b, hc'⟩
    have hz : orderOf z = 2 := (Subgroup.orderOf_coe z).symm.trans hbCard
    have hd := hz ▸ orderOf_dvd_natCard z
    exact (by decide : ¬ 2 ∣ 11) (hd.trans (card_centralizer_eleven_subgroup_dvd hX C hC))
  have hb2 : (b : Perm X) ^ 2 = 1 := hbCard ▸ pow_orderOf_eq_one (b : Perm X)
  have ht2 : t ^ 2 = 1 := Subtype.ext hb2
  have hα2 : α ^ 2 = 1 := by change f t ^ 2 = 1; rw [← map_pow, ht2, map_one]
  have hαfun (a : C) : α (α a) = a := by
    simpa only [pow_two, MulAut.mul_apply, MulAut.one_apply] using DFunLike.congr_fun hα2 a
  let : Fact (Nat.card C).Prime := ⟨hC.symm ▸ (by decide : Nat.Prime 11)⟩
  let F : Subgroup C := α.toMonoidHom.eqLocus (MonoidHom.id C)
  have hF : F = ⊥ := by
    refine F.eq_bot_or_eq_top_of_prime_card.resolve_right ?_
    intro htop
    apply hαne
    apply MulEquiv.ext
    intro a
    have ha : a ∈ F := htop.symm ▸ Subgroup.mem_top a
    exact ha
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := C) 11 (hC.symm ▸ dvd_rfl)
  have hfixed : α a * a ∈ F := by
    change α (α a * a) = α a * a
    rw [map_mul, hαfun, mul_comm' a (α a)]
  have hinv : α a * a = 1 := by rwa [hF, Subgroup.mem_bot] at hfixed
  have hconj : (b : Perm X) * (a : Perm X) * (b : Perm X)⁻¹ = (a : Perm X)⁻¹ :=
    congrArg Subtype.val (mul_eq_one_iff_eq_inv.mp hinv)
  exact ⟨b, sign_involution_inverting_eleven_cycle hX a b
    ((Subgroup.orderOf_coe a).trans ha) hb2 (mul_inv_eq_iff_eq_mul.mp hconj)⟩

end Erdos1160

/--
info: 'Erdos1160.card_normalizer_eleven_perm_twelve_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_normalizer_eleven_perm_twelve_dvd

/--
info: 'Erdos1160.exists_odd_mem_order_twenty_two_eleven_normalizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_odd_mem_order_twenty_two_eleven_normalizer
