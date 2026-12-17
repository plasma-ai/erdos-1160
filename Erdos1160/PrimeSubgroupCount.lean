module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Counting prime-order subgroups

The nonidentity elements of distinct subgroups of the same prime order are
disjoint, and every element of that order generates one such subgroup.
-/

@[expose] public section

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G]

/-- Elements of order `p` correspond to nonidentity elements of subgroups of order `p`. -/
theorem card_orderOf_eq_prime {p : ℕ} [Fact p.Prime] :
    Nat.card {x : G // orderOf x = p} =
      (p - 1) * Nat.card {H : Subgroup G // Nat.card H = p} := by
  classical
  let T := {H : Subgroup G // Nat.card H = p}
  let F (H : T) := {x : H.val // x ≠ 1}
  have horder (H : T) (x : F H) : orderOf (x.val : G) = p := by
    have hpow : x.val ^ p = 1 :=
      (congrArg (fun n : ℕ => x.val ^ n) H.property).symm.trans pow_card_eq_one'
    have hne : (x.val : G) ≠ 1 := fun h => x.property (Subtype.ext h)
    exact orderOf_eq_prime (congrArg ((↑) : H.val → G) hpow) hne
  have hgen (H : T) (x : F H) : Subgroup.zpowers (x.val : G) = H.val := by
    refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le_of_mem x.val.property) ?_
    rw [Nat.card_zpowers, horder, H.property]
  let f (x : Σ H : T, F H) : {g : G // orderOf g = p} :=
    ⟨x.2.val, horder x.1 x.2⟩
  have hinj : Function.Injective f := by
    rintro ⟨H, x⟩ ⟨K, y⟩ h
    have hxy : (x.val : G) = (y.val : G) := congrArg Subtype.val h
    have hHK : H = K := Subtype.ext
      ((hgen H x).symm.trans ((congrArg Subgroup.zpowers hxy).trans (hgen K y)))
    subst K
    exact congrArg (Sigma.mk H) (Subtype.ext (Subtype.ext hxy))
  have hsurj : Function.Surjective f := by
    intro g
    let H : T := ⟨Subgroup.zpowers g.val, (Nat.card_zpowers _).trans g.property⟩
    let x : H.val := ⟨g.val, Subgroup.mem_zpowers _⟩
    have hne : x ≠ 1 := by
      intro h
      have hg : g.val = 1 := congrArg Subtype.val h
      have hp : p ≠ 1 := (Fact.out (p := p.Prime)).ne_one
      exact hp (g.property.symm.trans (orderOf_eq_one_iff.mpr hg))
    exact ⟨⟨H, x, hne⟩, rfl⟩
  have hcard (H : T) : Nat.card (F H) = p - 1 := by
    have hsize : Nat.card (F H) + 1 = p := by
      rw [← Finite.card_option, Nat.card_congr (Equiv.optionSubtypeNe (1 : H.val)), H.property]
    omega
  let : Finite (Subgroup G) := Finite.of_injective (fun H : Subgroup G => (H : Set G))
    SetLike.coe_injective
  let : Fintype T := Fintype.ofFinite T
  change _ = (p - 1) * Nat.card T
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩), Nat.card_sigma]
  simp only [hcard, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, mul_comm]

/-- The nonidentity elements of the prime-order subgroups and the identity
give a lower bound on the order of the group. -/
theorem prime_subgroups_card_bound {p : ℕ} [Fact p.Prime] :
    (p - 1) * Nat.card {H : Subgroup G // Nat.card H = p} + 1 ≤ Nat.card G := by
  classical
  let f (x : {g : G // orderOf g = p}) : {g : G // g ≠ 1} :=
    ⟨x.val, fun h => (Fact.out (p := p.Prime)).ne_one
      (x.property.symm.trans (orderOf_eq_one_iff.mpr h))⟩
  have hinj : Function.Injective f := fun _ _ h =>
    Subtype.ext (congrArg (fun y : {g : G // g ≠ 1} => y.val) h)
  have hbound := Nat.card_le_card_of_injective f hinj
  have hcard : Nat.card {g : G // g ≠ 1} + 1 = Nat.card G := by
    rw [← Finite.card_option, Nat.card_congr (Equiv.optionSubtypeNe (1 : G))]
  rw [← card_orderOf_eq_prime]
  omega

/-- Each subgroup of order three accounts for two distinct nonidentity elements. -/
theorem three_subgroups_card_bound :
    2 * Nat.card {H : Subgroup G // Nat.card H = 3} + 1 ≤ Nat.card G := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact prime_subgroups_card_bound (G := G) (p := 3)

end Erdos1160

/-- info: 'Erdos1160.three_subgroups_card_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.three_subgroups_card_bound
