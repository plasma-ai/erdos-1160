module

public import Mathlib.GroupTheory.Sylow
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Fixed points of a Sylow seven inverter

In the action on 36 Sylow seven subgroups, a Sylow seven subgroup fixes
only itself. An element inverting that subgroup fixes at most one point
in each of its other orbits.
-/

@[expose] public section

open MulAction

namespace Erdos1160

/-- In the action on the Sylow seven subgroups, a Sylow seven subgroup
fixes only itself. -/
theorem sylow_seven_fixedPoints_eq_singleton {G : Type*} [Group G] (P : Sylow 7 G) :
    fixedPoints P (Sylow 7 G) = {P} := by
  ext Q
  calc
    Q ∈ fixedPoints P (Sylow 7 G) ↔ P.toSubgroup ≤ Q.toSubgroup :=
      P.isPGroup'.sylow_mem_fixedPoints_iff
    _ ↔ Q.toSubgroup = P.toSubgroup := ⟨P.3 Q.2, ge_of_eq⟩
    _ ↔ Q ∈ ({P} : Set (Sylow 7 G)) := Sylow.ext_iff.symm.trans Set.mem_singleton_iff.symm

/-- An element inverting a Sylow seven subgroup fixes at most six Sylow
seven subgroups in an action of degree 36. -/
theorem sylow_seven_fixedBy_card_le_six_of_inversion {G : Type*} [Group G] [Finite G]
    (hcard : ∀ P : Sylow 7 G, Nat.card P = 7) (hdeg : Nat.card (Sylow 7 G) = 36)
    (P : Sylow 7 G) {t : G} (hfix : t • P = P)
    (hinv : ∀ z : P, t * (z : G) = (z : G)⁻¹ * t) :
    Nat.card (fixedBy (Sylow 7 G) t) ≤ 6 := by
  classical
  let : Fact (Nat.card P).Prime := ⟨(hcard P).symm ▸ Nat.prime_seven⟩
  have hstab (Q : Sylow 7 G) (hQ : Q ≠ P) : stabilizer P Q = ⊥ := by
    apply (stabilizer P Q).eq_bot_or_eq_top_of_prime_card.resolve_right
    intro htop
    have hQfix : Q ∈ fixedPoints P (Sylow 7 G) := by
      refine mem_fixedPoints.mpr fun a => mem_stabilizer_iff.mp ?_
      rw [htop]
      exact Subgroup.mem_top a
    rw [sylow_seven_fixedPoints_eq_singleton P] at hQfix
    exact hQ (Set.mem_singleton_iff.mp hQfix)
  let F := fixedBy (Sylow 7 G) t
  let p₀ : F := ⟨P, mem_fixedBy.mpr hfix⟩
  let D := ({p₀} : Set F)ᶜ
  let f : P × D → Sylow 7 G := fun a => a.1 • a.2.val.val
  have hf : Function.Injective f := by
    rintro ⟨a, x⟩ ⟨b, y⟩ h
    let c : P := b⁻¹ * a
    have hxy : c • x.val.val = y.val.val := by
      change a • x.val.val = b • y.val.val at h
      change (b⁻¹ * a) • x.val.val = y.val.val
      rw [mul_smul, h, inv_smul_smul]
    have htx : t • x.val.val = x.val.val := mem_fixedBy.mp x.val.property
    have hty : t • y.val.val = y.val.val := mem_fixedBy.mp y.val.property
    have hxy' : c⁻¹ • x.val.val = y.val.val := calc
      _ = ((c : G)⁻¹ * t) • x.val.val := by
        change (c : G)⁻¹ • x.val.val = _
        rw [mul_smul, htx]
      _ = t • ((c : G) • x.val.val) := by rw [← hinv c, mul_smul]
      _ = _ := by
        change t • (c • x.val.val) = _
        rw [hxy, hty]
    have hxP : x.val.val ≠ P := fun hx => x.property (Set.mem_singleton_iff.mpr (Subtype.ext hx))
    have hcsq : c ^ 2 = 1 := by
      have hc : c ^ 2 ∈ stabilizer P x.val.val := by
        apply mem_stabilizer_iff.mpr
        rw [pow_two, mul_smul, hxy, ← hxy', smul_inv_smul]
      simpa only [hstab x.val.val hxP, Subgroup.mem_bot] using hc
    have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hcsq) (hcard P ▸ orderOf_dvd_natCard c)
    have hc : c = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp (by
      simpa only [show Nat.gcd 2 7 = 1 by decide] using hd))
    have hba : b = a := inv_mul_eq_one.mp hc
    have hxy'' : x.val.val = y.val.val := by simpa only [hc, one_smul] using hxy
    exact Prod.ext hba.symm (Subtype.ext (Subtype.ext hxy''))
  have hcount := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, hcard P, hdeg] at hcount
  have hsum := Set.ncard_add_ncard_compl ({p₀} : Set F)
  rw [Set.ncard_singleton, ← Nat.card_coe_set_eq] at hsum
  change 1 + Nat.card D = Nat.card F at hsum
  change Nat.card F ≤ 6
  omega

/-- info: 'Erdos1160.sylow_seven_fixedPoints_eq_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sylow_seven_fixedPoints_eq_singleton

/-- info: 'Erdos1160.sylow_seven_fixedBy_card_le_six_of_inversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sylow_seven_fixedBy_card_le_six_of_inversion

end Erdos1160
