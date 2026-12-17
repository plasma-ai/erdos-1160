module

public import Mathlib.GroupTheory.Sylow
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Index-two intersections of Sylow subgroups

If the Sylow 2-subgroup count is three modulo four, the nonfixed orbits of
a Sylow 2-subgroup on the set of all Sylow 2-subgroups include an orbit
of size two.
-/

@[expose] public section

open MulAction

namespace Erdos1160

/-- Each Sylow 2-subgroup has an index-two intersection with another if
the number of Sylow 2-subgroups is three modulo four. -/
theorem exists_sylow_inf_relIndex_eq_two_of_card_modEq_three
    {G : Type*} [Group G] [Finite G] (P : Sylow 2 G)
    (h : Nat.card (Sylow 2 G) ≡ 3 [MOD 4]) :
    ∃ Q : Sylow 2 G, ((P : Subgroup G) ⊓ (Q : Subgroup G)).relIndex P = 2 ∧
      ((P : Subgroup G) ⊓ (Q : Subgroup G)).relIndex Q = 2 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Ω := orbitRel.Quotient P (Sylow 2 G)
  let o₀ : Ω := Quotient.mk'' P
  let : Fintype Ω := Fintype.ofFinite _
  let (o : Ω) : Fintype (orbit P o.out) := Fintype.ofFinite _
  let f (o : Ω) := Nat.card (orbit P o.out)
  have hPfix (g : P) : g • P = P :=
    Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.le_normalizer g.property)
  have ho₀ : o₀.out = P := by
    have hm : o₀.out ∈ orbit P P :=
      Quotient.exact' (show (Quotient.mk'' o₀.out : Ω) = Quotient.mk'' P from Quotient.out_eq' _)
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp hm
    exact hg.symm.trans (hPfix g)
  have hf₀ : f o₀ = 1 := by
    rw [show f o₀ = Nat.card (orbit P o₀.out) from rfl, Nat.card_eq_fintype_card]
    apply mem_fixedPoints_iff_card_orbit_eq_one.mp
    exact mem_fixedPoints.mpr (fun g => by rw [ho₀, hPfix])
  have hone (o : Ω) (ho : f o = 1) : o = o₀ := by
    have hfix : o.out ∈ fixedPoints P (Sylow 2 G) := by
      apply mem_fixedPoints_iff_card_orbit_eq_one.mpr
      rwa [← Nat.card_eq_fintype_card]
    have hle : (P : Subgroup G) ≤ o.out := P.isPGroup'.sylow_mem_fixedPoints_iff.mp hfix
    have heq : o.out = P := Sylow.ext (P.is_maximal' o.out.isPGroup' hle)
    exact (Quotient.out_eq' o).symm.trans (congrArg Quotient.mk'' heq)
  have hsum : Nat.card (Sylow 2 G) = ∑ o : Ω, f o := by
    let : Fintype (Sylow 2 G) := Fintype.ofFinite _
    rw [Nat.card_congr (selfEquivSigmaOrbits P (Sylow 2 G)),
      Nat.card_eq_fintype_card, Fintype.card_sigma]
    apply Finset.sum_congr
    · ext o
      simp
    · intro o _
      exact (Nat.card_eq_fintype_card (α := orbit P o.out)).symm
  obtain ⟨o, ho⟩ : ∃ o : Ω, f o = 2 := by
    by_contra! hno
    have hdiv : 4 ∣ ∑ o ∈ Finset.univ.erase o₀, f o := by
      apply Finset.dvd_sum
      intro o hmem
      obtain ⟨r, hr⟩ := P.isPGroup'.card_orbit o.out
      change f o = 2 ^ r at hr
      have hr2 : 2 ≤ r := by
        by_contra! hrlt
        interval_cases r
        · exact (Finset.mem_erase.mp hmem).1 (hone o hr)
        · exact hno o hr
      exact hr ▸ pow_dvd_pow 2 hr2
    have hsplit := Finset.sum_erase_add (f := f) Finset.univ (Finset.mem_univ o₀)
    rw [hf₀, ← hsum] at hsplit
    obtain ⟨d, hd⟩ := hdiv
    rw [hd] at hsplit
    change Nat.card (Sylow 2 G) % 4 = 3 % 4 at h
    omega
  let Q := o.out
  let R := (P : Subgroup G) ⊓ (Q : Subgroup G)
  have hstab : stabilizer P Q = R.subgroupOf P := by
    ext x
    change (x : G) • Q = Q ↔ (x : G) ∈ R
    rw [Sylow.smul_eq_iff_mem_normalizer,
      show R = (P : Subgroup G) ⊓ Subgroup.normalizer (Q : Sylow 2 G) from
        (P.isPGroup'.inf_normalizer_sylow Q).symm]
    exact ⟨fun hx => ⟨x.property, hx⟩, fun hx => hx.2⟩
  have hRP : R.relIndex P = 2 := by
    rw [Subgroup.relIndex, ← hstab, index_stabilizer, ← Nat.card_coe_set_eq]
    exact ho
  have hcard : Nat.card P = Nat.card Q :=
    P.card_eq_multiplicity.trans Q.card_eq_multiplicity.symm
  have hmul (S : Subgroup G) (hRS : R ≤ S) :
      R.relIndex S * Nat.card R = Nat.card S := by
    simpa only [inf_of_le_left hRS] using (Subgroup.relIndex_mul_card (H := R) (K := S))
  have hRQ : R.relIndex Q = 2 := Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := R))
    ((hmul Q inf_le_right).trans (hcard.symm.trans ((hmul P inf_le_left).symm.trans
      (congrArg (· * Nat.card R) hRP))))
  exact ⟨Q, hRP, hRQ⟩

end Erdos1160

/-- info: 'Erdos1160.exists_sylow_inf_relIndex_eq_two_of_card_modEq_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_sylow_inf_relIndex_eq_two_of_card_modEq_three
