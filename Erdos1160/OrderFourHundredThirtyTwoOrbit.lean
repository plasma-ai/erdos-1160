module

public import Mathlib.GroupTheory.Sylow
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# A three-element orbit on sixteen Sylow subgroups

A Sylow three subgroup fixes only itself on the set of Sylow three
subgroups. If none of its other orbits has size three, each has size
divisible by nine.
-/

@[expose] public section

open MulAction

namespace Erdos1160

/-- Each Sylow three subgroup has a three-element orbit on the others
when the Sylow count is sixteen. -/
theorem exists_sylow_three_orbit_card_three {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 3)] (P : Sylow 3 G) (hcard : Nat.card (Sylow 3 G) = 16) :
    ∃ Q : Sylow 3 G, Q ≠ P ∧ Nat.card (MulAction.orbit (P : Subgroup G) Q) = 3 := by
  classical
  let Ω := orbitRel.Quotient P (Sylow 3 G)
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
    have hfix : o.out ∈ fixedPoints P (Sylow 3 G) := by
      apply mem_fixedPoints_iff_card_orbit_eq_one.mpr
      rwa [← Nat.card_eq_fintype_card]
    have hle : (P : Subgroup G) ≤ o.out := P.isPGroup'.sylow_mem_fixedPoints_iff.mp hfix
    have heq : o.out = P := Sylow.ext (P.is_maximal' o.out.isPGroup' hle)
    exact (Quotient.out_eq' o).symm.trans (congrArg Quotient.mk'' heq)
  have hsum : Nat.card (Sylow 3 G) = ∑ o : Ω, f o := by
    rw [Nat.card_congr (selfEquivSigmaOrbits P (Sylow 3 G)), Nat.card_sigma]
  obtain ⟨o, ho⟩ : ∃ o : Ω, f o = 3 := by
    by_contra! hno
    have hdiv : 9 ∣ ∑ o ∈ Finset.univ.erase o₀, f o := by
      apply Finset.dvd_sum
      intro o hmem
      obtain ⟨r, hr⟩ := P.isPGroup'.card_orbit o.out
      change f o = 3 ^ r at hr
      have hr2 : 2 ≤ r := by
        by_contra! hrlt
        interval_cases r
        · exact (Finset.mem_erase.mp hmem).1 (hone o hr)
        · exact hno o hr
      exact hr ▸ pow_dvd_pow 3 hr2
    have hsplit := Finset.sum_erase_add (f := f) Finset.univ (Finset.mem_univ o₀)
    rw [hf₀, ← hsum, hcard] at hsplit
    have hs : (∑ o ∈ Finset.univ.erase o₀, f o) = 15 := by omega
    exact (by decide : ¬ 9 ∣ 15) (hs ▸ hdiv)
  refine ⟨o.out, ?_, ho⟩
  intro he
  have heq : o = o₀ := (Quotient.out_eq' o).symm.trans (congrArg Quotient.mk'' he)
  rw [heq, hf₀] at ho
  exact (by decide : 1 ≠ 3) ho

/--
info: 'Erdos1160.exists_sylow_three_orbit_card_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_sylow_three_orbit_card_three

end Erdos1160
