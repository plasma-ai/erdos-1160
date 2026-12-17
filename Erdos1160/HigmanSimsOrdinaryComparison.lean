module

public import Erdos1160.HigmanSimsFrattiniLift
public import Erdos1160.HigmanSimsHallWittComparison

/-!
# Projecting paired commutators to the ordinary second quotient
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup
open scoped commutatorElement

variable {P G : Type*} [Group P] [Group G]

/-- An actual raw commutator regarded as an element of the derived subgroup. -/
def simsDerivedCommutator (x y : P) : commutator P :=
  ⟨⁅x, y⁆, commutator_mem_commutator (mem_top x) (mem_top y)⟩

/-- A surjective projection of paired groups induces a projection of their
ordinary second layers. -/
def simsOrdinarySecondProjection (p : P →* G) (hp : Function.Surjective p) :
    commutator P →* OrdinarySecondQuotient G :=
  (QuotientGroup.mk' (((⊤ : Subgroup G).lowerCentralSeries 2).subgroupOf (commutator G))).comp
    ((p.comp (commutator P).subtype).codRestrict (commutator G) (fun x => by
      change p (x : P) ∈ commutator G
      rw [← map_commutator_of_surjective hp]
      exact mem_map_of_mem p x.property))

theorem simsOrdinarySecondProjection_surjective (p : P →* G) (hp : Function.Surjective p) :
    Function.Surjective (simsOrdinarySecondProjection p hp) := by
  intro v
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective
    (((⊤ : Subgroup G).lowerCentralSeries 2).subgroupOf (commutator G)) v
  have hu : (u : G) ∈ (commutator P).map p := by
    rw [map_commutator_of_surjective hp]
    exact u.property
  obtain ⟨z, hz, he⟩ := hu
  refine ⟨⟨z, hz⟩, ?_⟩
  exact congrArg (QuotientGroup.mk'
    (((⊤ : Subgroup G).lowerCentralSeries 2).subgroupOf (commutator G))) (Subtype.ext he)

theorem simsOrdinarySecondProjection_commutator (p : P →* G) (hp : Function.Surjective p)
    (x y : P) :
    simsOrdinarySecondProjection p hp (simsDerivedCommutator x y) =
      ordinarySecondCommutator (p x) (p y) :=
  congrArg (QuotientGroup.mk'
    (((⊤ : Subgroup G).lowerCentralSeries 2).subgroupOf (commutator G)))
    (Subtype.ext (map_commutatorElement p x y))

/-- The comparison subgroup consists of elements projecting to the
third lower-central subgroup. -/
abbrev SimsThirdComparisonSubgroup (p : P →* G) : Subgroup P :=
  ((⊤ : Subgroup G).lowerCentralSeries 2).comap p

theorem simsComparisonDerived_brackets (p : P →* G) (hp : Function.Surjective p) :
    ⁅commutator P, ⊤⁆ ≤ SimsThirdComparisonSubgroup p := by
  apply commutator_le.mpr
  intro u hu z _
  change p ⁅u, z⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries 2
  have he : p u ∈ commutator G := by
    rw [← map_commutator_of_surjective hp]
    exact mem_map_of_mem p hu
  rw [map_commutatorElement, show (2 : ℕ) = 1 + 1 by rfl, lowerCentralSeries_succ,
    top_lowerCentralSeries_one]
  exact commutator_mem_commutator he (mem_top (p z))

theorem simsOrdinarySecondProjection_ker_le (p : P →* G) (hp : Function.Surjective p) :
    (simsOrdinarySecondProjection p hp).ker.map (commutator P).subtype ≤
      SimsThirdComparisonSubgroup p := by
  rintro _ ⟨z, hz, rfl⟩
  have hz' : p (z : P) ∈ commutator G := by
    rw [← map_commutator_of_surjective hp]
    exact mem_map_of_mem p z.property
  change p (z : P) ∈ (⊤ : Subgroup G).lowerCentralSeries 2
  exact (QuotientGroup.eq_one_iff
    (N := ((⊤ : Subgroup G).lowerCentralSeries 2).subgroupOf (commutator G))
    (⟨p (z : P), hz'⟩ : commutator G)).mp hz

end Erdos1160.Higman
