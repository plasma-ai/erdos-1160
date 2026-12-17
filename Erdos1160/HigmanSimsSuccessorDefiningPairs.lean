module

public import Erdos1160.HigmanSimsWeightedCommutator

/-!
# Defining pairs from the preceding layer and the fixed core
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G]

/-- The ordinary lower central factor indexed with the ambient group at zero. -/
abbrev SimsOrdinaryLayer (G : Type*) [Group G] (n : ℕ) :=
  ((⊤ : Subgroup G).lowerCentralSeries n) ⧸
    ((⊤ : Subgroup G).lowerCentralSeries (n + 1)).subgroupOf ((⊤ : Subgroup G).lowerCentralSeries n)

/-- The actual bracket lift of a predecessor mark and a core mark. -/
def simsSuccessorPairLift {n : ℕ} (u : (⊤ : Subgroup G).lowerCentralSeries n) (x : G) :
    (⊤ : Subgroup G).lowerCentralSeries (n + 1) :=
  ⟨⁅(u : G), x⁆, commutator_mem_commutator u.property (mem_top x)⟩

/-- Read the actual bracket lift in the next ordinary lower central factor. -/
def simsSuccessorPairMark {n : ℕ} (u : (⊤ : Subgroup G).lowerCentralSeries n) (x : G) :
    SimsOrdinaryLayer G (n + 1) :=
  QuotientGroup.mk' _ (simsSuccessorPairLift u x)

/-- Generation by projected marks gives the generation statement modulo
which the actual marks are used at the next stage. -/
theorem simsOrdinaryLayer_lifts_sup_eq {I : Type*} {n : ℕ}
    (u : I → (⊤ : Subgroup G).lowerCentralSeries n)
    (hgen : closure (Set.range fun i => QuotientGroup.mk'
      (((⊤ : Subgroup G).lowerCentralSeries (n + 1)).subgroupOf ((⊤ : Subgroup G).lowerCentralSeries n))
      (u i)) = ⊤) :
    closure (Set.range fun i => (u i : G)) ⊔ (⊤ : Subgroup G).lowerCentralSeries (n + 1) =
      (⊤ : Subgroup G).lowerCentralSeries n := by
  let L := (⊤ : Subgroup G).lowerCentralSeries
  let A := L n
  let N := (L (n + 1)).subgroupOf A
  let q := QuotientGroup.mk' N
  have hmap : (closure (Set.range u)).map q = ⊤ := by
    rw [MonoidHom.map_closure, ← Set.range_comp]
    exact hgen
  have hsup : closure (Set.range u) ⊔ N = ⊤ := by
    rw [sup_comm, ← QuotientGroup.comap_map_mk' N, hmap, comap_top]
  have ha : L (n + 1) ≤ A := (⊤ : Subgroup G).lowerCentralSeries_antitone (Nat.le_succ n)
  have h := congrArg (Subgroup.map A.subtype) hsup
  rw [Subgroup.map_sup, MonoidHom.map_closure, ← Set.range_comp,
    map_subgroupOf_eq_of_le ha, Subgroup.map_top, Subgroup.range_subtype] at h
  exact h

/-- The next layer is generated modulo its successor by the brackets of
preceding-layer marks with the fixed generating set. -/
theorem simsSuccessorBracketPairs_sup_eq (n : ℕ) (s t : Set G)
    (hs : closure s = ⊤) (ht : t ⊆ ((⊤ : Subgroup G).lowerCentralSeries n : Set G))
    (hgen : (⊤ : Subgroup G).lowerCentralSeries n ≤
      closure t ⊔ (⊤ : Subgroup G).lowerCentralSeries (n + 1)) :
    closure {z : G | ∃ a ∈ t, ∃ b ∈ s, ⁅a, b⁆ = z} ⊔
      (⊤ : Subgroup G).lowerCentralSeries (n + 2) = (⊤ : Subgroup G).lowerCentralSeries (n + 1) := by
  let L := (⊤ : Subgroup G).lowerCentralSeries
  let w : Set G := {z | ∃ a ∈ t, ∃ b ∈ s, ⁅a, b⁆ = z}
  let D := closure w ⊔ L (n + 2)
  have hw : closure w ≤ L (n + 1) := by
    rw [closure_le]
    rintro _ ⟨a, ha, b, _, rfl⟩
    exact commutator_mem_commutator (ht ha) (mem_top b)
  have hD : D ≤ L (n + 1) :=
    sup_le hw ((⊤ : Subgroup G).lowerCentralSeries_antitone (Nat.le_succ (n + 1)))
  have hnext : L (n + 2) ≤ D := le_sup_right
  let : D.Normal := commutator_top_right_le_iff.mp ((commutator_mono_left hD).trans hnext)
  have hpairs : ⁅closure t, closure s⁆ ≤ D := by
    apply simsCommutator_closure_le_of_normalizer D t s
    · rw [normalizer_eq_top]
      exact fun _ _ => mem_top _
    · rw [normalizer_eq_top]
      exact fun _ _ => mem_top _
    · intro a ha b hb
      exact (show closure w ≤ D from le_sup_left)
        (subset_closure (show ⁅a, b⁆ ∈ w from ⟨a, ha, b, hb, rfl⟩))
  rw [hs] at hpairs
  have hcover : L (n + 1) ≤ D := calc
    L (n + 1) = ⁅L n, ⊤⁆ := rfl
    _ ≤ ⁅closure t ⊔ L (n + 1), ⊤⁆ := commutator_mono_left hgen
    _ = ⁅closure t, ⊤⁆ ⊔ L (n + 2) := commutator_sup_right _ _ _
    _ ≤ D := sup_le hpairs hnext
  exact le_antisymm hD hcover

/-- The actual ordered pair positions cover a generating family of the next
factor. The pair count is the prior marking size times the core size. -/
theorem simsSuccessorPairMarks_generate {I J : Type*} {n : ℕ}
    (u : I → (⊤ : Subgroup G).lowerCentralSeries n) (x : J → G)
    (hx : closure (Set.range x) = ⊤)
    (hu : (⊤ : Subgroup G).lowerCentralSeries n ≤ closure (Set.range fun i => (u i : G)) ⊔
      (⊤ : Subgroup G).lowerCentralSeries (n + 1)) :
    closure (Set.range fun a : I × J => simsSuccessorPairMark (u a.1) (x a.2)) = ⊤ := by
  let L := (⊤ : Subgroup G).lowerCentralSeries
  let A := L (n + 1)
  let B := L (n + 2)
  let N := B.subgroupOf A
  let q := QuotientGroup.mk' N
  let lift (a : I × J) : A := simsSuccessorPairLift (u a.1) (x a.2)
  let t := Set.range fun i => (u i : G)
  let s := Set.range x
  let w : Set G := {z | ∃ a ∈ t, ∃ b ∈ s, ⁅a, b⁆ = z}
  have ht : t ⊆ (L n : Set G) := by
    rintro _ ⟨i, rfl⟩
    exact (u i).property
  have hcover : closure w ⊔ B = A := simsSuccessorBracketPairs_sup_eq n s t hx ht hu
  have hw : Set.range (A.subtype ∘ lift) = w := by
    ext z
    constructor
    · rintro ⟨⟨i, j⟩, rfl⟩
      exact ⟨u i, ⟨i, rfl⟩, x j, ⟨j, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      exact ⟨(i, j), rfl⟩
  have hB : B ≤ A := (⊤ : Subgroup G).lowerCentralSeries_antitone (Nat.le_succ (n + 1))
  have hAB : closure (Set.range lift) ⊔ N = ⊤ := by
    apply Subgroup.map_injective A.subtype_injective
    rw [Subgroup.map_sup, MonoidHom.map_closure, ← Set.range_comp, hw, Subgroup.map_top,
      Subgroup.range_subtype]
    change closure w ⊔ (B.subgroupOf A).map A.subtype = A
    rw [subgroupOf_map_subtype, inf_eq_left.mpr hB, hcover]
  have hp := congrArg (Subgroup.map q) hAB
  rw [Subgroup.map_sup, QuotientGroup.map_mk'_self, sup_bot_eq, MonoidHom.map_closure,
    ← Set.range_comp, Subgroup.map_top_of_surjective q (QuotientGroup.mk'_surjective N)] at hp
  exact hp

/-- Every ordinary lower central factor is abelian. -/
theorem simsOrdinaryLayer_isMulCommutative (G : Type*) [Group G] (n : ℕ) :
    IsMulCommutative (SimsOrdinaryLayer G n) := by
  let L := (⊤ : Subgroup G).lowerCentralSeries
  apply Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr
  intro g hg
  change (g : G) ∈ L (n + 1)
  have h := mem_map_of_mem (L n).subtype hg
  rw [Subgroup.map_subtype_commutator] at h
  exact commutator_mono_right (K₁ := L n) (K₂ := ⊤) le_top h

end Erdos1160.Higman
