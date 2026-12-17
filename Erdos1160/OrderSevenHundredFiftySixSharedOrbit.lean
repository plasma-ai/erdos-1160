module

public import Mathlib.GroupTheory.Sylow
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Shared Sylow three subgroups at order 756

An intersection of order three forces an orbit of length nine. A
length-twenty-seven orbit would contain every other Sylow subgroup,
so one shared line excludes all trivial intersections. Counting
ordered pairs of distinct Sylow subgroups then bounds the shared lines.
-/

@[expose] public section

open MulAction
open scoped Pointwise

namespace Erdos1160

/-- An order-three subgroup contained in two different Sylow three subgroups. -/
def IsSharedOrderThreeLine756 {G : Type*} [Group G] [Fact (Nat.Prime 3)]
    (R : Subgroup G) : Prop :=
  Nat.card R = 3 ∧ ∃ P Q : Sylow 3 G, P ≠ Q ∧ R ≤ (P : Subgroup G) ∧ R ≤ (Q : Subgroup G)

private theorem card_other756 {X : Type*} [Finite X] (a : X) :
    Nat.card {x : X // x ≠ a} + 1 = Nat.card X := by
  have h := Set.ncard_add_ncard_compl ({a} : Set X)
  rw [Set.ncard_singleton] at h
  change 1 + Nat.card {x : X // x ≠ a} = Nat.card X at h
  exact (Nat.add_comm _ _).trans h

private theorem card_distinct_pairs756 {X : Type*} [Finite X] :
    Nat.card (Σ a : X, {b : X // b ≠ a}) = Nat.card X * (Nat.card X - 1) := by
  classical
  let : Fintype X := Fintype.ofFinite X
  rw [Nat.card_sigma]
  have h (a : X) : Nat.card {b : X // b ≠ a} = Nat.card X - 1 := by
    have h' := card_other756 a
    omega
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, Nat.card_eq_fintype_card]

private theorem sylow_three_orbit_mul_inf_card756 {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 3)] (P Q : Sylow 3 G)
    (hn : Subgroup.normalizer (Q : Set G) = (Q : Subgroup G)) :
    Nat.card (MulAction.orbit (P : Subgroup G) Q) *
      Nat.card ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) = Nat.card P := by
  have hstab : (MulAction.stabilizer (P : Subgroup G) Q).map (P : Subgroup G).subtype =
      (P : Subgroup G) ⊓ (Q : Subgroup G) := by
    ext x
    constructor
    · rintro ⟨g, hg, rfl⟩
      have hfix : (g : G) • Q = Q := MulAction.mem_stabilizer_iff.mp hg
      have hmem := Sylow.smul_eq_iff_mem_normalizer.mp hfix
      rw [hn] at hmem
      exact ⟨g.property, hmem⟩
    · intro hx
      refine ⟨⟨x, hx.1⟩, MulAction.mem_stabilizer_iff.mpr ?_, rfl⟩
      change x • Q = Q
      exact Sylow.smul_eq_iff_mem_normalizer.mpr (by rw [hn]; exact hx.2)
  have hcard : Nat.card (MulAction.stabilizer (P : Subgroup G) Q) =
      Nat.card ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) := by
    rw [← hstab, Subgroup.card_map_of_injective (P : Subgroup G).subtype_injective]
  have h := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (P : Subgroup G) Q)
  rwa [Nat.card_prod, hcard] at h

private theorem all_sylow_three_intersections_card_three756
    {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 3)]
    (hn3 : Nat.card (Sylow 3 G) = 28)
    (hP : ∀ P : Sylow 3 G, Nat.card P = 27)
    (hn : ∀ Q : Sylow 3 G, Subgroup.normalizer (Q : Set G) = (Q : Subgroup G))
    (hinf : ∀ P Q : Sylow 3 G, P ≠ Q →
      Nat.card ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) = 1 ∨
        Nat.card ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) = 3)
    (hshared : ∃ R : Subgroup G, IsSharedOrderThreeLine756 R)
    (P Q : Sylow 3 G) (hne : P ≠ Q) :
    Nat.card ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) = 3 := by
  classical
  rcases hinf P Q hne with hQ | hQ
  · exfalso
    obtain ⟨R, hR, P₀, Q₀, hne₀, hRP₀, hRQ₀⟩ := hshared
    have h₀ : Nat.card ((P₀ : Subgroup G) ⊓ (Q₀ : Subgroup G) : Subgroup G) = 3 := by
      refine (hinf P₀ Q₀ hne₀).resolve_left ?_
      intro h
      have hd := Subgroup.card_dvd_of_le (le_inf hRP₀ hRQ₀)
      rw [hR, h] at hd
      exact (by decide : ¬ 3 ∣ 1) hd
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P₀ P
    let T : Sylow 3 G := g • Q₀
    have hTne : T ≠ P := by
      intro h
      exact hne₀ (smul_left_cancel g (hg.trans h.symm))
    have hT : Nat.card ((P : Subgroup G) ⊓ (T : Subgroup G) : Subgroup G) = 3 := by
      rw [← hg, show T = g • Q₀ from rfl]
      let f : G →* G := (MulAut.conj g).toMonoidHom
      have hf : Function.Injective f := (MulAut.conj g).injective
      change Nat.card ((P₀ : Subgroup G).map f ⊓ (Q₀ : Subgroup G).map f : Subgroup G) = 3
      rwa [← Subgroup.map_inf _ _ f hf, Subgroup.card_map_of_injective hf]
    have hQorb := sylow_three_orbit_mul_inf_card756 P Q (hn Q)
    rw [hQ, mul_one, hP P] at hQorb
    have hTorb := sylow_three_orbit_mul_inf_card756 P T (hn T)
    rw [hT, hP P] at hTorb
    have hsub : MulAction.orbit (P : Subgroup G) Q ⊆ ({P} : Set (Sylow 3 G))ᶜ := by
      intro x hx
      change x ≠ P
      obtain ⟨p, rfl⟩ := MulAction.mem_orbit_iff.mp hx
      have hp : (p : G) • P = P :=
        Sylow.smul_eq_iff_mem_normalizer.mpr (by rw [hn P]; exact p.property)
      intro h
      apply hne
      exact smul_left_cancel (p : G) (hp.trans h.symm)
    have heq : MulAction.orbit (P : Subgroup G) Q = ({P} : Set (Sylow 3 G))ᶜ := by
      apply Set.eq_of_subset_of_ncard_le hsub
      change Nat.card {S : Sylow 3 G // S ≠ P} ≤ Nat.card (MulAction.orbit (P : Subgroup G) Q)
      have h := card_other756 P
      omega
    have hmem : T ∈ MulAction.orbit (P : Subgroup G) Q := by
      rw [heq]
      exact hTne
    have hop : MulAction.orbit (P : Subgroup G) T = MulAction.orbit (P : Subgroup G) Q :=
      MulAction.orbit_eq_iff.mpr hmem
    rw [hop] at hTorb
    omega
  · exact hQ

/-- If an order-three line is shared, there are at least 63 shared lines. -/
theorem card_shared_order_three_lines_ge_sixty_three756
    {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 3)]
    (hn3 : Nat.card (Sylow 3 G) = 28)
    (hP : ∀ P : Sylow 3 G, Nat.card P = 27)
    (hn : ∀ Q : Sylow 3 G, Subgroup.normalizer (Q : Set G) = (Q : Subgroup G))
    (hinf : ∀ P Q : Sylow 3 G, P ≠ Q →
      Nat.card ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) = 1 ∨
        Nat.card ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) = 3)
    (hf : ∀ R : Subgroup G, IsSharedOrderThreeLine756 R →
      Nat.card {P : Sylow 3 G // R ≤ (P : Subgroup G)} = 4)
    (hshared : ∃ R : Subgroup G, IsSharedOrderThreeLine756 R) :
    63 ≤ Nat.card {R : Subgroup G // IsSharedOrderThreeLine756 R} := by
  classical
  let : Finite (Subgroup G) := Finite.of_injective (fun R : Subgroup G => (R : Set G))
    SetLike.coe_injective
  let X := Sylow 3 G
  let L := {R : Subgroup G // IsSharedOrderThreeLine756 R}
  let D := Σ a : X, {b : X // b ≠ a}
  let Y (r : L) := {P : X // (r : Subgroup G) ≤ (P : Subgroup G)}
  let E := Σ r : L, Σ a : Y r, {b : Y r // b ≠ a}
  let code (x : D) : E :=
    let a := x.1
    let b := x.2.val
    let r : Subgroup G := (a : Subgroup G) ⊓ (b : Subgroup G)
    let w : L := ⟨r, all_sylow_three_intersections_card_three756 hn3 hP hn hinf hshared
      a b (Ne.symm x.2.property), a, b, Ne.symm x.2.property, inf_le_left, inf_le_right⟩
    ⟨w, ⟨⟨a, inf_le_left⟩, ⟨⟨b, inf_le_right⟩,
      fun h => x.2.property (congrArg Subtype.val h)⟩⟩⟩
  let decode (x : E) : D :=
    ⟨x.2.1.val, ⟨x.2.2.val.val, fun h => x.2.2.property (Subtype.ext h)⟩⟩
  have hinj : Function.Injective code := fun _ _ h => congrArg decode h
  have hD : Nat.card D = 756 := by
    change Nat.card (Σ a : X, {b : X // b ≠ a}) = 756
    rw [card_distinct_pairs756, show Nat.card X = 28 from hn3]
  have hE : Nat.card E = Nat.card L * 12 := by
    let : Fintype L := Fintype.ofFinite L
    change Nat.card (Σ r : L, Σ a : Y r, {b : Y r // b ≠ a}) = Nat.card L * 12
    rw [Nat.card_sigma]
    have h (r : L) : Nat.card (Σ a : Y r, {b : Y r // b ≠ a}) = 12 := by
      rw [card_distinct_pairs756, show Nat.card (Y r) = 4 from hf r r.property]
    simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, Nat.card_eq_fintype_card]
  have hle := Nat.card_le_card_of_injective code hinj
  rw [hD, hE] at hle
  exact show 63 ≤ Nat.card L by omega

end Erdos1160

/-- info: 'Erdos1160.card_shared_order_three_lines_ge_sixty_three756' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_shared_order_three_lines_ge_sixty_three756
