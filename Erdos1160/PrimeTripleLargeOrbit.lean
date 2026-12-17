module

public import Erdos1160.PrimeTripleOrbitGraph
public import Erdos1160.PrimeTripleOrbitSizes

/-! # A suborbit of length 74 forces the forbidden rank-three action -/

@[expose] public section

open MulAction

namespace Erdos1160

theorem order16576_sylow_subdegree_eq_37 {G : Type*} [Group G] [Finite G]
    (P Q : Sylow 37 G) (hP : Nat.card P = 37) (hne : P ≠ Q)
    (hX : Nat.card (Sylow 37 G) = 112) (hH : Nat.card (stabilizer G P) = 148) :
    Nat.card (orbit (stabilizer G P) Q) = 37 := by
  classical
  let : Fact (Nat.Prime 37) := ⟨by decide⟩
  rcases order16576_sylow_subdegrees P Q hP hne hX hH with h | ⟨h74, htwo⟩
  · exact h.1
  exfalso
  let H := stabilizer G P
  let T := (orbit H Q)ᶜ \ {P}
  have hout (v : Sylow 37 G) (h : P ∈ orbit H v) : P = v := by
    obtain ⟨g, hg⟩ := h
    have h' : (g : G) • v = (g : G) • P := hg.trans g.property.symm
    exact ((smul_left_cancel_iff (g : G)).mp h').symm
  have hpc : P ∈ (orbit H Q)ᶜ := fun h => hne (hout Q h)
  have hT : T.ncard = 37 := by
    change ((orbit H Q)ᶜ \ {P}).ncard = 37
    rw [Set.ncard_sdiff_singleton_of_mem hpc]
    have hh := Set.ncard_add_ncard_compl (orbit H Q)
    change Nat.card (orbit H Q) + _ = _ at hh
    rw [show Nat.card (orbit H Q) = 74 from h74, hX] at hh
    omega
  obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero (show T.ncard ≠ 0 by omega)
  have hpy : P ≠ y := fun h => hy.2 h.symm
  have hsub : orbit H y ⊆ T := by
    intro w hw
    have he := orbit_eq_iff.mpr hw
    refine ⟨fun hwq => hy.1 (orbit_eq_iff.mp (he.symm.trans (orbit_eq_iff.mpr hwq))), ?_⟩
    rintro rfl
    exact hpy (hout y hw)
  have hle := Set.ncard_le_ncard hsub
  rw [hT] at hle
  change Nat.card (orbit H y) ≤ 37 at hle
  have hs := order16576_sylow_subdegrees P y hP hpy hX hH
  obtain ⟨h37, hfour⟩ := hs.resolve_right (fun h => by have hh : Nat.card (orbit H y) = 74 := h.1; omega)
  have heq : orbit H y = T := Set.eq_of_subset_of_ncard_le hsub (by
    rw [hT]
    exact h37.ge)
  apply false_of_112_suborbits P y Q hX hpy h37 hfour htwo
  intro v
  by_cases hv : v = P
  · exact Or.inl hv
  by_cases hq : v ∈ orbit H Q
  · exact Or.inr (Or.inr hq)
  · exact Or.inr (Or.inl (heq ▸ (show v ∈ T from ⟨hq, hv⟩)))

end Erdos1160
