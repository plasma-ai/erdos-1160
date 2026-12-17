module

public import Erdos1160.BinarySquareBasisParents
public import Erdos1160.HigmanBitCollection
import all Erdos1160.BinarySquareBasisParents
import all Erdos1160.FrattiniSquareParent
import all Erdos1160.FrattiniCoordinates

@[expose] public section

open Subgroup Erdos1160.Higman

namespace Erdos1160

/-- Every maximal subgroup has a proper image on the Frattini subgroup. -/
def NoSameFrattiniParent (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.index = 2 → (frattini H).map H.subtype ≠ frattini G

private theorem elementary_swap_mem {G : Type*} [Group G] [Finite G] (hp : IsPGroup 2 G)
    (x y : G) : classTwoSwap x y ∈ frattini G := by
  obtain ⟨v⟩ := frattini_binary_coordinates hp
  let q := v.toMonoidHom.comp (QuotientGroup.mk' (frattini G))
  have h := classTwoSwap_mem_ker q x y (Commute.all _ _)
  rwa [MonoidHom.ker_comp_of_injective _ _ v.injective, QuotientGroup.ker_mk'] at h

private theorem square_image_le {G : Type*} [Group G] [Finite G] (hp : IsPGroup 2 G) (H : Subgroup G) :
    (frattini H).map H.subtype ≤ frattini G := by
  rw [frattini_eq_square_closure (hp.to_subgroup H), MonoidHom.map_closure]
  apply (closure_le _).2
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact sq_mem_frattini_of_isPGroup_two hp (x : G)

private theorem coordinate_preimage_proper {G : Type*} [Group G] [Finite G] (hp : IsPGroup 2 G)
    (hn : NoSameFrattiniParent G) {d : ℕ} (e : frattini G ≃* Multiplicative (Fin d → ZMod 2))
    (H : Subgroup G) (hi : H.index = 2) :
    ((frattini H).map H.subtype).comap ((frattini G).subtype.comp e.symm.toMonoidHom) ≠ ⊤ := by
  intro h
  apply hn H hi
  refine le_antisymm (square_image_le hp H) ?_
  intro x hx
  let y : frattini G := ⟨x,hx⟩
  have hy := (eq_top_iff.mp h) (mem_top (e y))
  change ((e.symm (e y) : frattini G) : G) ∈ (frattini H).map H.subtype at hy
  simpa only [e.symm_apply_apply] using hy

private theorem square_basis_generates {G : Type*} [Group G] [Finite G] (hp : IsPGroup 2 G)
    (hn : NoSameFrattiniParent G) {d : ℕ} (x : Fin d → G)
    (e : frattini G ≃* Multiplicative (Fin d → ZMod 2))
    (hs : ∀ i, e (binaryFrattiniSquare hp (x i)) = Multiplicative.ofAdd (Pi.single i 1)) :
    closure (Set.range x) = ⊤ := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Group.IsNilpotent G := hp.isNilpotent
  by_contra h
  obtain ⟨H, hm, hH⟩ := (eq_top_or_exists_le_coatom _).resolve_left h
  let D := ((frattini H).map H.subtype).comap ((frattini G).subtype.comp e.symm.toMonoidHom)
  have hnD := coordinate_preimage_proper hp hn e H (hp.isCoatom_iff_index_eq_prime.mp hm)
  apply hnD
  apply top_unique
  intro z _
  apply binary_basis_sum_mem D z.toAdd
  intro j _
  rw [← hs]
  change ((e.symm (e (binaryFrattiniSquare hp (x j))) : frattini G) : G) ∈ (frattini H).map H.subtype
  rw [e.symm_apply_apply]
  let y : H := ⟨x j, hH (subset_closure (Set.mem_range_self j))⟩
  exact ⟨y ^ 2, sq_mem_frattini_of_isPGroup_two (hp.to_subgroup H) y, rfl⟩

/-- Off-diagonal commutators of the chosen square roots have only the two
coordinates belonging to their inputs. -/
private theorem square_basis_support {G : Type*} [Group G] [Finite G] (hp : IsPGroup 2 G)
    (hn : NoSameFrattiniParent G) {d : ℕ} (hr : Group.rank G = d) (x : Fin d → G)
    (e : frattini G ≃* Multiplicative (Fin d → ZMod 2))
    (hs : ∀ i, e (binaryFrattiniSquare hp (x i)) = Multiplicative.ofAdd (Pi.single i 1))
    (j k i : Fin d) (hji : j ≠ i) (hki : k ≠ i) :
    (e ⟨classTwoSwap (x j) (x k), elementary_swap_mem hp _ _⟩).toAdd i = 0 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Group.IsNilpotent G := hp.isNilpotent
  let s := (Finset.univ.erase i).image x
  have hc : s.card ≤ d - 1 := (Finset.card_image_le).trans_eq (by simp)
  have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
  have hne : closure (s : Set G) ≠ ⊤ := fun hh => (show ¬ Group.rank G ≤ d - 1 by omega)
    ((Group.rank_le hh).trans hc)
  obtain ⟨H, hm, hH⟩ := (eq_top_or_exists_le_coatom _).resolve_left hne
  let D := ((frattini H).map H.subtype).comap ((frattini G).subtype.comp e.symm.toMonoidHom)
  have hmem (l : Fin d) (hl : l ≠ i) : x l ∈ H :=
    hH (subset_closure (Finset.mem_image.mpr ⟨l, Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩, rfl⟩))
  apply missing_coordinate_zero D (coordinate_preimage_proper hp hn e H
    (hp.isCoatom_iff_index_eq_prime.mp hm)) i
  · intro l hl
    rw [← hs]
    change ((e.symm (e (binaryFrattiniSquare hp (x l))) : frattini G) : G) ∈ (frattini H).map H.subtype
    rw [e.symm_apply_apply]
    let y : H := ⟨x l,hmem l hl⟩
    exact ⟨y ^ 2, sq_mem_frattini_of_isPGroup_two (hp.to_subgroup H) y, rfl⟩
  · change ((e.symm (e ⟨classTwoSwap (x j) (x k), elementary_swap_mem hp _ _⟩) : frattini G) : G) ∈ (frattini H).map H.subtype
    rw [e.symm_apply_apply]
    let y : H := ⟨x j,hmem j hji⟩
    let z : H := ⟨x k,hmem k hki⟩
    exact ⟨classTwoSwap y z, elementary_swap_mem (hp.to_subgroup H) y z, rfl⟩

end Erdos1160
