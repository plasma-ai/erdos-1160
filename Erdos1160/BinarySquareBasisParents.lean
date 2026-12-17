module

public import Erdos1160.BinarySpanningPivots
public import Erdos1160.FrattiniSquareParentLayer
import all Erdos1160.FrattiniSquareParent
import all Erdos1160.FrattiniCoordinates

@[expose] public section

open Finset Subgroup

namespace Erdos1160

private theorem binary_cases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide

theorem square_mem_binary_frattini {G : Type*} [Group G] [Finite G] (hp : IsPGroup 2 G) (x : G) :
    x ^ 2 ∈ frattini G := sq_mem_frattini_of_isPGroup_two hp x

def binaryFrattiniSquare {G : Type*} [Group G] [Finite G] (hp : IsPGroup 2 G) (x : G) : frattini G :=
  ⟨x ^ 2, square_mem_binary_frattini hp _⟩

private theorem binary_basis_sum_mem {d : ℕ} (H : Subgroup (Multiplicative (Fin d → ZMod 2)))
    (z : Fin d → ZMod 2) (hz : ∀ j, z j ≠ 0 → Multiplicative.ofAdd (Pi.single j (1 : ZMod 2)) ∈ H) :
    Multiplicative.ofAdd z ∈ H := by
  let A : AddSubgroup (Fin d → ZMod 2) := H.toAddSubgroup
  have hsum : ∑ j, Pi.single j (z j) = z := by ext i; simp [Finset.sum_apply, Pi.single_apply]
  change z ∈ A
  rw [← hsum]
  apply A.sum_mem
  intro i _
  rcases binary_cases (z i) with h | h
  · rw [h, Pi.single_zero]
    exact H.one_mem
  · rw [h]
    exact hz i (h ▸ one_ne_zero)

private theorem missing_coordinate_zero {d : ℕ} (H : Subgroup (Multiplicative (Fin d → ZMod 2)))
    (hn : H ≠ ⊤) (i : Fin d)
    (hs : ∀ j ≠ i, Multiplicative.ofAdd (Pi.single j (1 : ZMod 2)) ∈ H)
    (z : Fin d → ZMod 2) (hz : Multiplicative.ofAdd z ∈ H) : z i = 0 := by
  by_contra h
  have hi : z i = 1 := (binary_cases _).resolve_left h
  let u : Fin d → ZMod 2 := Pi.single i 1
  have hw : Multiplicative.ofAdd (z - u) ∈ H := by
    apply binary_basis_sum_mem
    intro j hj
    apply hs
    rintro rfl
    simp [u, hi] at hj
  have hu : Multiplicative.ofAdd u ∈ H := by
    have ht := H.div_mem hz hw
    change z - (z - u) ∈ H.toAddSubgroup at ht
    change u ∈ H.toAddSubgroup
    simpa only [sub_sub_cancel] using ht
  apply hn
  apply top_unique
  intro v _
  apply binary_basis_sum_mem H (Multiplicative.toAdd v)
  intro j _
  by_cases hji : j = i
  · subst j; exact hu
  · exact hs j hji

/-- Choose square roots whose squares are the ordered coordinate vectors of the square layer. -/
theorem exists_binary_square_coordinates {G : Type*} [Group G] [Finite G]
    (hp : IsPGroup 2 G) (d : ℕ) (hd : Nat.card (frattini G) = 2 ^ d)
    (hs : ∀ x : frattini G, x ^ 2 = 1) :
    ∃ (x : Fin d → G) (e : frattini G ≃* Multiplicative (Fin d → ZMod 2)),
      ∀ i, e (binaryFrattiniSquare hp (x i)) =
        Multiplicative.ofAdd (Pi.single i 1) := by
  obtain ⟨d', ⟨e⟩⟩ := Higman.finite_mulEquiv_binary_of_sq_eq_one hs
  have hcard := Nat.card_congr e.toEquiv
  change Nat.card (frattini G) = Nat.card (Fin d' → ZMod 2) at hcard
  rw [hd, Nat.card_fun, Nat.card_fin, Nat.card_zmod] at hcard
  have he := Nat.pow_right_injective (by decide : 1 < 2) hcard
  subst d'
  let f (g : G) : frattini G := ⟨g ^ 2, sq_mem_frattini_of_isPGroup_two hp _⟩
  let v (g : G) : Fin d → ZMod 2 := (e (f g)).toAdd
  have hf : closure (Set.range f) = ⊤ := by
    apply Subgroup.map_injective (f := (frattini G).subtype) (frattini G).subtype_injective
    rw [MonoidHom.map_closure, ← Set.range_comp, Subgroup.map_top, Subgroup.range_subtype]
    exact (frattini_eq_square_closure hp).symm
  let W := Submodule.span (ZMod 2) (Set.range v)
  have hle : closure (Set.range (e.toMonoidHom ∘ f)) ≤ W.toAddSubgroup.toSubgroup := by
    rw [closure_le]
    rintro _ ⟨i, rfl⟩
    change v i ∈ W
    exact Submodule.subset_span (Set.mem_range_self i)
  have hg : closure (Set.range (e.toMonoidHom ∘ f)) = ⊤ := by
    rw [Set.range_comp, ← MonoidHom.map_closure, hf, map_top_of_surjective _ e.surjective]
  have hspan : W = ⊤ := by
    rw [hg] at hle
    exact top_unique fun z _ => hle (mem_top (Multiplicative.ofAdd z))
  obtain ⟨piv, A, hA⟩ := Higman.exists_binary_spanning_pivots v hspan
  refine ⟨piv, e.trans A.toAddEquiv.toMultiplicative, fun i => ?_⟩
  change Multiplicative.ofAdd (A (v (piv i))) = _
  rw [hA]

end Erdos1160
