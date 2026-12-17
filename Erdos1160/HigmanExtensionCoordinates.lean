module

public import Erdos1160.BinaryCoordinates

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- Binary bases on a finite kernel and its quotient give coordinate maps
whose image and kernel are the specified normal subgroup. -/
theorem exists_higman_coordinates_of_squares_mem {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (hsqN : ∀ x : N, x ^ 2 = 1)
    (hsq : ∀ g : G, g ^ 2 ∈ N) :
    ∃ (d k : ℕ) (π : G →* Multiplicative (Fin d → ZMod 2))
      (ι : Multiplicative (Fin k → ZMod 2) →* G),
      Function.Surjective π ∧ Function.Injective ι ∧ ι.range = π.ker ∧ ι.range = N := by
  obtain ⟨d, ⟨eQ⟩⟩ := finite_quotient_mulEquiv_binary_of_sq_mem N hsq
  obtain ⟨k, ⟨eN⟩⟩ := finite_mulEquiv_binary_of_sq_eq_one hsqN
  let π := eQ.toMonoidHom.comp (QuotientGroup.mk' N)
  let ι := N.subtype.comp eN.symm.toMonoidHom
  have hrange : ι.range = N := by
    ext g
    constructor
    · rintro ⟨w, rfl⟩
      exact (eN.symm w).property
    · intro hg
      exact ⟨eN ⟨g, hg⟩, congrArg Subtype.val (eN.symm_apply_apply _)⟩
  have hkernel : π.ker = N := by
    ext g
    rw [MonoidHom.mem_ker]
    change eQ ((QuotientGroup.mk' N) g) = 1 ↔ g ∈ N
    rw [← eQ.map_one, eQ.injective.eq_iff]
    exact QuotientGroup.eq_one_iff g
  exact ⟨d, k, π, ι, eQ.surjective.comp (QuotientGroup.mk'_surjective N),
    Subtype.val_injective.comp eN.symm.injective, hrange.trans hkernel.symm, hrange⟩

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_higman_coordinates_of_squares_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_higman_coordinates_of_squares_mem
