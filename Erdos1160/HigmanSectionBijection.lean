module

public import Erdos1160.HigmanGroup
public import Mathlib.Algebra.Group.Subgroup.Ker

@[expose] public section

namespace Erdos1160.Higman

variable {G : Type*} [Group G]
variable {d k : ℕ} {b : Idx d → Fin k → ZMod 2}

/-- A section of the quotient projection and coordinates on its kernel give
unique coordinates on the whole group. -/
theorem bijective_higman_section
    (π : G →* Multiplicative (Fin d → ZMod 2))
    (ι : Multiplicative (Fin k → ZMod 2) →* G)
    (s : (Fin d → ZMod 2) → G) (hs : ∀ v, π (s v) = Multiplicative.ofAdd v)
    (hι : Function.Injective ι) (hker : ι.range = π.ker) :
    Function.Bijective (fun z : HG b => s z.v * ι (Multiplicative.ofAdd z.w)) := by
  have hπι (w : Multiplicative (Fin k → ZMod 2)) : π (ι w) = 1 := by
    apply MonoidHom.mem_ker.mp
    rw [← hker]
    exact ⟨w, rfl⟩
  constructor
  · rintro ⟨v, w⟩ ⟨v', w'⟩ heq
    change s v * ι (Multiplicative.ofAdd w) = s v' * ι (Multiplicative.ofAdd w') at heq
    have hv := congrArg π heq
    simp only [map_mul, hs, hπι, mul_one] at hv
    have hv' : v = v' := congrArg Multiplicative.toAdd hv
    subst v'
    have hw : w = w' := congrArg Multiplicative.toAdd (hι (mul_left_cancel heq))
    subst w'
    rfl
  · intro g
    let v := Multiplicative.toAdd (π g)
    have hmem : (s v)⁻¹ * g ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hs]
      change (π g)⁻¹ * π g = 1
      exact inv_mul_cancel _
    rw [← hker] at hmem
    obtain ⟨w, hw⟩ := hmem
    refine ⟨⟨v, Multiplicative.toAdd w⟩, ?_⟩
    change s v * ι w = g
    rw [hw, ← mul_assoc, mul_inv_cancel, one_mul]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.bijective_higman_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.bijective_higman_section
