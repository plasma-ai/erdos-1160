module

public import Erdos1160.HigmanSimsHallWittComparison

/-!
# Central coefficient differences on a marked comparison strip
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup

variable {P T : Type*} [Group P] [Group T]
variable {S : Subgroup P}

/-- Two strip maps with identical lower coordinates differ by a homomorphism
into the central coefficient subgroup. -/
def simsCentralStripDifference {K : Subgroup T} (hK : K ≤ center T)
    (f₀ f₁ : S →* T) (hmatch : ∀ s, f₁ s / f₀ s ∈ K) : S →* K where
  toFun s := ⟨f₁ s / f₀ s, hmatch s⟩
  map_one' := Subtype.ext (by simp)
  map_mul' s t := by
    apply Subtype.ext
    change f₁ (s * t) / f₀ (s * t) = (f₁ s / f₀ s) * (f₁ t / f₀ t)
    have hc := mem_center_iff.mp (hK (hmatch t)) (f₀ s)⁻¹
    calc
      _ = f₁ s * ((f₁ t / f₀ t) * (f₀ s)⁻¹) := by
        simp only [map_mul, div_eq_mul_inv, mul_inv_rev, mul_assoc]
      _ = _ := by rw [← hc]; simp only [div_eq_mul_inv, mul_assoc]

/-- Checking conjugation on the marked strip generators proves its
compatibility on the whole strip. -/
theorem simsStripConj_eq_of_generators [S.Normal] {I : Type*}
    (f : S →* T) (c : MulAut T) (g : P) (a : I → S) (hgen : closure (Set.range a) = ⊤)
    (h : ∀ i, f (MulAut.conjNormal g (a i)) = c (f (a i))) :
    ∀ s : S, f (MulAut.conjNormal g s) = c (f s) := by
  have he : f.comp (MulAut.conjNormal g).toMonoidHom = c.toMonoidHom.comp f := by
    apply MonoidHom.eq_of_eqOn_dense hgen
    rintro _ ⟨i, rfl⟩
    exact h i
  exact fun s => DFunLike.congr_fun he s

/-- For two marked strips, agreement on the commutators of a core letter
with the strip generators suffices for conjugation equivariance. -/
theorem simsStripConj_eq_of_commutator_generators [S.Normal] {U : Subgroup T} [U.Normal]
    {I : Type*} (e : S →* U) (g : P) (k : T) (a : I → S)
    (hgen : closure (Set.range a) = ⊤)
    (h : ∀ i, e (MulAut.conjNormal g (a i) * (a i)⁻¹) =
      MulAut.conjNormal k (e (a i)) * (e (a i))⁻¹) :
    ∀ s : S, e (MulAut.conjNormal g s) = MulAut.conjNormal k (e s) := by
  apply simsStripConj_eq_of_generators e (MulAut.conjNormal k) g a hgen
  intro i
  have hi := h i
  rw [map_mul, map_inv] at hi
  exact mul_right_cancel hi

/-- If marked conjugation acts identically on both strip coordinates and
fixes the central coefficient subgroup, the difference is invariant. -/
theorem simsCentralStripDifference_conj [S.Normal] {K : Subgroup T}
    (hK : K ≤ center T) (f₀ f₁ : S →* T) (hmatch : ∀ s, f₁ s / f₀ s ∈ K)
    (c : P → MulAut T)
    (h₀ : ∀ g s, f₀ (MulAut.conjNormal g s) = c g (f₀ s))
    (h₁ : ∀ g s, f₁ (MulAut.conjNormal g s) = c g (f₁ s))
    (hc : ∀ g (t : K), c g (t : T) = (t : T))
    (g : P) (s : S) :
    simsCentralStripDifference hK f₀ f₁ hmatch (MulAut.conjNormal g s) =
      simsCentralStripDifference hK f₀ f₁ hmatch s := by
  apply Subtype.ext
  change f₁ (MulAut.conjNormal g s) / f₀ (MulAut.conjNormal g s) = f₁ s / f₀ s
  rw [h₀, h₁, ← map_div]
  exact hc g ⟨_, hmatch s⟩

end Erdos1160.Higman
