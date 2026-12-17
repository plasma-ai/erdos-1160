module

public import Erdos1160.CentralChildAssociativity
import all Erdos1160.CentralChildParentCoordinates

/-!
# Recovering a normalized child cocycle from its parent data
-/

@[expose] public section

namespace Erdos1160.CentralChild

variable {Q I : Type} [Group Q] [Finite Q] {c : Q → Q → ZMod 2} (hc : IsCentralTwoCocycle c)

structure ParentData (Q : Type) where
  kernelSquare : ZMod 2
  action : Q → ZMod 2
  factor : Q → Q → ZMod 2

def parentData (w : CentralTwoGeneratorWords Q I) (f : Model hc → Model hc → ZMod 2)
    (t : ZMod 2) : ParentData Q :=
  let g := parentFactor hc w f t
  ⟨g (kernel hc) (kernel hc), fun a => g (base hc a) (kernel hc), fun a b => g (base hc a) (base hc b)⟩

abbrev Normalized {G : Type} [Group G] (v : CentralTwoGeneratorWords G I) :=
  {f : G → G → ZMod 2 // IsCentralTwoCocycle f ∧ v.ColumnsNormalized f}

/-- A cocycle gauge that vanishes on all marked generators is unique among
gauges relating the same pair of tree-normalized factor sets. -/
private theorem gauges_eq {G : Type} [Group G] (w : CentralTwoGeneratorWords G I)
    (f g : Normalized w) (u v : G → ZMod 2) (h1 : u 1 = v 1) (hgen : ∀ i, u (w.generator i) = v (w.generator i))
    (h : ∀ x y, f.val x y + u x + u y + u (x*y) = g.val x y + v x + v y + v (x*y)) :
    u = v := by
  funext x
  let size := fun q => (w.word q).length
  induction x using WellFounded.induction (measure size).wf with
  | h x ih =>
    by_cases hx : x = 1
    · exact hx ▸ h1
    obtain ⟨a, i, ha, hw⟩ := w.word_step x hx
    have hlt : size a < size x := by simp [size, hw]
    have hedge : w.word (a * w.generator i) = w.word a ++ [i] := ha ▸ hw
    have he := h a (w.generator i)
    rw [f.property.2 a i hedge, g.property.2 a i hedge, ih a hlt, hgen i, ← ha] at he
    exact add_left_cancel he

/-- The two choices of kernel lift give disjoint encodings of the actual marked child cocycles. -/
theorem parentData_injective (w : CentralTwoGeneratorWords Q I) (v : CentralTwoGeneratorWords (Model hc) I)
    (hv : ∀ i, v.generator i = base hc (w.generator i)) :
    Function.Injective (fun z : Normalized v × ZMod 2 => parentData hc w z.1.val z.2) := by
  rintro ⟨f,t⟩ ⟨g,s⟩ hh
  let F := parentFactor hc w f.val t
  let H := parentFactor hc w g.val s
  have hF := parentFactor_cocycle hc w f.val f.property.1 t
  have hH := parentFactor_cocycle hc w g.val g.property.1 s
  have hzF := parentFactor_kernel_base hc w f.val f.property.1 t
  have hzH := parentFactor_kernel_base hc w g.val g.property.1 s
  have hsq : F (kernel hc) (kernel hc) = H (kernel hc) (kernel hc) := congrArg ParentData.kernelSquare hh
  have hact (a : Q) : F (base hc a) (kernel hc) = H (base hc a) (kernel hc) :=
    congrArg (fun z => ParentData.action z a) hh
  have hfac (a b : Q) : F (base hc a) (base hc b) = H (base hc a) (base hc b) :=
    congrArg (fun z => ParentData.factor z a b) hh
  have hfull (x y : Model hc) : F x y = H x y := by
    obtain ⟨a,i⟩ := x
    obtain ⟨b,j⟩ := y
    change F (point hc a i) (point hc b j) = H (point hc a i) (point hc b j)
    rw [factor_reconstruction hc F hF hzF, factor_reconstruction hc H hH hzH, hsq, hact, hfac]
  let u := parentGauge hc w f.val t
  let l := parentGauge hc w g.val s
  have hu : u = l := gauges_eq v f g u l
    ((parentGauge_one hc w _ _).trans (parentGauge_one hc w _ _).symm)
    (fun i => by rw [hv, show u (base hc (w.generator i)) = 0 from parentGauge_generator hc w _ f.property.1 _ i,
      show l (base hc (w.generator i)) = 0 from parentGauge_generator hc w _ g.property.1 _ i]) hfull
  have hfg : f = g := by
    apply Subtype.ext
    funext x y
    have h := hfull x y
    change f.val x y + u x + u y + u (x*y) = g.val x y + l x + l y + l (x*y) at h
    rw [hu] at h
    exact add_right_cancel (add_right_cancel (add_right_cancel h))
  have ht : t = s :=
    (parentGauge_kernel hc w _ f.property.1 _).symm.trans ((congrFun hu (kernel hc)).trans
      (parentGauge_kernel hc w _ g.property.1 _))
  exact Prod.ext hfg ht

end Erdos1160.CentralChild
