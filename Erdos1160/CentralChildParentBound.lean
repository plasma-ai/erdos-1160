module

public import Erdos1160.CentralChildCocycleInjection

/-!
# Bounding the actual child relation layer by feasible parent actions and squares
-/

@[expose] public section

namespace Erdos1160.CentralChild

variable {Q I : Type} [Group Q] [Finite Q] {c : Q → Q → ZMod 2} (hc : IsCentralTwoCocycle c)

/-- The parent data of an actual child factor set satisfy the marked tree and associativity equations. -/
def Admissible (w : CentralTwoGeneratorWords Q I) (d : ParentData Q) : Prop :=
  w.ColumnsNormalized d.factor ∧ (∀ a, d.factor a 1 = 0) ∧ (∀ a, d.factor 1 a = 0) ∧
  (∀ a b, d.action (a*b) = d.action a + d.action b) ∧
  ∀ a b z, d.factor a b + d.factor (a*b) z + c a b * c (a*b) z * d.kernelSquare =
    d.factor b z + d.factor a (b*z) + c b z * d.action a + c b z * c a (b*z) * d.kernelSquare

theorem parentData_admissible (w : CentralTwoGeneratorWords Q I) (hn : w.ColumnsNormalized c)
    (f : Model hc → Model hc → ZMod 2) (hf : IsCentralTwoCocycle f) (t : ZMod 2) :
    Admissible (c := c) w (parentData hc w f t) := by
  let F := parentFactor hc w f t
  have hF := parentFactor_cocycle hc w f hf t
  have hz := parentFactor_kernel_base hc w f hf t
  refine ⟨parentFactor_tree hc w hn f hf t, ?_, ?_, parent_action_add hc F hF hz, parent_obstruction hc F hF hz⟩
  · intro a
    exact hF.2.2 (base hc a)
  · intro a
    exact hF.2.1 (base hc a)

omit [Finite Q] in
/-- When two admissible data have the same marked action and kernel square,
their base factors differ by a normalized cocycle of the parent. -/
theorem difference_normalized (w : CentralTwoGeneratorWords Q I) {a b : ParentData Q}
    (ha : Admissible (c := c) w a) (hb : Admissible (c := c) w b)
    (hs : a.kernelSquare = b.kernelSquare) (hx : a.action = b.action) :
    IsCentralTwoCocycle (a.factor - b.factor) ∧ w.ColumnsNormalized (a.factor - b.factor) := by
  obtain ⟨hat, har, hal, _, haa⟩ := ha
  obtain ⟨hbt, hbr, hbl, _, hba⟩ := hb
  refine ⟨⟨fun x y z => ?_, fun x => ?_, fun x => ?_⟩, fun x i hi => ?_⟩
  · have h₁ := haa x y z
    rw [hs, hx] at h₁
    change (a.factor x y - b.factor x y) + (a.factor (x*y) z - b.factor (x*y) z) = _
    simp only [Pi.sub_apply]
    linear_combination h₁ - hba x y z
  · simp [Pi.sub_apply, hal, hbl]
  · simp [Pi.sub_apply, har, hbr]
  · simp [Pi.sub_apply, hat x i hi, hbt x i hi]

omit [Finite Q] in
/-- Restricting an action character to the marked generators determines it throughout the parent. -/
theorem parent_action_ext (w : CentralTwoGeneratorWords Q I) {a b : Q → ZMod 2}
    (ha : ∀ x y, a (x*y) = a x + a y) (hb : ∀ x y, b (x*y) = b x + b y)
    (hgen : ∀ i, a (w.generator i) = b (w.generator i)) : a = b := by
  funext x
  let size := fun q => (w.word q).length
  induction x using WellFounded.induction (measure size).wf with
  | h x ih =>
    by_cases hx : x = 1
    · subst x
      have ua := ha 1 1
      have ub := hb 1 1
      rw [one_mul] at ua ub
      linear_combination -ua + ub
    obtain ⟨p,i,hp,hw⟩ := w.word_step x hx
    have hl : size p < size x := by simp [size, hw]
    rw [hp, ha, hb, ih p hl, hgen]

/-- A bounded set of feasible kernel squares and marked action characters controls the
actual child relation kernel. The two choices of top lift remove one binary coordinate. -/
theorem relation_finrank_le_of_feasible_parent_data [Finite I] (w : CentralTwoGeneratorWords Q I)
    (hn : w.ColumnsNormalized c) (v : CentralTwoGeneratorWords (Model hc) I)
    (hv : ∀ i, v.generator i = base hc (w.generator i))
    (P : ZMod 2 × (I → ZMod 2) → Prop)
    (hP : ∀ d : ParentData Q, Admissible (c := c) w d → P (d.kernelSquare, d.action ∘ w.generator))
    {s t : ℕ} (hparent : Nat.card (Normalized w) ≤ 2 ^ s)
    (hcodes : Nat.card {x // P x} ≤ 2 ^ t) (hpos : 0 < s+t) :
    Module.finrank (ZMod 2) (ExponentTwoLayerSpace (FreeGroup.lift v.generator).ker) ≤ s+t-1 := by
  classical
  let X := {d : ParentData Q // Admissible (c := c) w d}
  let K := {x // P x}
  let key (x : X) : K := ⟨(x.val.kernelSquare, x.val.action ∘ w.generator), hP x.val x.property⟩
  let rep (x : X) : X := Classical.choose (show ∃ y : X, key y = key x from ⟨x,rfl⟩)
  have hre (x : X) : key (rep x) = key x := Classical.choose_spec (show ∃ y : X, key y = key x from ⟨x,rfl⟩)
  have key_square {x y : X} (h : key x = key y) : x.val.kernelSquare = y.val.kernelSquare :=
    congrArg (fun k : K => k.val.1) h
  have key_act {x y : X} (h : key x = key y) : x.val.action = y.val.action :=
    parent_action_ext w x.property.2.2.2.1 y.property.2.2.2.1 (fun i =>
      congrArg (fun k : K => k.val.2 i) h)
  let diff (x : X) : Normalized w := ⟨x.val.factor - (rep x).val.factor,
    difference_normalized w x.property (rep x).property (key_square (hre x).symm) (key_act (hre x).symm)⟩
  let enc (x : X) := (key x, diff x)
  have henc : Function.Injective enc := by
    intro x y h
    have hk : key x = key y := congrArg Prod.fst h
    have hr : rep x = rep y := by simp only [rep, hk]
    have hdiff : x.val.factor - (rep x).val.factor = y.val.factor - (rep y).val.factor := congrArg (fun u => (u.2 : Normalized w).val) h
    rw [hr] at hdiff
    have hf : x.val.factor = y.val.factor := sub_left_inj.mp hdiff
    have hext {d e : ParentData Q} (hs : d.kernelSquare = e.kernelSquare)
        (ha : d.action = e.action) (hb : d.factor = e.factor) : d = e := by
      cases d; cases e; congr
    exact Subtype.ext (hext (key_square hk) (key_act hk) hf)
  let encode (z : Normalized v × ZMod 2) : X :=
    ⟨parentData hc w z.1.val z.2, parentData_admissible hc w hn z.1.val z.1.property.1 z.2⟩
  have hinj : Function.Injective encode := fun _ _ h => parentData_injective hc w v hv (congrArg Subtype.val h)
  let : Finite K := Finite.of_injective Subtype.val Subtype.val_injective
  let : Finite (Normalized w) := Finite.of_injective Subtype.val Subtype.val_injective
  have h := Nat.card_le_card_of_injective _ (henc.comp hinj)
  rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod] at h
  have hbound := h.trans (Nat.mul_le_mul hcodes hparent)
  rw [← pow_add, Nat.add_comm t s, ← Nat.sub_add_cancel hpos, pow_succ] at hbound
  apply marked_relation_layer_finrank_le_of_cocycle_card v
  exact Nat.le_of_mul_le_mul_right hbound (by decide : 0 < 2)

end Erdos1160.CentralChild
