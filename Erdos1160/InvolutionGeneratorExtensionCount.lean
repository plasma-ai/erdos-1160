module

public import Erdos1160.GeneratorExtensionCount
public import Erdos1160.InvolutionTransitionDefect
import Mathlib.Tactic.FinCases

/-!
# Extension counts for an involution and an order-respecting lift

The word section absorbs the second generator's transitions. The first
generator has one defect per coset of its order-two subgroup, together
with one kernel value for the square of its lift.
-/

@[expose] public section

namespace Erdos1160

/-- The allowed actions of two lifts, the square of the involution lift,
and one transition per coset of its quotient subgroup bound the extension
classes when the other lift has order dividing its quotient order. -/
theorem gWith_extension_two_generator_actions_le_of_involution
    (N Q : Type) [Group N] [Finite N] [Group Q] [Finite Q]
    (q : Fin 2 → Q) (hq : Subgroup.closure (Set.range q) = ⊤) (h0 : orderOf (q 0) = 2)
    (A : (Fin 2 → MulAut N) → Prop) :
    gWith (fun E => ∃ S : _root_.GroupExtension N E Q, ∃ l : Fin 2 → E,
      (∀ i, S.rightHom (l i) = q i) ∧ orderOf (l 1) ∣ orderOf (q 1) ∧
        A (fun i => S.conjAct (l i))) (Nat.card N * Nat.card Q) ≤
      Nat.card {f // A f} * Nat.card N ^ (Nat.card Q / 2 + 1) := by
  classical
  let P (E : FiniteGrp.{0}) := ∃ S : _root_.GroupExtension N E Q, ∃ l : Fin 2 → E,
    (∀ i, S.rightHom (l i) = q i) ∧ orderOf (l 1) ∣ orderOf (q 1) ∧
      A (fun i => S.conjAct (l i))
  let X := classesWith P (Nat.card N * Nat.card Q)
  let H := Subgroup.zpowers (q 0)
  let D := Q ⧸ H
  have hrep (x : X) : ∃ E : FiniteGrp.{0}, P E ∧ cls E = x.val := by
    obtain ⟨E, ⟨_, hP⟩, hE⟩ := x.property
    exact ⟨E, hP, hE⟩
  choose E hE hcls using hrep
  choose S l hl horder hA using hE
  have h0pow : q 0 ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [h0])
  have hsq (x : X) : ∃ v : N, (S x).inl v = l x 0 ^ 2 := by
    apply MonoidHom.mem_range.mp
    rw [(S x).range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_pow, hl, h0pow]
  choose c hc using hsq
  obtain ⟨word, hw, htransition⟩ := exists_wordSection_with_right_generator q hq 1
  let s (x : X) := GroupExtension.sectionOfGeneratorLifts (S x) q word hw (l x) (hl x)
  let code (x : X) : {f // A f} × (N × (D → N)) :=
    (⟨fun i => (S x).conjAct (l x i), hA x⟩,
      c x, fun u => (s x).kernelCoordinate (s x (Quotient.out u) * l x 0))
  have hone (x : X) (u : Q) : (s x).kernelCoordinate (s x u * l x 1) = 1 := by
    have he : s x (u * q 1) = s x u * l x 1 := htransition (E x) (l x) (horder x) u
    rw [← he]
    have h := congrArg Prod.fst ((s x).coordinateEquiv.symm_apply_apply (1, u * q 1))
    change (s x).kernelCoordinate ((S x).inl 1 * s x (u * q 1)) = 1 at h
    simpa only [map_one, one_mul] using h
  have hinj : Function.Injective code := by
    intro x y hxy
    have hacts (i : Fin 2) : (S x).conjAct (l x i) = (S y).conjAct (l y i) :=
      congrFun (congrArg (fun k => k.1.val) hxy) i
    have hsact (u : Q) : (S x).conjAct (s x u) = (S y).conjAct (s y u) :=
      GroupExtension.sectionOfGeneratorLifts_conjAct_eq
        (S x) (S y) q word hw (l x) (l y) (hl x) (hl y) hacts u
    have hcx : c x = c y := congrArg (fun k => k.2.1) hxy
    have hcv : (S y).inl (c x) = l y 0 ^ 2 := by
      rw [hcx]
      exact hc y
    have hzero := transition_defects_eq_of_involution_coset_representatives
      (s x) (s y) (hl x 0) (hl y 0) h0 (hc x) hcv hsact
      (fun u => congrFun (congrArg (fun k => k.2.2) hxy) u)
    have he := GroupExtension.mulEquiv_of_same_generator_data
      (S x) (S y) q word hw (l x) (l y) (hl x) (hl y) hacts (by
        intro u i
        fin_cases i
        · exact hzero u
        · exact (hone x u).trans (hone y u).symm)
    apply Subtype.ext
    exact (hcls x).symm.trans (((cls_eq_iff _ _).2 he).trans (hcls y))
  have hD : Nat.card D = Nat.card Q / 2 := by
    have hH : Nat.card H = 2 := (Nat.card_zpowers (q 0)).trans h0
    change Nat.card (Q ⧸ H) = Nat.card Q / 2
    rw [← H.index_eq_card, ← H.card_mul_index, hH, Nat.mul_div_cancel_left _ (by decide)]
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card ({f // A f} × (N × (D → N))) := Nat.card_le_card_of_injective code hinj
    _ = _ := by rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, hD, ← pow_succ']

end Erdos1160

/-- info: 'Erdos1160.gWith_extension_two_generator_actions_le_of_involution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_extension_two_generator_actions_le_of_involution
