module

public import Erdos1160.CyclicGeneratorWord
public import Erdos1160.GroupExtensionCount
public import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic.Group

/-!
# Extension counts using actions on generators

A fixed choice of a word for every quotient element gives a section once
the generators are lifted. To recover multiplication, record each lift
action and the kernel coordinate of each section value times each lift. A cyclic word
section gives zero kernel corrections for one lift that respects its order.
-/

@[expose] public section

namespace Erdos1160

namespace GroupExtension

variable {N E E' Q ι : Type*} [Group N] [Group E] [Group E'] [Group Q]

private noncomputable def generatorWord (q : ι → Q)
    (hq : Subgroup.closure (Set.range q) = ⊤) (x : Q) : FreeGroup ι := by
  classical
  exact if x = 1 then 1 else Function.surjInv (FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr hq) x

private theorem lift_generatorWord (q : ι → Q)
    (hq : Subgroup.closure (Set.range q) = ⊤) (u : Q) :
    FreeGroup.lift q (generatorWord q hq u) = u := by
  classical
  by_cases hu : u = 1
  · simp [generatorWord, hu]
  · simp [generatorWord, hu, Function.surjInv_eq]

/-- Evaluate a supplied quotient word section at the chosen generator lifts. -/
def sectionOfGeneratorLifts (S : _root_.GroupExtension N E Q)
    (q : ι → Q) (word : Q → FreeGroup ι) (hw : ∀ u, FreeGroup.lift q (word u) = u)
    (l : ι → E) (hl : ∀ i, S.rightHom (l i) = q i) : S.Section where
  toFun u := FreeGroup.lift l (word u)
  rightInverse_rightHom u := by
    have he : S.rightHom.comp (FreeGroup.lift l) = FreeGroup.lift q := by
      apply FreeGroup.lift.symm.injective
      funext i
      simpa only [FreeGroup.lift_symm_apply, Function.comp_apply, MonoidHom.comp_apply,
        FreeGroup.lift_apply_of] using hl i
    change (S.rightHom.comp (FreeGroup.lift l)) (word u) = u
    rw [he, hw]

private theorem kernelCoordinate_section {S : _root_.GroupExtension N E Q}
    (s : S.Section) (u : Q) : s.kernelCoordinate (s u) = 1 := by
  change Function.invFun S.inl (s u * (s (S.rightHom (s u)))⁻¹) = 1
  rw [s.rightHom_section, mul_inv_cancel, ← S.inl.map_one,
    Function.leftInverse_invFun S.inl_injective]

private theorem coordinateEquiv_mul_inl {S : _root_.GroupExtension N E Q}
    (s : S.Section) (n m : N) (u : Q) :
    s.coordinateEquiv (n, u) * S.inl m =
      s.coordinateEquiv (n * S.conjAct (s u) m, u) := by
  change (S.inl n * s u) * S.inl m = S.inl (n * S.conjAct (s u) m) * s u
  rw [map_mul, _root_.GroupExtension.inl_conjAct_comm]
  group

private theorem coordinateEquiv_mul_lift {S : _root_.GroupExtension N E Q}
    (s : S.Section) (n : N) (u : Q) (g : E) :
    s.coordinateEquiv (n, u) * g =
      s.coordinateEquiv (n * s.kernelCoordinate (s u * g), u * S.rightHom g) := by
  have h := s.coordinateEquiv.apply_symm_apply (s u * g)
  change S.inl (s.kernelCoordinate (s u * g)) * s (S.rightHom (s u * g)) =
    s u * g at h
  rw [map_mul, s.rightHom_section] at h
  change (S.inl n * s u) * g = S.inl (n * s.kernelCoordinate (s u * g)) *
    s (u * S.rightHom g)
  rw [map_mul, mul_assoc, mul_assoc, h]

/-- Common word sections have the same conjugation actions when the generator
lift actions agree. -/
theorem sectionOfGeneratorLifts_conjAct_eq (S : _root_.GroupExtension N E Q)
    (T : _root_.GroupExtension N E' Q) (q : ι → Q)
    (word : Q → FreeGroup ι) (hw : ∀ u, FreeGroup.lift q (word u) = u)
    (l : ι → E) (m : ι → E') (hl : ∀ i, S.rightHom (l i) = q i)
    (hm : ∀ i, T.rightHom (m i) = q i)
    (ha : ∀ i, S.conjAct (l i) = T.conjAct (m i)) (u : Q) :
    S.conjAct (sectionOfGeneratorLifts S q word hw l hl u) =
      T.conjAct (sectionOfGeneratorLifts T q word hw m hm u) := by
  have heval : S.conjAct.comp (FreeGroup.lift l) = T.conjAct.comp (FreeGroup.lift m) := by
    apply FreeGroup.lift.symm.injective
    funext i
    simpa only [FreeGroup.lift_symm_apply, Function.comp_apply, MonoidHom.comp_apply,
      FreeGroup.lift_apply_of] using ha i
  exact DFunLike.congr_fun heval (word u)

/-- The actions and section transitions of the generator lifts determine the
extension group up to isomorphism. -/
theorem mulEquiv_of_same_generator_data (S : _root_.GroupExtension N E Q)
    (T : _root_.GroupExtension N E' Q) (q : ι → Q)
    (word : Q → FreeGroup ι) (hw : ∀ u, FreeGroup.lift q (word u) = u) (l : ι → E) (m : ι → E') (hl : ∀ i, S.rightHom (l i) = q i)
    (hm : ∀ i, T.rightHom (m i) = q i)
    (ha : ∀ i, S.conjAct (l i) = T.conjAct (m i))
    (hf : ∀ u : Q, ∀ i : ι,
      (sectionOfGeneratorLifts S q word hw l hl).kernelCoordinate
        (sectionOfGeneratorLifts S q word hw l hl u * l i) =
      (sectionOfGeneratorLifts T q word hw m hm).kernelCoordinate
        (sectionOfGeneratorLifts T q word hw m hm u * m i)) :
    Nonempty (E ≃* E') := by
  let s := sectionOfGeneratorLifts S q word hw l hl
  let t := sectionOfGeneratorLifts T q word hw m hm
  let e := s.coordinateEquiv.symm.trans t.coordinateEquiv
  have he (n : N) (u : Q) : e (s.coordinateEquiv (n, u)) = t.coordinateEquiv (n, u) := by
    simp [e]
  have hact (u : Q) : S.conjAct (s u) = T.conjAct (t u) :=
    sectionOfGeneratorLifts_conjAct_eq S T q word hw l m hl hm ha u
  have hinl (x : E) (n : N) : e (x * S.inl n) = e x * T.inl n := by
    obtain ⟨⟨k, u⟩, rfl⟩ := s.coordinateEquiv.surjective x
    rw [coordinateEquiv_mul_inl, he, hact, he, coordinateEquiv_mul_inl]
  have hgen (x : E) (i : ι) : e (x * l i) = e x * m i := by
    obtain ⟨⟨k, u⟩, rfl⟩ := s.coordinateEquiv.surjective x
    rw [coordinateEquiv_mul_lift, he, hl, hf u i, he, coordinateEquiv_mul_lift, hm]
  have hword (w : FreeGroup ι) : ∀ x : E,
      e (x * FreeGroup.lift l w) = e x * FreeGroup.lift m w := by
    refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
    · intro x
      simp
    · intro i x
      simpa only [FreeGroup.lift_apply_of] using hgen x i
    · intro i _ x
      rw [map_inv, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
      have h := hgen (x * (l i)⁻¹) i
      rw [mul_assoc, inv_mul_cancel, mul_one] at h
      exact eq_mul_inv_of_mul_eq h.symm
    · intro v w hv hw x
      rw [map_mul (FreeGroup.lift l), map_mul (FreeGroup.lift m), ← mul_assoc, hw, hv, mul_assoc]
  refine ⟨{ e with map_mul' := ?_ }⟩
  intro x y
  obtain ⟨⟨n, u⟩, rfl⟩ := s.coordinateEquiv.surjective y
  change e (x * s.coordinateEquiv (n, u)) = e x * e (s.coordinateEquiv (n, u))
  rw [he]
  change e (x * (S.inl n * FreeGroup.lift l (word u))) =
    e x * (T.inl n * FreeGroup.lift m (word u))
  rw [← mul_assoc, hword, hinl, mul_assoc]

end GroupExtension

open CategoryTheory

/-- Allowed actions of generator lifts and their transitions on a section
bound the number of extension classes of a given kernel and quotient. -/
theorem gWith_extension_generator_actions_le
    (N Q ι : Type) [Group N] [Finite N] [Group Q] [Finite Q] [Finite ι]
    (q : ι → Q) (hq : Subgroup.closure (Set.range q) = ⊤)
    (A : (ι → MulAut N) → Prop) :
    gWith (fun E => ∃ S : _root_.GroupExtension N E Q, ∃ l : ι → E,
      (∀ i, S.rightHom (l i) = q i) ∧ A (fun i => S.conjAct (l i))) (Nat.card N * Nat.card Q) ≤
      Nat.card {f // A f} * Nat.card N ^ (Nat.card Q * Nat.card ι) := by
  classical
  let P (E : FiniteGrp.{0}) := ∃ S : _root_.GroupExtension N E Q, ∃ l : ι → E,
    (∀ i, S.rightHom (l i) = q i) ∧ A (fun i => S.conjAct (l i))
  let X := classesWith P (Nat.card N * Nat.card Q)
  have hrep (x : X) : ∃ E : FiniteGrp.{0}, P E ∧ cls E = x.val := by
    obtain ⟨E, ⟨_, hP⟩, hE⟩ := x.property
    exact ⟨E, hP, hE⟩
  choose E hE hcls using hrep
  choose S l hl hA using hE
  let word := GroupExtension.generatorWord q hq
  have hw := GroupExtension.lift_generatorWord q hq
  let s (x : X) := GroupExtension.sectionOfGeneratorLifts (S x) q word hw (l x) (hl x)
  let code (x : X) : {f // A f} × (Q → ι → N) :=
    (⟨fun i => (S x).conjAct (l x i), hA x⟩, fun u i => (s x).kernelCoordinate (s x u * l x i))
  have hinj : Function.Injective code := by
    intro x y hxy
    have he := GroupExtension.mulEquiv_of_same_generator_data
      (S x) (S y) q word hw (l x) (l y) (hl x) (hl y)
      (fun i => congrFun (congrArg (fun k => k.1.val) hxy) i)
      (fun u i => congrFun (congrFun (congrArg Prod.snd hxy) u) i)
    apply Subtype.ext
    exact (hcls x).symm.trans (((cls_eq_iff _ _).2 he).trans (hcls y))
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card ({f // A f} × (Q → ι → N)) := Nat.card_le_card_of_injective code hinj
    _ = _ := by rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, ← pow_mul,
      mul_comm (Nat.card ι) (Nat.card Q)]

/-- When a distinguished lift has order dividing the order of its quotient
generator, the other generators give all the transition data needed to count
the extensions. -/
theorem gWith_extension_generator_actions_le_of_order_dvd
    (N Q ι : Type) [Group N] [Finite N] [Group Q] [Finite Q] [Finite ι]
    (q : ι → Q) (hq : Subgroup.closure (Set.range q) = ⊤) (j : ι)
    (A : (ι → MulAut N) → Prop) :
    gWith (fun E => ∃ S : _root_.GroupExtension N E Q, ∃ l : ι → E,
      (∀ i, S.rightHom (l i) = q i) ∧ orderOf (l j) ∣ orderOf (q j) ∧
        A (fun i => S.conjAct (l i))) (Nat.card N * Nat.card Q) ≤
      Nat.card {f // A f} * Nat.card N ^ (Nat.card Q * (Nat.card ι - 1)) := by
  classical
  let P (E : FiniteGrp.{0}) := ∃ S : _root_.GroupExtension N E Q, ∃ l : ι → E,
    (∀ i, S.rightHom (l i) = q i) ∧ orderOf (l j) ∣ orderOf (q j) ∧
      A (fun i => S.conjAct (l i))
  let X := classesWith P (Nat.card N * Nat.card Q)
  let D := {i : ι // i ≠ j}
  have hrep (x : X) : ∃ E : FiniteGrp.{0}, P E ∧ cls E = x.val := by
    obtain ⟨E, ⟨_, hP⟩, hE⟩ := x.property
    exact ⟨E, hP, hE⟩
  choose E hE hcls using hrep
  choose S l hl horder hA using hE
  obtain ⟨word, hw, htransition⟩ := exists_wordSection_with_right_generator q hq j
  let s (x : X) := GroupExtension.sectionOfGeneratorLifts (S x) q word hw (l x) (hl x)
  let code (x : X) : {f // A f} × (Q → D → N) :=
    (⟨fun i => (S x).conjAct (l x i), hA x⟩, fun u i => (s x).kernelCoordinate (s x u * l x i))
  have hone (x : X) (u : Q) : (s x).kernelCoordinate (s x u * l x j) = 1 := by
    have he : s x (u * q j) = s x u * l x j := htransition (E x) (l x) (horder x) u
    rw [← he, GroupExtension.kernelCoordinate_section]
  have hinj : Function.Injective code := by
    intro x y hxy
    have he := GroupExtension.mulEquiv_of_same_generator_data
      (S x) (S y) q word hw (l x) (l y) (hl x) (hl y)
      (fun i => congrFun (congrArg (fun k => k.1.val) hxy) i) (by
        intro u i
        by_cases hi : i = j
        · subst i
          exact (hone x u).trans (hone y u).symm
        · exact congrFun (congrFun (congrArg Prod.snd hxy) u) ⟨i, hi⟩)
    apply Subtype.ext
    exact (hcls x).symm.trans (((cls_eq_iff _ _).2 he).trans (hcls y))
  have hD : Nat.card D = Nat.card ι - 1 := by
    let : Fintype ι := Fintype.ofFinite _
    dsimp [D]
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card ({f // A f} × (Q → D → N)) := Nat.card_le_card_of_injective code hinj
    _ = _ := by rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, ← pow_mul, hD,
      mul_comm (Nat.card ι - 1) (Nat.card Q)]

end Erdos1160

/-- info: 'Erdos1160.gWith_extension_generator_actions_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_extension_generator_actions_le

/-- info: 'Erdos1160.gWith_extension_generator_actions_le_of_order_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_extension_generator_actions_le_of_order_dvd
