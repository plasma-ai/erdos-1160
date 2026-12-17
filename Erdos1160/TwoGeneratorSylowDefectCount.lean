module

public import Erdos1160.FrattiniAutomorphism
public import Erdos1160.GroupExtensionKernelCount
public import Mathlib.GroupTheory.Sylow
import all Erdos1160.AbelianExtensionSylowCount
import all Erdos1160.GeneratorExtensionCount
import all Erdos1160.NonabelianExtensionTransfer
import all Erdos1160.PrimeGeneratorExtensionCount
import Erdos1160.CentralRelatorDefects

/-!
# Generator action counts from defects on a subgroup

Generator actions are recorded on the entire kernel. Power and
commutator defects only need to be recorded on a prime-power quotient
subgroup of coprime index.
-/

@[expose] public section

namespace Erdos1160

open PrimePresentation

private noncomputable def sectionFromRestriction {N E Q : Type*} [Group N] [Group E] [Group Q]
    {S : GroupExtension N E Q} (P : Subgroup Q) (s : S.Section)
    (t : (S.restrict P).Section) : S.Section := by
  classical
  exact
    { toFun := fun q => if h : q ∈ P then (t ⟨q, h⟩ : E) else s q
      rightInverse_rightHom := by
        intro q
        change S.rightHom (if h : q ∈ P then (t ⟨q, h⟩ : E) else s q) = q
        by_cases h : q ∈ P
        · rw [dite_eq_left h]
          exact congrArg Subtype.val (t.rightHom_section ⟨q, h⟩)
        · rw [dite_eq_right h, s.rightHom_section] }

private theorem sectionFromRestriction_factor_local {N E Q : Type*}
    [Group N] [Group E] [Group Q] {S : GroupExtension N E Q} (P : Subgroup Q)
    (s : S.Section) (t : (S.restrict P).Section) (q r : P) :
    ((S.restrict P).inl ((sectionFromRestriction P s t).factorSet q r)) * t (q * r) =
      t q * t r := by
  classical
  let f := sectionFromRestriction (S := S) P s t
  have ht (u : P) : f u = (t u : E) := by
    change (if h : (u : Q) ∈ P then (t ⟨u, h⟩ : E) else s u) = _
    rw [dite_eq_left u.property]
  apply Subtype.ext
  change S.inl (f.factorSet q r) * (t (q * r) : E) = (t q : E) * (t r : E)
  rw [← ht (q * r), ← ht q, ← ht r, Subgroup.coe_mul]
  exact GroupExtension.Section.factorSet_mul_lift f q r

/-- Count fixed-kernel extensions with prescribed simultaneous generator actions
by recording central coordinates of power and commutator defects on a binary subgroup of coprime index. -/
theorem gWith_extension_le_of_central_sylow_defects_of_actions
    (N Q : Type) [Group N] [Finite N] [Group Q] [Finite Q]
    {ι : Type*} [Finite ι] (q : ι → Q) (hq : Subgroup.closure (Set.range q) = ⊤)
    (A : Set (ι → MulAut N)) {b : ℕ} (P : Subgroup Q) (hP : Nat.card P = 2 ^ b)
    (hIndex : (Nat.card N).Coprime P.index) :
    gWith (fun E => ∃ S : GroupExtension N E Q, ∃ l : ι → E,
      (∀ i, S.rightHom (l i) = q i) ∧ (fun i => S.conjAct (l i)) ∈ A)
      (Nat.card N * Nat.card Q) ≤ Nat.card A * Nat.card (Subgroup.center N) ^ (b + 1).choose 2 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let C (E : FiniteGrp.{0}) := ∃ S : GroupExtension N E Q, ∃ l : ι → E,
    (∀ i, S.rightHom (l i) = q i) ∧ (fun i => S.conjAct (l i)) ∈ A
  let X := classesWith C (Nat.card N * Nat.card Q)
  have hrep (x : X) : ∃ E : FiniteGrp.{0}, C E ∧ cls E = x.val := by
    obtain ⟨E, ⟨_, hC⟩, hcls⟩ := x.property
    exact ⟨E, hC, hcls⟩
  choose E hE hcls using hrep
  choose S l hl hA using hE
  let t : TriangularTuple 2 b P := (exists_triangularTuple hP).some
  let c : PrimeRelatorWords t := (exists_primeRelatorWords (by decide) t).some
  let RS (x : X) := (S x).restrict P
  let w (x : X) : (S x).Section :=
    GroupExtension.sectionOfGeneratorLifts (S x) q (GroupExtension.generatorWord q hq)
      (GroupExtension.lift_generatorWord q hq) (l x) (hl x)
  let k (x : X) (j : Fin b) : P.comap (S x).rightHom :=
    ⟨w x (t.generator j), by
      change (S x).rightHom (w x (t.generator j)) ∈ P
      rw [(w x).rightHom_section]
      exact (t.generator j).property⟩
  have hk (x : X) (j : Fin b) : (RS x).rightHom (k x j) = t.generator j :=
    Subtype.ext ((w x).rightHom_section (t.generator j))
  let wP (x : X) : (RS x).Section :=
    GroupExtension.sectionOfGeneratorLifts (RS x) t.generator
      (GroupExtension.generatorWord t.generator t.span_eq_top)
      (GroupExtension.lift_generatorWord t.generator t.span_eq_top) (k x) (hk x)
  let s (x : X) : (S x).Section := sectionFromRestriction P (w x) (wP x)
  have hs (x : X) : s x 1 = 1 := by
    have hPone : (1 : Q) ∈ P := P.one_mem
    change (if h : (1 : Q) ∈ P then (wP x ⟨1, h⟩ : E x) else w x 1) = 1
    rw [dite_eq_left hPone]
    have h : wP x 1 = 1 := by
      simp [wP, GroupExtension.sectionOfGeneratorLifts, GroupExtension.generatorWord]
    exact congrArg Subtype.val h
  let code (x : X) : A × ExtensionRelatorCode (Subgroup.center N) b :=
    (⟨fun i => (S x).conjAct (l x i), hA x⟩, centralRelatorCode (extensionRelatorCode c (RS x) (k x)))
  have hinj : Function.Injective code := by
    intro x y hxy
    have hact (i : ι) : (S x).conjAct (l x i) = (S y).conjAct (l y i) :=
      congrFun (congrArg (fun a : A × ExtensionRelatorCode (Subgroup.center N) b => a.1.val) hxy) i
    have hw (u : Q) : (S x).conjAct (w x u) = (S y).conjAct (w y u) :=
      GroupExtension.sectionOfGeneratorLifts_conjAct_eq (S x) (S y) q
        (GroupExtension.generatorWord q hq) (GroupExtension.lift_generatorWord q hq)
        (l x) (l y) (hl x) (hl y) hact u
    have hkact (i : Fin b) : (RS x).conjAct (k x i) = (RS y).conjAct (k y i) := by
      rw [restrict_conjAct, restrict_conjAct]
      exact hw (t.generator i)
    have hact' (u : Q) : (S x).conjAct (s x u) = (S y).conjAct (s y u) := by
      by_cases hu : u ∈ P
      · change (S x).conjAct (if h : u ∈ P then (wP x ⟨u, h⟩ : E x) else w x u) =
          (S y).conjAct (if h : u ∈ P then (wP y ⟨u, h⟩ : E y) else w y u)
        rw [dite_eq_left hu, dite_eq_left hu]
        have hp' := GroupExtension.sectionOfGeneratorLifts_conjAct_eq
          (RS x) (RS y) t.generator (GroupExtension.generatorWord t.generator t.span_eq_top)
          (GroupExtension.lift_generatorWord t.generator t.span_eq_top)
          (k x) (k y) (hk x) (hk y) hkact ⟨u, hu⟩
        change (RS x).conjAct (wP x ⟨u, hu⟩) = (RS y).conjAct (wP y ⟨u, hu⟩) at hp'
        rw [restrict_conjAct, restrict_conjAct] at hp'
        exact hp'
      · change (S x).conjAct (if h : u ∈ P then (wP x ⟨u, h⟩ : E x) else w x u) =
          (S y).conjAct (if h : u ∈ P then (wP y ⟨u, h⟩ : E y) else w y u)
        rw [dite_eq_right hu, dite_eq_right hu]
        exact hw u
    obtain ⟨e, he⟩ := extension_equiv_of_eq_relatorCode_with_lifts
      (by decide) hP c (RS x) (RS y) (k x) (k y) (hk x) (hk y) hkact
      (extensionRelatorCode_eq_of_central c (RS x) (RS y) (k x) (k y) (hk x) (hk y) hkact (congrArg Prod.snd hxy))
    have heP (u : P) : e.toMulEquiv (wP x u) = wP y u := by
      have heLift : e.toMulEquiv.toMonoidHom.comp (FreeGroup.lift (k x)) =
          FreeGroup.lift (k y) := by
        apply FreeGroup.lift.symm.injective
        funext i
        simpa only [FreeGroup.lift_symm_apply, Function.comp_apply, MonoidHom.comp_apply,
          FreeGroup.lift_apply_of, MulEquiv.coe_toMonoidHom] using he i
      exact DFunLike.congr_fun heLift (GroupExtension.generatorWord t.generator t.span_eq_top u)
    have hfactor (u v : Q) (hu : u ∈ P) (hv : v ∈ P) :
        (s x).factorSet u v = (s y).factorSet u v := by
      let u' : P := ⟨u, hu⟩
      let v' : P := ⟨v, hv⟩
      have hx' : e.toMulEquiv ((RS x).inl ((s x).factorSet u v) * wP x (u' * v')) =
          e.toMulEquiv (wP x u' * wP x v') :=
        congrArg e.toMulEquiv (sectionFromRestriction_factor_local P (w x) (wP x) u' v')
      have hy' := sectionFromRestriction_factor_local P (w y) (wP y) u' v'
      have hi : e.toMulEquiv ((RS x).inl ((s x).factorSet u v)) =
          (RS y).inl ((s x).factorSet u v) := e.map_inl _
      rw [map_mul e.toMulEquiv, map_mul e.toMulEquiv, hi, heP, heP, heP] at hx'
      exact (RS y).inl_injective (mul_right_cancel (hx'.trans hy'.symm))
    obtain ⟨e'⟩ := GroupExtension.Section.equiv_of_same_data_on_subgroup
      (s x) (s y) (hs x) (hs y) hact' P hIndex hfactor
    exact Subtype.ext ((hcls x).symm.trans (((cls_eq_iff _ _).mpr ⟨e'.toMulEquiv⟩).trans (hcls y)))
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card (A × ExtensionRelatorCode (Subgroup.center N) b) := Nat.card_le_card_of_injective code hinj
    _ = Nat.card A * Nat.card (Subgroup.center N) ^ (b + 1).choose 2 := by rw [Nat.card_prod, card_extensionRelatorCode]

/-- Count fixed-kernel extensions with prescribed simultaneous generator actions
by recording power and commutator defects on a binary subgroup of coprime index. -/
theorem gWith_extension_le_of_sylow_defects_of_actions
    (N Q : Type) [Group N] [Finite N] [Group Q] [Finite Q]
    {ι : Type*} [Finite ι] (q : ι → Q) (hq : Subgroup.closure (Set.range q) = ⊤)
    (A : Set (ι → MulAut N)) {b : ℕ} (P : Subgroup Q) (hP : Nat.card P = 2 ^ b)
    (hIndex : (Nat.card N).Coprime P.index) :
    gWith (fun E => ∃ S : GroupExtension N E Q, ∃ l : ι → E,
      (∀ i, S.rightHom (l i) = q i) ∧ (fun i => S.conjAct (l i)) ∈ A)
      (Nat.card N * Nat.card Q) ≤ Nat.card A * Nat.card N ^ (b + 1).choose 2  := by
  exact (gWith_extension_le_of_central_sylow_defects_of_actions N Q q hq A P hP hIndex).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.card_le_card_of_injective (Subgroup.center N).subtype Subtype.val_injective) _))

/-- Fixed kernel extensions can be counted by two generator actions and
the defects over a prime-power subgroup of the quotient. -/
theorem gWith_extension_two_generator_le_of_sylow_defects
    (N Q : Type) [Group N] [Finite N] [Group Q] [Finite Q]
    (q : Fin 2 → Q) (hq : Subgroup.closure (Set.range q) = ⊤)
    (hN : IsPGroup 2 N) (h0 : orderOf (q 0) = 2) {p b : ℕ} [Fact p.Prime]
    (hp : q 1 ^ p = 1) (hc : (Nat.card N).Coprime p) (R : Sylow p (MulAut N))
    (P : Subgroup Q) (hP : Nat.card P = 2 ^ b)
    (hIndex : (Nat.card N).Coprime P.index) :
    gWith (fun E => Nonempty (GroupExtension N E Q)) (Nat.card N * Nat.card Q) ≤
      (Nat.card {e : MulAut N // (frattiniQuotientMulAut N e) ^ 2 = 1} * Nat.card R) *
        Nat.card N ^ (b + 1).choose 2 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let D (e : MulAut N) := (frattiniQuotientMulAut N e) ^ 2 = 1
  let A : Set (Fin 2 → MulAut N) := {f | D (f 0) ∧ f 1 ∈ (R : Subgroup (MulAut N))}
  have hq0 : q 0 ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [h0])
  rw [gWith_extension_eq_with_prime_generator N Q q hp hc R D
    (fun _ S x hx => frattiniQuotientMulAut_extension_lift_sq_eq_one hN S (hx.symm ▸ hq0))]
  have hcount := gWith_extension_le_of_sylow_defects_of_actions N Q q hq A P hP hIndex
  refine (le_trans ?_ hcount).trans (Nat.mul_le_mul_right _ (card_two_generator_action_conditions_le N R D))
  apply Set.ncard_le_ncard _ (classesWith_finite _ _)
  apply Set.image_mono
  rintro E ⟨hE, S, l, hl, _, hD, hR⟩
  exact ⟨hE, S, l, hl, hD, hR⟩

end Erdos1160

/-- info: 'Erdos1160.gWith_extension_two_generator_le_of_sylow_defects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_extension_two_generator_le_of_sylow_defects

/-- info: 'Erdos1160.gWith_extension_le_of_sylow_defects_of_actions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_extension_le_of_sylow_defects_of_actions
