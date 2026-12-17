module

public import Erdos1160.CentralPresentationCount
public import Erdos1160.CentralRelatorDefects
public import Erdos1160.TwoGeneratorSylowDefectCount
import all Erdos1160.AbelianExtensionSylowCount
import all Erdos1160.GeneratorExtensionCount
import all Erdos1160.NonabelianExtensionTransfer
import all Erdos1160.TwoGeneratorSylowDefectCount

/-! # Counting extension defects on presented subgroups -/

@[expose] public section

namespace Erdos1160

open PrimePresentation Subgroup

private theorem liftedKernel_conjAct {N E F Q : Type*} [Group N] [Group E] [Group F] [Group Q]
    (S : GroupExtension N E Q) {q : F →* Q} (u : F →* E) (hu : S.rightHom.comp u = q)
    (a : F) (x : q.ker) :
    S.liftedKernel u hu ⟨a*x*a⁻¹, (inferInstance : q.ker.Normal).conj_mem x x.property a⟩ =
      S.conjAct (u a) (S.liftedKernel u hu x) := by
  apply S.inl_injective
  rw [S.inl_liftedKernel, S.inl_conjAct_comm, S.inl_liftedKernel]
  change u (a*(x : F)*a⁻¹) = _
  rw [map_mul, map_mul, map_inv]

/-- Central coordinates on a normally generating relator list and the common
lift action determine all relator values. -/
theorem liftedKernel_eq_of_central_relator_digits {N E E' F Q J : Type*}
    [Group N] [Group E] [Group E'] [Group F] [Group Q]
    (S : GroupExtension N E Q) (T : GroupExtension N E' Q) (q : F →* Q)
    (r : J → F) (hr : q.ker = normalClosure (Set.range r))
    (u : F →* E) (v : F →* E') (hu : S.rightHom.comp u = q) (hv : T.rightHom.comp v = q)
    (hact : S.conjAct.comp u = T.conjAct.comp v)
    (hc : ∀ j, centerDigit (S.liftedKernel u hu ⟨r j, hr ▸ subset_normalClosure (Set.mem_range_self j)⟩) =
      centerDigit (T.liftedKernel v hv ⟨r j, hr ▸ subset_normalClosure (Set.mem_range_self j)⟩)) :
    S.liftedKernel u hu = T.liftedKernel v hv := by
  let f := S.liftedKernel u hu
  let g := T.liftedKernel v hv
  let D := (f.eqLocus g).map q.ker.subtype
  let : D.Normal := ⟨fun z hz a => by
    obtain ⟨x, hx, rfl⟩ := hz
    let y : q.ker := ⟨a*x*a⁻¹, (inferInstance : q.ker.Normal).conj_mem x x.property a⟩
    refine ⟨y, ?_, rfl⟩
    change S.liftedKernel u hu y = T.liftedKernel v hv y
    rw [liftedKernel_conjAct, liftedKernel_conjAct, show S.conjAct (u a) = T.conjAct (v a)
      from DFunLike.congr_fun hact a, show f x = g x from hx]⟩
  have hD : q.ker ≤ D := by
    rw [hr]
    apply normalClosure_le_normal
    rintro _ ⟨j, rfl⟩
    let x : q.ker := ⟨r j, hr ▸ subset_normalClosure (Set.mem_range_self j)⟩
    refine ⟨x, eq_of_conj_of_centerDigit ?_ (hc j), rfl⟩
    change MulAut.conj (S.liftedKernel u hu x) = MulAut.conj (T.liftedKernel v hv x)
    rw [← GroupExtension.Section.conjAct_inl_eq_conj (S := S),
      ← GroupExtension.Section.conjAct_inl_eq_conj (S := T), S.inl_liftedKernel, T.inl_liftedKernel]
    exact DFunLike.congr_fun hact _
  ext x
  obtain ⟨y, hy, he⟩ := hD x.property
  exact (Subtype.ext he : y = x) ▸ hy

/-- Count fixed-kernel extensions with prescribed simultaneous generator actions
using one central coordinate per defining relator of a subgroup of coprime index. -/
theorem gWith_extension_le_of_presented_subgroup_defects
    (N Q : Type) [Group N] [Finite N] [Group Q] [Finite Q]
    {ι : Type*} [Finite ι] (q : ι → Q) (hq : Subgroup.closure (Set.range q) = ⊤)
    (A : Set (ι → MulAut N)) (P : Subgroup Q) {κ J : Type*} [Finite J]
    (p : κ → P) (hp : closure (Set.range p) = ⊤) (r : J → FreeGroup κ)
    (hr : (FreeGroup.lift p).ker = normalClosure (Set.range r))
    (hIndex : (Nat.card N).Coprime P.index) :
    gWith (fun E => ∃ S : GroupExtension N E Q, ∃ l : ι → E,
      (∀ i, S.rightHom (l i) = q i) ∧ (fun i => S.conjAct (l i)) ∈ A)
      (Nat.card N * Nat.card Q) ≤ Nat.card A * Nat.card (Subgroup.center N) ^ Nat.card J := by
  classical
  let C (E : FiniteGrp.{0}) := ∃ S : GroupExtension N E Q, ∃ l : ι → E,
    (∀ i, S.rightHom (l i) = q i) ∧ (fun i => S.conjAct (l i)) ∈ A
  let X := classesWith C (Nat.card N * Nat.card Q)
  have hrep (x : X) : ∃ E : FiniteGrp.{0}, C E ∧ cls E = x.val := by
    obtain ⟨E, ⟨_, hC⟩, hcls⟩ := x.property
    exact ⟨E, hC, hcls⟩
  choose E hE hcls using hrep
  choose S l hl hA using hE
  let RS (x : X) := (S x).restrict P
  let w (x : X) : (S x).Section :=
    GroupExtension.sectionOfGeneratorLifts (S x) q (GroupExtension.generatorWord q hq)
      (GroupExtension.lift_generatorWord q hq) (l x) (hl x)
  let k (x : X) (j : κ) : P.comap (S x).rightHom :=
    ⟨w x (p j), by
      change (S x).rightHom (w x (p j)) ∈ P
      rw [(w x).rightHom_section]
      exact (p j).property⟩
  have hk (x : X) (j : κ) : (RS x).rightHom (k x j) = p j :=
    Subtype.ext ((w x).rightHom_section (p j))
  let wP (x : X) : (RS x).Section :=
    GroupExtension.sectionOfGeneratorLifts (RS x) p
      (GroupExtension.generatorWord p hp)
      (GroupExtension.lift_generatorWord p hp) (k x) (hk x)
  let s (x : X) : (S x).Section := sectionFromRestriction P (w x) (wP x)
  have hs (x : X) : s x 1 = 1 := by
    have hPone : (1 : Q) ∈ P := P.one_mem
    change (if h : (1 : Q) ∈ P then (wP x ⟨1, h⟩ : E x) else w x 1) = 1
    rw [dite_eq_left hPone]
    have h : wP x 1 = 1 := by
      simp [wP, GroupExtension.sectionOfGeneratorLifts, GroupExtension.generatorWord]
    exact congrArg Subtype.val h
  let F := FreeGroup.lift p
  let V (x : X) := FreeGroup.lift (k x)
  have hV (x : X) : (RS x).rightHom.comp (V x) = F := by
    apply FreeGroup.ext_hom
    intro i
    simpa only [F, V, MonoidHom.comp_apply, FreeGroup.lift_apply_of] using hk x i
  let z (j : J) : F.ker := ⟨r j, hr ▸ subset_normalClosure (Set.mem_range_self j)⟩
  let code (x : X) : A × (J → center N) :=
    (⟨fun i => (S x).conjAct (l x i), hA x⟩, fun j => centerDigit ((RS x).liftedKernel (V x) (hV x) (z j)))
  have hinj : Function.Injective code := by
    intro x y hxy
    have hact (i : ι) : (S x).conjAct (l x i) = (S y).conjAct (l y i) :=
      congrFun (congrArg (fun a : A × (J → center N) => a.1.val) hxy) i
    have hw (u : Q) : (S x).conjAct (w x u) = (S y).conjAct (w y u) :=
      GroupExtension.sectionOfGeneratorLifts_conjAct_eq (S x) (S y) q
        (GroupExtension.generatorWord q hq) (GroupExtension.lift_generatorWord q hq)
        (l x) (l y) (hl x) (hl y) hact u
    have hkact (i : κ) : (RS x).conjAct (k x i) = (RS y).conjAct (k y i) := by
      rw [restrict_conjAct, restrict_conjAct]
      exact hw (p i)
    have hact' (u : Q) : (S x).conjAct (s x u) = (S y).conjAct (s y u) := by
      by_cases hu : u ∈ P
      · change (S x).conjAct (if h : u ∈ P then (wP x ⟨u, h⟩ : E x) else w x u) =
          (S y).conjAct (if h : u ∈ P then (wP y ⟨u, h⟩ : E y) else w y u)
        rw [dite_eq_left hu, dite_eq_left hu]
        have hp' := GroupExtension.sectionOfGeneratorLifts_conjAct_eq
          (RS x) (RS y) p (GroupExtension.generatorWord p hp)
          (GroupExtension.lift_generatorWord p hp)
          (k x) (k y) (hk x) (hk y) hkact ⟨u, hu⟩
        change (RS x).conjAct (wP x ⟨u, hu⟩) = (RS y).conjAct (wP y ⟨u, hu⟩) at hp'
        rw [restrict_conjAct, restrict_conjAct] at hp'
        exact hp'
      · change (S x).conjAct (if h : u ∈ P then (wP x ⟨u, h⟩ : E x) else w x u) =
          (S y).conjAct (if h : u ∈ P then (wP y ⟨u, h⟩ : E y) else w y u)
        rw [dite_eq_right hu, dite_eq_right hu]
        exact hw u
    have hlocal : (RS x).conjAct.comp (V x) = (RS y).conjAct.comp (V y) := by
      apply FreeGroup.ext_hom
      intro i
      simpa only [V, MonoidHom.comp_apply, FreeGroup.lift_apply_of] using hkact i
    have hkernel := liftedKernel_eq_of_central_relator_digits (RS x) (RS y) F r hr
      (V x) (V y) (hV x) (hV y) hlocal (fun j => congrFun (congrArg Prod.snd hxy) j)
    have hfactor (u v : Q) (hu : u ∈ P) (hv : v ∈ P) :
        (s x).factorSet u v = (s y).factorSet u v := by
      let a : P := ⟨u, hu⟩
      let b : P := ⟨v, hv⟩
      let word := GroupExtension.generatorWord p hp
      let w₀ := word a * word b * (word (a*b))⁻¹
      have hw₀ : w₀ ∈ F.ker := by
        change FreeGroup.lift p (word a * word b * (word (a*b))⁻¹) = 1
        rw [map_mul, map_mul, map_inv]
        simp only [word, GroupExtension.lift_generatorWord, mul_inv_cancel]
      have heval (i : X) : (s i).factorSet u v = (RS i).liftedKernel (V i) (hV i) ⟨w₀, hw₀⟩ := by
        apply (RS i).inl_injective
        rw [(RS i).inl_liftedKernel]
        change _ = (V i) (word a * word b * (word (a*b))⁻¹)
        rw [map_mul, map_mul, map_inv]
        apply (eq_mul_inv_iff_mul_eq).mpr
        exact sectionFromRestriction_factor_local P (w i) (wP i) a b
      rw [heval x, heval y, hkernel]
    obtain ⟨e'⟩ := GroupExtension.Section.equiv_of_same_data_on_subgroup
      (s x) (s y) (hs x) (hs y) hact' P hIndex hfactor
    exact Subtype.ext ((hcls x).symm.trans (((cls_eq_iff _ _).mpr ⟨e'.toMulEquiv⟩).trans (hcls y)))
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card (A × (J → center N)) := Nat.card_le_card_of_injective code hinj
    _ = Nat.card A * Nat.card (Subgroup.center N) ^ Nat.card J := by rw [Nat.card_prod, Nat.card_fun]

end Erdos1160

/-- info: 'Erdos1160.gWith_extension_le_of_presented_subgroup_defects' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_extension_le_of_presented_subgroup_defects
