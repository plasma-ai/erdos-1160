module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section

open Subgroup
open scoped commutatorElement

namespace Erdos1160

variable {G H : Type*} [Group G] [Group H]

/-- The subgroup generated normally by commutators with the ambient group
and squares of elements of a subgroup. -/
def exponentTwoLayer (N : Subgroup G) : Subgroup G :=
  ⁅N, ⊤⁆ ⊔ normalClosure ((fun x : G => x ^ 2) '' (N : Set G))

instance (N : Subgroup G) [N.Normal] : (exponentTwoLayer N).Normal :=
  inferInstanceAs ((⁅N, ⊤⁆ ⊔ normalClosure ((fun x : G => x ^ 2) '' (N : Set G))).Normal)

theorem exponentTwoLayer_le (N : Subgroup G) [N.Normal] : exponentTwoLayer N ≤ N := by
  apply sup_le (commutator_le_left N ⊤)
  exact normalClosure_le_normal (by rintro _ ⟨x, hx, rfl⟩; exact N.pow_mem hx 2)

theorem square_mem_exponentTwoLayer {N : Subgroup G} {x : G} (hx : x ∈ N) :
    x ^ 2 ∈ exponentTwoLayer N := by
  have h : x ^ 2 ∈ normalClosure ((fun z : G => z ^ 2) '' (N : Set G)) :=
    subset_normalClosure ⟨x, hx, rfl⟩
  exact mem_sup_right h

theorem exponentTwoLayer_map (N : Subgroup G) (f : G →* H) (hf : Function.Surjective f) :
    (exponentTwoLayer N).map f = exponentTwoLayer (N.map f) := by
  rw [exponentTwoLayer, exponentTwoLayer, Subgroup.map_sup, map_commutator, map_top_of_surjective f hf,
    map_normalClosure _ f hf]
  congr 2
  ext y
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨f x, mem_map_of_mem f hx, (map_pow f x 2).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x ^ 2, ⟨x, hx, rfl⟩, map_pow f x 2⟩

/-- A central commutator is multiplicative in each variable. -/
def centralCommutatorRight {R K : Subgroup G} (hK : K ≤ center G) (hR : ⁅R, ⊤⁆ ≤ K)
    (x : R) : G →* G where
  toFun y := ⁅(x : G), y⁆
  map_one' := commutatorElement_one_right (x : G)
  map_mul' y z := by
    have hc := (mem_center_iff.mp (hK (hR (commutator_mem_commutator x.property (mem_top z))))) y
    rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc ⁅(x : G), y⁆ y, hc]
    simp [mul_assoc]

/-- A central commutator is multiplicative in its left variable on the subgroup. -/
def centralCommutatorLeft {R K : Subgroup G} (hK : K ≤ center G) (hR : ⁅R, ⊤⁆ ≤ K)
    (y : G) : R →* G where
  toFun x := ⁅(x : G), y⁆
  map_one' := commutatorElement_one_left y
  map_mul' x z := by
    change ⁅(x : G) * (z : G), y⁆ = ⁅(x : G), y⁆ * ⁅(z : G), y⁆
    have hc := mem_center_iff.mp (hK (hR (commutator_mem_commutator z.property (mem_top y))))
    rw [commutatorElement_mul_left_eq_conj_mul, hc x, mul_inv_cancel_right, hc]

/-- Homomorphisms with commutative image of exponent dividing two kill the
commutators and squares of the ambient group. -/
theorem exponentTwoLayer_top_le_ker (f : G →* H) (hcomm : ∀ x y, Commute (f x) (f y))
    (hsq : ∀ x, f x ^ 2 = 1) : exponentTwoLayer (⊤ : Subgroup G) ≤ f.ker := by
  apply sup_le
  · exact commutator_le.mpr fun x _ y _ => by
      change f ⁅x, y⁆ = 1
      rw [map_commutatorElement, (hcomm x y).commutator_eq]
  · apply normalClosure_le_normal
    rintro _ ⟨x, _, rfl⟩
    change f (x ^ 2) = 1
    rw [map_pow, hsq]

/-- A subgroup inside the commutators and squares of the ambient group is
abelian when its commutators with the ambient group are central of exponent two. -/
theorem commute_of_le_exponentTwoLayer {R K : Subgroup G} (hK : K ≤ center G)
    (hK₂ : ∀ x ∈ K, x ^ 2 = 1) (hR : ⁅R, ⊤⁆ ≤ K)
    (hPhi : R ≤ exponentTwoLayer (⊤ : Subgroup G)) (x y : R) :
    Commute (x : G) (y : G) := by
  let f := centralCommutatorRight hK hR x
  have himage (z : G) : f z ∈ K := hR (commutator_mem_commutator x.property (mem_top z))
  have hk := exponentTwoLayer_top_le_ker f
    (fun z w => mem_center_iff.mp (hK (himage w)) (f z)) (fun z => hK₂ _ (himage z))
  exact commutatorElement_eq_one_iff_commute.mp (hk (hPhi y.property))

/-- Squaring on the subgroup is a homomorphism under the centrality and
exponent hypotheses. -/
def centralSquare {R K : Subgroup G} (hK : K ≤ center G) (hK₂ : ∀ x ∈ K, x ^ 2 = 1)
    (hR : ⁅R, ⊤⁆ ≤ K) (hPhi : R ≤ exponentTwoLayer (⊤ : Subgroup G)) : R →* G where
  toFun x := (x : G) ^ 2
  map_one' := one_pow 2
  map_mul' x y := (commute_of_le_exponentTwoLayer hK hK₂ hR hPhi x y).mul_pow 2

/-- Quotienting by the commutators and squares of a normal subgroup sends
that subgroup into the center. -/
theorem exponentTwoLayer_quotient_central (N : Subgroup G) [N.Normal] :
    (N.map (QuotientGroup.mk' (exponentTwoLayer N))) ≤ center (G ⧸ exponentTwoLayer N) := by
  let q := QuotientGroup.mk' (exponentTwoLayer N)
  intro _ hz
  obtain ⟨x, hx, rfl⟩ := hz
  apply mem_center_iff.mpr
  intro y
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (exponentTwoLayer N) y
  have h : ⁅x, z⁆ ∈ exponentTwoLayer N :=
    mem_sup_left (commutator_mem_commutator hx (mem_top z))
  have hk : q ⁅x, z⁆ = 1 := by
    change ⁅x, z⁆ ∈ q.ker
    exact (QuotientGroup.ker_mk' (exponentTwoLayer N)).symm ▸ h
  rw [map_commutatorElement] at hk
  exact (commutatorElement_eq_one_iff_mul_comm.mp hk).symm

/-- The same quotient makes the image of the normal subgroup have exponent
at most two. -/
theorem exponentTwoLayer_quotient_square (N : Subgroup G) [N.Normal] {x : G ⧸ exponentTwoLayer N}
    (hx : x ∈ N.map (QuotientGroup.mk' (exponentTwoLayer N))) : x ^ 2 = 1 := by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [← map_pow]
  change y ^ 2 ∈ (QuotientGroup.mk' (exponentTwoLayer N)).ker
  rw [QuotientGroup.ker_mk']
  exact square_mem_exponentTwoLayer hy

/-- A lift from the subgroup contributes one square and one commutator for
each generator of the ambient group. -/
def exponentTwoLayerGenerator {R : Subgroup G} {ι κ : Type*}
    (x : ι → G) (y : κ → R) (p : κ × Option ι) : G :=
  match p.2 with
  | none => (y p.1 : G) ^ 2
  | some i => ⁅(y p.1 : G), x i⁆

/-- In the central elementary quotient, chosen generators for the ambient
group and the relative subgroup generate the entire commutator and square layer. -/
theorem exponentTwoLayer_eq_closure {R K : Subgroup G} {ι κ : Type*} (x : ι → G) (y : κ → R)
    (hK : K ≤ center G) (hK₂ : ∀ k ∈ K, k ^ 2 = 1) (hR : exponentTwoLayer R ≤ K)
    (hPhi : R ≤ exponentTwoLayer (⊤ : Subgroup G)) (hx : closure (Set.range x) = ⊤)
    (hy : closure (Set.range y) ⊔ K.subgroupOf R = ⊤) :
    exponentTwoLayer R = closure (Set.range (exponentTwoLayerGenerator x y)) := by
  let S := closure (Set.range (exponentTwoLayerGenerator x y))
  have hs : S ≤ exponentTwoLayer R := by
    rw [Subgroup.closure_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    cases j with
    | none => exact square_mem_exponentTwoLayer (y i).property
    | some j => exact mem_sup_left (commutator_mem_commutator (y i).property (mem_top (x j)))
  have hr : ⁅R, ⊤⁆ ≤ K := le_sup_left.trans hR
  let : S.Normal := normal_of_le_center (hs.trans (hR.trans hK))
  have hright (i : κ) : ∀ g : G, ⁅(y i : G), g⁆ ∈ S := by
    let f := centralCommutatorRight hK hr (y i)
    have hf : (⊤ : Subgroup G) ≤ S.comap f := by
      rw [← hx]
      rw [Subgroup.closure_le]
      rintro _ ⟨j, rfl⟩
      exact subset_closure ⟨(i, some j), rfl⟩
    exact fun g => hf (mem_top g)
  have hleft (g : G) : ∀ r : R, ⁅(r : G), g⁆ ∈ S := by
    let f := centralCommutatorLeft hK hr g
    have hf : (⊤ : Subgroup R) ≤ S.comap f := by
      rw [← hy]
      apply sup_le
      · rw [Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        exact hright i g
      · intro r hmem
        change (r : G) ∈ K at hmem
        change ⁅(r : G), g⁆ ∈ S
        have hc : Commute (r : G) g := (mem_center_iff.mp (hK hmem) g).symm
        rw [hc.commutator_eq]
        exact S.one_mem
    exact fun r => hf (mem_top r)
  have hsquare : ∀ r : R, (r : G) ^ 2 ∈ S := by
    let f := centralSquare hK hK₂ hr hPhi
    have hf : (⊤ : Subgroup R) ≤ S.comap f := by
      rw [← hy]
      apply sup_le
      · rw [Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        exact subset_closure ⟨(i, none), rfl⟩
      · intro r hmem
        change (r : G) ∈ K at hmem
        change (r : G) ^ 2 ∈ S
        rw [hK₂ _ hmem]
        exact S.one_mem
    exact fun r => hf (mem_top r)
  refine le_antisymm (sup_le ?_ ?_) hs
  · exact commutator_le.mpr fun r hr g _ => hleft g ⟨r, hr⟩
  · exact normalClosure_le_normal (by rintro _ ⟨r, hr, rfl⟩; exact hsquare ⟨r, hr⟩)

/-- The subgroup generated by a finite family in a central elementary abelian
subgroup has at most two choices per generator. -/
theorem card_closure_range_le_two_pow [Finite G] {ι : Type*} [Finite ι] (v : ι → G)
    (hc : closure (Set.range v) ≤ center G)
    (h₂ : ∀ x ∈ closure (Set.range v), x ^ 2 = 1) :
    Nat.card (closure (Set.range v)) ≤ 2 ^ Nat.card ι := by
  classical
  let L := closure (Set.range v)
  let v' (i : ι) : L := ⟨v i, subset_closure ⟨i, rfl⟩⟩
  have hv' : closure (Set.range v') = ⊤ := by
    apply map_injective L.subtype_injective
    rw [MonoidHom.map_closure, ← Set.range_comp, Subgroup.map_top, Subgroup.range_subtype]
    rfl
  let _ : CommGroup L :=
    { (inferInstance : Group L) with
      mul_comm := fun a b => Subtype.ext (mem_center_iff.mp (hc b.property) a) }
  let _ := Fintype.ofFinite ι
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Module (ZMod 2) (Additive L) := AddCommGroup.zmodModule fun x =>
    Subtype.ext (h₂ _ x.toMul.property)
  let _ : Module.Finite (ZMod 2) (Additive L) := Module.Finite.of_finite
  have hcl : AddSubgroup.closure (Set.range (Additive.ofMul ∘ v')) = ⊤ := by
    change AddSubgroup.closure (Additive.toMul ⁻¹' Set.range v') = ⊤
    rw [← Subgroup.toAddSubgroup_closure, hv']
    rfl
  have hspan : Submodule.span (ZMod 2) (Set.range (Additive.ofMul ∘ v')) = ⊤ := by
    have hle : AddSubgroup.closure (Set.range (Additive.ofMul ∘ v')) ≤
        (Submodule.span (ZMod 2) (Set.range (Additive.ofMul ∘ v'))).toAddSubgroup :=
      (AddSubgroup.closure_le _).mpr Submodule.subset_span
    rw [hcl] at hle
    exact eq_top_iff.mpr fun _ hx => hle hx
  change Nat.card (Additive L) ≤ 2 ^ Nat.card ι
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, Nat.card_eq_fintype_card]
  exact Nat.pow_le_pow_right (by decide) (finrank_le_of_span_eq_top hspan)

/-- The commutator and square layer pays for the subgroup generators and
one square per generator in the central elementary quotient. -/
theorem card_exponentTwoLayer_le [Finite G] {R K : Subgroup G} {ι κ : Type*} [Finite ι] [Finite κ]
    (x : ι → G) (y : κ → R) (hK : K ≤ center G) (hK₂ : ∀ k ∈ K, k ^ 2 = 1)
    (hR : exponentTwoLayer R ≤ K) (hPhi : R ≤ exponentTwoLayer (⊤ : Subgroup G))
    (hx : closure (Set.range x) = ⊤) (hy : closure (Set.range y) ⊔ K.subgroupOf R = ⊤) :
    Nat.card (exponentTwoLayer R) ≤ 2 ^ (Nat.card κ * (Nat.card ι + 1)) := by
  have heq := exponentTwoLayer_eq_closure x y hK hK₂ hR hPhi hx hy
  have hle : closure (Set.range (exponentTwoLayerGenerator x y)) ≤ K := heq ▸ hR
  have h := card_closure_range_le_two_pow (exponentTwoLayerGenerator x y)
    (hle.trans hK) (fun z hz => hK₂ z (hle hz))
  rwa [← heq, Nat.card_prod, Finite.card_option] at h

theorem exponentTwoLayer_mono {N R : Subgroup G} (h : N ≤ R) :
    exponentTwoLayer N ≤ exponentTwoLayer R :=
  sup_le_sup (commutator_mono h le_rfl) (normalClosure_mono (Set.image_mono h))

/-- For a central elementary layer with a specified minimal set of relative
generators, its multiplicator grows by at most one ambient generator count per
new dimension. The cardinal form avoids logarithms and dimension coercions. -/
theorem exponentTwoGanea [Finite G] {R N : Subgroup G} [N.Normal]
    {ι κ : Type*} [Finite ι] [Finite κ] (x : ι → G) (y : κ → R)
    (hNR : N ≤ R) (hRN : exponentTwoLayer R ≤ N)
    (hPhi : R ≤ exponentTwoLayer (⊤ : Subgroup G))
    (hx : closure (Set.range x) = ⊤) (hy : closure (Set.range y) ⊔ N.subgroupOf R = ⊤)
    (hr : N.relIndex R = 2 ^ Nat.card κ) :
    Nat.card (N.map (QuotientGroup.mk' (exponentTwoLayer N))) ≤
      (exponentTwoLayer R).relIndex R * 2 ^ (Nat.card κ * Nat.card ι) := by
  let q := QuotientGroup.mk' (exponentTwoLayer N)
  let U := R.map q
  let C := N.map q
  let T := exponentTwoLayer U
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
  have hk : q.ker = exponentTwoLayer N := QuotientGroup.ker_mk' _
  have hkN : q.ker ≤ N := hk.symm ▸ exponentTwoLayer_le N
  have hkR : q.ker ≤ R := hkN.trans hNR
  have hkT : q.ker ≤ exponentTwoLayer R := hk.symm ▸ exponentTwoLayer_mono hNR
  have hTC : T ≤ C := by
    change exponentTwoLayer (R.map q) ≤ N.map q
    rw [← exponentTwoLayer_map R q hq]
    exact map_mono hRN
  have hCU : C ≤ U := map_mono hNR
  have hPhi' : U ≤ exponentTwoLayer ⊤ := by
    have h := map_mono (f := q) hPhi
    rwa [exponentTwoLayer_map ⊤ q hq, map_top_of_surjective q hq] at h
  let qR : R →* U := (q.comp R.subtype).codRestrict U (fun r => mem_map_of_mem q r.property)
  have hqR : Function.Surjective qR := by
    intro r
    obtain ⟨g, hg, he⟩ := r.property
    exact ⟨⟨g, hg⟩, Subtype.ext he⟩
  have hqx : closure (Set.range (q ∘ x)) = ⊤ := by
    rw [Set.range_comp, ← MonoidHom.map_closure, hx, map_top_of_surjective q hq]
  have hqN : (N.subgroupOf R).map qR = C.subgroupOf U := by
    ext z
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact mem_map_of_mem q hn
    · intro hz
      change (z : G ⧸ exponentTwoLayer N) ∈ N.map q at hz
      obtain ⟨n, hn, he⟩ := hz
      exact ⟨⟨n, hNR hn⟩, hn, Subtype.ext he⟩
  have hqy : closure (Set.range (qR ∘ y)) ⊔ C.subgroupOf U = ⊤ := by
    rw [Set.range_comp, ← MonoidHom.map_closure, ← hqN, ← Subgroup.map_sup, hy,
      map_top_of_surjective qR hqR]
  have hT : Nat.card T ≤ 2 ^ (Nat.card κ * (Nat.card ι + 1)) :=
    card_exponentTwoLayer_le (q ∘ x) (qR ∘ y) (exponentTwoLayer_quotient_central N)
      (fun _ hz => exponentTwoLayer_quotient_square N hz) hTC hPhi' hqx hqy
  rw [mul_add, mul_one, pow_add] at hT
  have hCr : C.relIndex U = 2 ^ Nat.card κ := by
    change (N.map q).relIndex (R.map q) = _
    rw [relIndex_map_map, sup_eq_left.mpr hkN, sup_eq_left.mpr hkR, hr]
  have hTr : T.relIndex U = (exponentTwoLayer R).relIndex R := by
    change (exponentTwoLayer (R.map q)).relIndex (R.map q) = _
    rw [← exponentTwoLayer_map R q hq, relIndex_map_map,
      sup_eq_left.mpr hkT, sup_eq_left.mpr hkR]
  have hCcard := C.relIndex_mul_card U
  have hTcard := T.relIndex_mul_card U
  rw [inf_of_le_left hCU, hCr] at hCcard
  rw [inf_of_le_left (hTC.trans hCU), hTr] at hTcard
  change Nat.card C ≤ _
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (Nat.card κ))
  calc
    2 ^ Nat.card κ * Nat.card C = Nat.card U := hCcard
    _ = (exponentTwoLayer R).relIndex R * Nat.card T := hTcard.symm
    _ ≤ (exponentTwoLayer R).relIndex R * (2 ^ (Nat.card κ * Nat.card ι) * 2 ^ Nat.card κ) :=
      Nat.mul_le_mul_left _ hT
    _ = 2 ^ Nat.card κ * ((exponentTwoLayer R).relIndex R * 2 ^ (Nat.card κ * Nat.card ι)) := by
      ac_rfl

/-- The relative generators in the mod-two Ganea bound can be chosen by
lifting a basis of the elementary quotient. -/
theorem exists_exponentTwoGanea [Finite G] {R N : Subgroup G} [N.Normal]
    {ι : Type*} [Finite ι] (x : ι → G) (hNR : N ≤ R) (hRN : exponentTwoLayer R ≤ N)
    (hPhi : R ≤ exponentTwoLayer (⊤ : Subgroup G)) (hx : closure (Set.range x) = ⊤) :
    ∃ r : ℕ, N.relIndex R = 2 ^ r ∧
      (exponentTwoLayer N).relIndex N ≤ (exponentTwoLayer R).relIndex R * 2 ^ (r * Nat.card ι) := by
  classical
  let C := N.subgroupOf R
  let Q := R ⧸ C
  let q := QuotientGroup.mk' C
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective C
  have hk : q.ker = C := QuotientGroup.ker_mk' C
  have hcomm (a b : Q) : a * b = b * a := by
    obtain ⟨a, rfl⟩ := hq a
    obtain ⟨b, rfl⟩ := hq b
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [← map_commutatorElement]
    change ⁅a, b⁆ ∈ q.ker
    rw [hk]
    change ⁅(a : G), (b : G)⁆ ∈ N
    exact hRN (mem_sup_left (commutator_mem_commutator a.property (mem_top (b : G))))
  have hsquare (a : Q) : a ^ 2 = 1 := by
    obtain ⟨a, rfl⟩ := hq a
    rw [← map_pow]
    change a ^ 2 ∈ q.ker
    rw [hk]
    exact hRN (square_mem_exponentTwoLayer a.property)
  let _ : CommGroup Q := { (inferInstance : Group Q) with mul_comm := hcomm }
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Module (ZMod 2) (Additive Q) := AddCommGroup.zmodModule fun a => hsquare a.toMul
  let _ : Module.Finite (ZMod 2) (Additive Q) := Module.Finite.of_finite
  let r := Module.finrank (ZMod 2) (Additive Q)
  let b := Module.finBasis (ZMod 2) (Additive Q)
  choose y hy using fun i : Fin r => hq (Additive.toMul (b i))
  have hgen : closure (Set.range (q ∘ y)) = ⊤ := by
    let L := closure (Set.range (q ∘ y))
    have hspan : Submodule.span (ZMod 2) (Set.range b) ≤
        AddSubgroup.toZModSubmodule 2 L.toAddSubgroup := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change Additive.toMul (b i) ∈ L
      exact subset_closure ⟨i, hy i⟩
    rw [b.span_eq] at hspan
    refine top_unique fun z _ => ?_
    have hz : Additive.ofMul z ∈ (⊤ : Submodule (ZMod 2) (Additive Q)) := Submodule.mem_top
    exact hspan hz
  have hy' : closure (Set.range y) ⊔ C = ⊤ := by
    rw [← hk, ← comap_map_eq, MonoidHom.map_closure, ← Set.range_comp, hgen, comap_top]
  have hr : N.relIndex R = 2 ^ r := by
    change Nat.card (Additive Q) = 2 ^ r
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  refine ⟨r, hr, ?_⟩
  have hr' : N.relIndex R = 2 ^ Nat.card (Fin r) := by simpa only [Nat.card_fin] using hr
  have h := exponentTwoGanea x y hNR hRN hPhi hx hy' hr'
  rw [← relIndex_ker, QuotientGroup.ker_mk', Nat.card_fin] at h
  exact h

end Erdos1160

/-- info: 'Erdos1160.exists_exponentTwoGanea' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1160.exists_exponentTwoGanea
