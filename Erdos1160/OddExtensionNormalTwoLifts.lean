module

public import Erdos1160.GroupExtensionKernelCount
public import Erdos1160.NormalAbelianHallCount
import Erdos1160.NormalizerSylowTwo

/-!
# Lifting a normal Sylow two subgroup across a ternary kernel

Frattini's argument lifts any chosen quotient element to the normalizer of
a Sylow two subgroup upstairs. The lift then acts on this subgroup exactly
as the chosen quotient element acts below.
-/

@[expose] public section

namespace Erdos1160

local instance oddExtensionLift_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- A Sylow two subgroup of the quotient lifts by a homomorphism, and each
element of the quotient has a lift normalizing its image. -/
theorem exists_lift_normal_sylow_two
    {N E Q : Type} [Group N] [Group E] [Group Q] [Finite E]
    (S : GroupExtension N E Q) (hN : IsPGroup 3 N) (P : Sylow 2 Q)
    [(P : Subgroup Q).Normal] (z : Q) :
    ∃ l : P →* E, ∃ y : E,
      (∀ u : P, S.rightHom (l u) = u.val) ∧ S.rightHom y = z ∧
        ∀ u : P, y * l u * y⁻¹ = l (MulAut.conjNormal (H := P.toSubgroup) z u) := by
  obtain ⟨R, hR⟩ := Sylow.mapSurjective_surjective S.rightHom_surjective 2 P
  have hmap : R.toSubgroup.map S.rightHom = P.toSubgroup := congrArg Sylow.toSubgroup hR
  let r : R →* P := (S.rightHom.domRestrict R.toSubgroup).codRestrict P
    (fun x => by
      change S.rightHom x.val ∈ P.toSubgroup
      exact hmap ▸ Subgroup.mem_map_of_mem S.rightHom x.property)
  have hker : IsPGroup 3 S.rightHom.ker :=
    S.range_inl_eq_ker_rightHom ▸ hN.of_surjective S.inl.rangeRestrict S.inl.rangeRestrict_surjective
  have hdis : Disjoint S.rightHom.ker R.toSubgroup :=
    IsPGroup.disjoint_of_ne 3 2 (by decide) _ _ hker R.isPGroup'
  have hrI : Function.Injective r := by
    intro a b hab
    have hm : S.rightHom ((a / b : R) : E) = 1 := by
      change S.rightHom (a.val / b.val) = 1
      rw [map_div]
      exact div_eq_one.mpr (congrArg Subtype.val hab)
    have h := Subgroup.disjoint_def.mp hdis (MonoidHom.mem_ker.mpr hm) (a / b).property
    exact div_eq_one.mp (Subtype.ext h)
  have hrS : Function.Surjective r := by
    intro u
    have hm : u.val ∈ R.toSubgroup.map S.rightHom := by rw [hmap]; exact u.property
    obtain ⟨w, hw, he⟩ := Subgroup.mem_map.mp hm
    exact ⟨⟨w, hw⟩, Subtype.ext he⟩
  let e := MulEquiv.ofBijective r ⟨hrI, hrS⟩
  let l := R.toSubgroup.subtype.comp e.symm.toMonoidHom
  have hl (u : P) : S.rightHom (l u) = u.val :=
    congrArg Subtype.val (e.apply_symm_apply u)
  let K := P.toSubgroup.comap S.rightHom
  have hRK : R.toSubgroup ≤ K := Subgroup.map_le_iff_le_comap.mp hmap.le
  have htop : Subgroup.normalizer (R : Set E) ⊔ K = ⊤ := R.normalizer_sup_eq_top' hRK
  have hKmap : K.map S.rightHom = P.toSubgroup := by
    change (P.toSubgroup.comap S.rightHom).map S.rightHom = _
    rw [Subgroup.map_comap_eq, MonoidHom.range_eq_top.mpr S.rightHom_surjective, top_inf_eq]
  have hKN : K.map S.rightHom ≤ (Subgroup.normalizer (R : Set E)).map S.rightHom := by
    rw [hKmap, ← hmap]
    exact Subgroup.map_mono Subgroup.le_normalizer
  have hNmap : (Subgroup.normalizer (R : Set E)).map S.rightHom = ⊤ := by
    have h := congrArg (Subgroup.map S.rightHom) htop
    rwa [Subgroup.map_sup, sup_of_le_left hKN,
      Subgroup.map_top_of_surjective S.rightHom S.rightHom_surjective] at h
  obtain ⟨y, hyN, hy⟩ := Subgroup.mem_map.mp (hNmap.symm ▸ Subgroup.mem_top z)
  refine ⟨l, y, hl, hy, fun u => ?_⟩
  have hm : y * l u * y⁻¹ ∈ R.toSubgroup :=
    ((Subgroup.mem_normalizer_iff.mp hyN) (l u)).mp (e.symm u).property
  apply congrArg Subtype.val
    (hrI (show r ⟨y * l u * y⁻¹, hm⟩ = r (e.symm (MulAut.conjNormal z u)) from ?_))
  apply Subtype.ext
  change S.rightHom (y * l u * y⁻¹) = S.rightHom (l (MulAut.conjNormal z u))
  rw [hl, map_mul, map_mul, map_inv, hl, hy, MulAut.conjNormal_apply]

/-- With a fixed kernel automorphism Sylow two subgroup, the subgroup lift
can be chosen to act through that Sylow subgroup. -/
theorem exists_normalized_lift_normal_sylow_two
    {N E Q : Type} [Group N] [Group E] [Group Q] [Finite N] [Finite E]
    (S : GroupExtension N E Q) (hN : IsPGroup 3 N) (P : Sylow 2 Q)
    [(P : Subgroup Q).Normal] (z : Q) (T : Sylow 2 (MulAut N)) :
    ∃ S' : GroupExtension N E Q, ∃ l : P →* E, ∃ y : E,
      (∀ u : P, S'.rightHom (l u) = u.val) ∧ S'.rightHom y = z ∧
        (∀ u : P, y * l u * y⁻¹ = l (MulAut.conjNormal (H := P.toSubgroup) z u)) ∧
        ∀ u : P, S'.conjAct (l u) ∈ T.toSubgroup := by
  let : Finite (MulAut N) := Finite.of_injective
    (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  obtain ⟨l, y, hl, hy, hconj⟩ := exists_lift_normal_sylow_two S hN P z
  obtain ⟨ψ, a, ha⟩ := exists_conj_hom_into_sylow P.isPGroup' T (S.conjAct.comp l)
  let S' := changeKernel a⁻¹ S
  refine ⟨S', l, y, hl, hy, hconj, fun u => ?_⟩
  change (changeKernel a⁻¹ S).conjAct (l u) ∈ T.toSubgroup
  rw [conjAct_changeKernel_eq, inv_inv]
  have h := DFunLike.congr_fun ha u
  change (ψ u : MulAut N) = a * S.conjAct (l u) * a⁻¹ at h
  rw [← h]
  exact (ψ u).property

end Erdos1160

/-- info: 'Erdos1160.exists_normalized_lift_normal_sylow_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_normalized_lift_normal_sylow_two
