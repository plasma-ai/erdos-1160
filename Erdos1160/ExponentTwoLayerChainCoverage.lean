module

public import Erdos1160.ExponentTwoLayerChainTotals
public import Mathlib.GroupTheory.PGroup

@[expose] public section

open Subgroup
open scoped commutatorElement

namespace Erdos1160

variable {G : Type*} [Group G]

/-- In a finite 2-group, a normal subgroup of even order contains a central subgroup of order two. -/
private theorem exists_central_card_two_le [Finite G] (hG : IsPGroup 2 G)
    (A : Subgroup G) [A.Normal] (hA : 2 ∣ Nat.card A) :
    ∃ C : Subgroup G, C ≤ A ∧ C ≤ center G ∧ Nat.card C = 2 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfix : (1 : A) ∈ MulAction.fixedPoints (ConjAct G) A :=
    MulAction.mem_fixedPoints.mpr fun g => smul_one g
  have hconj : IsPGroup 2 (ConjAct G) := hG.of_equiv ConjAct.toConjAct
  obtain ⟨b, hb, hbne⟩ := hconj.exists_fixed_point_of_prime_dvd_card_of_fixed_point A hA hfix
  have hbfix : (b : G) ∈ MulAction.fixedPoints (ConjAct G) G :=
    MulAction.mem_fixedPoints.mpr fun g =>
      congrArg (fun z : A => (z : G)) (MulAction.mem_fixedPoints.mp hb g)
  have hbc : (b : G) ∈ center G := by
    change (b : G) ∈ (center G : Set G)
    simpa only [ConjAct.fixedPoints_eq_center] using hbfix
  let D := A ⊓ center G
  let bD : D := ⟨b, b.property, hbc⟩
  have hbD : (1 : D) ≠ bD := fun h => hbne (Subtype.ext (congrArg (fun z : D => (z : G)) h))
  let _ : Nontrivial D := ⟨⟨1, bD, hbD⟩⟩
  have hd : 2 ∣ Nat.card D := (hG.to_subgroup D).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne'
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := D) 2 hd
  let C := zpowers (z : G)
  have hCD : C ≤ D := zpowers_le.mpr z.property
  have hc : Nat.card C = 2 := by
    rw [Nat.card_zpowers]
    exact (orderOf_injective D.subtype D.subtype_injective z).trans hz
  exact ⟨C, hCD.trans inf_le_left, hCD.trans inf_le_right, hc⟩

/-- A normal subgroup of even relative index in a finite 2-group quotient admits a
normal index-two extension whose commutators and squares lie in the original subgroup. -/
theorem exists_exponentTwoLayerCardTwoAbove {R N : Subgroup G} [R.Normal] [N.Normal] [N.FiniteIndex]
    (hNR : N ≤ R) (hG : IsPGroup 2 (G ⧸ N)) (hindex : 2 ∣ N.relIndex R) :
    ∃ M : Subgroup G, M.Normal ∧ N ≤ M ∧ M ≤ R ∧ N.relIndex M = 2 ∧ exponentTwoLayer M ≤ N := by
  let q := QuotientGroup.mk' N
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective N
  have hker : q.ker = N := QuotientGroup.ker_mk' N
  let A := R.map q
  let _ : A.Normal := (inferInstance : R.Normal).map q hq
  have hA : N.relIndex R = Nat.card A :=
    ((congrArg (fun S : Subgroup G => S.relIndex R) hker).symm).trans (relIndex_ker R q)
  obtain ⟨C, hCA, hcent, hCcard⟩ := exists_central_card_two_le hG A (hA ▸ hindex)
  let _ : C.Normal := normal_of_le_center hcent
  let M := C.comap q
  have hNM : N ≤ M := QuotientGroup.le_comap_mk' N C
  have hMR : M ≤ R := calc
    M ≤ A.comap q := comap_mono hCA
    _ = R := by
      change (R.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = R
      rw [QuotientGroup.comap_map_mk', sup_eq_right.mpr hNR]
  have hMmap : M.map q = C := map_comap_eq_self_of_surjective hq C
  have hMindex : N.relIndex M = 2 := by rw [← hker, relIndex_ker, hMmap, hCcard]
  refine ⟨M, inferInstance, hNM, hMR, hMindex, ?_⟩
  apply sup_le
  · apply commutator_le.mpr
    intro a ha b _
    rw [← hker]
    change q ⁅a, b⁆ = 1
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mem_center_iff.mp (hcent ha) (q b)).symm
  · apply normalClosure_le_normal
    rintro _ ⟨a, ha, rfl⟩
    rw [← hker]
    change q (a ^ 2) = 1
    rw [map_pow]
    exact congrArg Subtype.val (hCcard ▸ (pow_card_eq_one' (x := (⟨q a, ha⟩ : C))))

private def exponentTwoLayerChainSnoc : (rs : List ℕ) → (R : Subgroup G) →
    (c : ExponentTwoLayerChains rs R) → (r : ℕ) →
    (N : ExponentTwoLayerChild (exponentTwoLayerChainLast rs R c) r) →
    {c' : ExponentTwoLayerChains (rs ++ [r]) R // exponentTwoLayerChainLast (rs ++ [r]) R c' = N.1.1}
  | [], _, _, _, N => ⟨⟨N, PUnit.unit⟩, rfl⟩
  | _ :: rs, _, ⟨M, c⟩, r, N =>
    let c' := exponentTwoLayerChainSnoc rs M.1.1 c r N
    ⟨⟨M, c'.1⟩, c'.2⟩

/-- A normal subgroup with 2-group quotient is the last subgroup of a chain
whose successive relative indices are all two. -/
theorem exists_exponentTwoLayerChain_of_pGroup (t : ℕ) {R N : Subgroup G} [R.Normal] [N.Normal]
    [N.FiniteIndex] (hNR : N ≤ R) (hG : IsPGroup 2 (G ⧸ N)) (hr : N.relIndex R = 2 ^ t) :
    ∃ c : ExponentTwoLayerChains (List.replicate t 1) R,
      exponentTwoLayerChainLast (List.replicate t 1) R c = N := by
  induction t generalizing N with
  | zero =>
    have hRN : R ≤ N := relIndex_eq_one.mp (hr.trans (pow_zero 2))
    exact ⟨PUnit.unit, le_antisymm hRN hNR⟩
  | succ t ih =>
    have heven : 2 ∣ N.relIndex R := by rw [hr, pow_succ]; exact dvd_mul_left 2 _
    obtain ⟨M, hM, hNM, hMR, hMNindex, hMNLayer⟩ := exists_exponentTwoLayerCardTwoAbove hNR hG heven
    let _ := hM
    let _ := finiteIndex_of_le hNM
    have hMindex : M.relIndex R = 2 ^ t := by
      have h := relIndex_mul_relIndex N M R hNM hMR
      rw [hMNindex, hr, pow_succ'] at h
      exact Nat.eq_of_mul_eq_mul_left (by decide) h
    let q : G ⧸ N →* G ⧸ M := QuotientGroup.map N M (MonoidHom.id G) hNM
    have hq : Function.Surjective q := by
      intro a
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M a
      exact ⟨QuotientGroup.mk' N g, rfl⟩
    obtain ⟨c, hc⟩ := ih hMR (hG.of_surjective q hq) hMindex
    subst M
    let L := exponentTwoLayerChainLast (List.replicate t 1) R c
    let child : ExponentTwoLayerChild L 1 := ⟨⟨N, hMNLayer, hNM⟩, by simpa using hMNindex⟩
    have c' := exponentTwoLayerChainSnoc (List.replicate t 1) R c 1 child
    rw [List.replicate_add, List.replicate_one]
    exact ⟨c'.1, c'.2⟩

private noncomputable def exponentTwoNormalKernelsEmbedding (R : Subgroup G) [R.Normal] {s : ℕ}
    (hR : R.index = 2 ^ s) (t : ℕ) :
    {N : Subgroup G // N.Normal ∧ N ≤ R ∧ N.relIndex R = 2 ^ t} ↪
      ExponentTwoLayerChains (List.replicate t 1) R := by
  classical
  let Kernels := {N : Subgroup G // N.Normal ∧ N ≤ R ∧ N.relIndex R = 2 ^ t}
  let rs := List.replicate t 1
  have hN (N : Kernels) : ∃ c : ExponentTwoLayerChains rs R, exponentTwoLayerChainLast rs R c = N.1 := by
    let _ : N.1.Normal := N.2.1
    have hcard : N.1.index = 2 ^ (t + s) := by
      rw [← relIndex_mul_index N.2.2.1, N.2.2.2, hR, pow_add]
    let _ : N.1.FiniteIndex := ⟨hcard ▸ Nat.two_pow_pos (t + s) |>.ne'⟩
    have hG : IsPGroup 2 (G ⧸ N.1) := IsPGroup.of_card hcard
    exact exists_exponentTwoLayerChain_of_pGroup t N.2.2.1 hG N.2.2.2
  let f (N : Kernels) := (hN N).choose
  have hf : Function.Injective f := by
    intro N M he
    exact Subtype.ext <| (hN N).choose_spec.symm.trans
      ((congrArg (exponentTwoLayerChainLast rs R) he).trans (hN M).choose_spec)
  exact ⟨f, hf⟩

/-- There are finitely many normal subgroups of the specified relative index
below a normal subgroup of 2-power index in a finitely generated group. -/
theorem finite_exponentTwoNormalKernels [Group.FG G] (R : Subgroup G) [R.Normal] {s : ℕ}
    (hR : R.index = 2 ^ s) (t : ℕ) :
    Finite {N : Subgroup G // N.Normal ∧ N ≤ R ∧ N.relIndex R = 2 ^ t} := by
  let _ : R.FiniteIndex := ⟨hR ▸ Nat.two_pow_pos s |>.ne'⟩
  let _ := finite_exponentTwoLayerChains (List.replicate t 1) R
  exact Finite.of_injective _ (exponentTwoNormalKernelsEmbedding R hR t).injective

/-- Count normal subgroups of relative index `2 ^ t` under a normal parent of
2-power index, by counting index-two chains which end at those subgroups. -/
theorem card_exponentTwoNormalKernels_le [Group.FG G] {ι : Type*} [Finite ι] (x : ι → G)
    (hx : closure (Set.range x) = ⊤) (R : Subgroup G) [R.Normal]
    (hPhi : R ≤ exponentTwoLayer (⊤ : Subgroup G)) {s : ℕ} (hR : R.index = 2 ^ s)
    (mu : ℕ) (hmu : Module.finrank (ZMod 2) (ExponentTwoLayerSpace R) ≤ mu) (t : ℕ) :
    Nat.card {N : Subgroup G // N.Normal ∧ N ≤ R ∧ N.relIndex R = 2 ^ t} ≤
      4 ^ t * 2 ^ (mu * t + Nat.card ι * (t ^ 2 - t) / 2) := by
  let _ : R.FiniteIndex := ⟨hR ▸ Nat.two_pow_pos s |>.ne'⟩
  let rs := List.replicate t 1
  let f := exponentTwoNormalKernelsEmbedding R hR t
  let _ := finite_exponentTwoLayerChains rs R
  calc
    Nat.card _ ≤ Nat.card (ExponentTwoLayerChains rs R) := Nat.card_le_card_of_injective f f.injective
    _ ≤ 4 ^ rs.length * 2 ^ exponentTwoLayerChainExponent (Nat.card ι) rs mu :=
      card_exponentTwoLayerChains_le x hx rs R hPhi mu hmu
    _ ≤ _ := by
      have he := exponentTwoLayerChainExponent_le (Nat.card ι) rs mu
      have hl : rs.length = t := List.length_replicate
      rw [hl]
      refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ?_)
      simpa [rs] using he

end Erdos1160

/-- info: 'Erdos1160.exists_exponentTwoLayerChain_of_pGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1160.exists_exponentTwoLayerChain_of_pGroup

/-- info: 'Erdos1160.card_exponentTwoNormalKernels_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1160.card_exponentTwoNormalKernels_le

/-- info: 'Erdos1160.finite_exponentTwoNormalKernels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1160.finite_exponentTwoNormalKernels
