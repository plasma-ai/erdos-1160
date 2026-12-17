module

public import Erdos1160.DihedralExactFixedRotationCount
public import Erdos1160.FrattiniOrbitGeneratorLifts
import Erdos1160.RestrictedKernelCount
import Erdos1160.FrattiniImageSylowThree
import all Erdos1160.ElementaryEightPairActions

/-!
# A rank-three bound for dihedral lifts with a cubic rotation

The Frattini quotient has one fixed vector and a two-dimensional moving
space. A fixed lift and one rotation-orbit seed determine an inverter.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup

namespace Erdos1160

private theorem rank_three_rotation_basis_write :
    ∀ z : CoordGroup, ∃ i j k : Fin 2,
      z = (Multiplicative.ofAdd (basisVector 0) : CoordGroup) ^ i.val *
        (Multiplicative.ofAdd (basisVector 1) : CoordGroup) ^ j.val *
        (Multiplicative.ofAdd (basisVector 2) : CoordGroup) ^ k.val := by
  decide +kernel

private theorem fixedRotation_basis_zero :
    fixedRotation (Multiplicative.ofAdd (basisVector 0)) = Multiplicative.ofAdd (basisVector 1) := by
  apply Multiplicative.toAdd.injective
  change applyColumns rotationColumns (basisVector 0) = basisVector 1
  decide +kernel

private theorem fixedRotation_basis_two :
    fixedRotation (Multiplicative.ofAdd (basisVector 2)) = Multiplicative.ofAdd (basisVector 2) := by
  apply Multiplicative.toAdd.injective
  change applyColumns rotationColumns (basisVector 2) = basisVector 2
  decide +kernel

private theorem frattiniQuotientMulAut_ne_one_of_order_three {N : Type*} [Group N] [Finite N]
    (hp : IsPGroup 2 N) (a : MulAut N) (ha : orderOf a = 3) :
    frattiniQuotientMulAut N a ≠ 1 := by
  intro h
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let f := frattiniQuotientMulAut N
  let x : f.ker := ⟨a, MonoidHom.mem_ker.mpr h⟩
  have hx : x ^ 3 = 1 := Subtype.ext (ha ▸ pow_orderOf_eq_one a)
  have hp' := isPGroup_ker_frattiniQuotientMulAut N hp
  have hx1 : x = 1 := (hp'.powEquiv (by decide : Nat.Coprime 2 3)).injective
    (by simpa only [IsPGroup.powEquiv_apply, one_pow] using hx)
  have ha1 : a = 1 := congrArg Subtype.val hx1
  simp [ha1] at ha

private theorem exists_rank_three_fixed_and_orbit_lifts {N : Type*} [Group N] [Finite N]
    (hp : IsPGroup 2 N) (hr : Group.rank N = 3) (a : MulAut N) (ha : orderOf a = 3) :
    ∃ (f u : Unit → N), (∀ i, a (f i) = f i) ∧
      closure (Set.range f ∪ Set.range (fun i : Fin 2 × Unit => (a ^ i.1.val) (u i.2))) = ⊤ := by
  let Q := N ⧸ frattini N
  let q := frattiniQuotientMulAut N
  obtain ⟨e₀⟩ := frattini_binary_coordinates hp
  let e : Q ≃* CoordGroup := by
    have e₁ : Q ≃* Multiplicative (Fin 3 → ZMod 2) := by
      change (N ⧸ frattini N) ≃* Multiplicative (Fin 3 → ZMod 2)
      rw [← hr]
      exact e₀
    exact e₁.trans tupleCoordinates.toMultiplicative
  let α := (MulAut.congr e) (q a)
  have ha3 : a ^ 3 = 1 := ha ▸ pow_orderOf_eq_one a
  have hα3 : α ^ 3 = 1 := by
    change ((MulAut.congr e) (q a)) ^ 3 = 1
    rw [← map_pow, ← map_pow, ha3, map_one, map_one]
  have hα : α ≠ 1 := by
    intro h
    apply frattiniQuotientMulAut_ne_one_of_order_three hp a ha
    apply (MulAut.congr e).injective
    rw [map_one]
    exact h
  obtain ⟨d, hd⟩ := (normalize_rotation α hα3).resolve_left hα
  let m := e.trans d
  have hm (x : Q) : m (q a x) = fixedRotation (m x) := by
    have h := DFunLike.congr_fun hd (d (e x))
    simpa only [α, m, MulEquiv.trans_apply, MulAut.conj_apply, MulAut.mul_apply,
      MulAut.inv_apply, d.symm_apply_apply, MulAut.congr_apply, e.symm_apply_apply] using h
  let v (_ : Unit) := m.symm (Multiplicative.ofAdd (basisVector 2))
  let w (_ : Unit) := m.symm (Multiplicative.ofAdd (basisVector 0))
  have hv (i : Unit) : q a (v i) = v i := by
    apply m.injective
    rw [hm, show m (v i) = Multiplicative.ofAdd (basisVector 2) from m.apply_symm_apply _,
      fixedRotation_basis_two]
  let G := closure (Set.range v ∪ Set.range (fun i : Fin 2 × Unit => (q a ^ i.1.val) (w i.2)))
  have hG : G = ⊤ := by
    apply (Subgroup.map_injective (f := m.toMonoidHom) m.injective)
    rw [Subgroup.map_top_of_surjective _ m.surjective]
    apply top_unique
    intro x _
    obtain ⟨i, j, k, h⟩ := rank_three_rotation_basis_write x
    rw [h]
    have h0 : Multiplicative.ofAdd (basisVector 0) ∈ G.map m.toMonoidHom := by
      refine ⟨w (), subset_closure (Or.inr ?_), m.apply_symm_apply _⟩
      exact ⟨(0, ()), by simp⟩
    have h1 : Multiplicative.ofAdd (basisVector 1) ∈ G.map m.toMonoidHom := by
      refine ⟨q a (w ()), subset_closure (Or.inr ?_), ?_⟩
      · exact ⟨(1, ()), by simp⟩
      · change m (q a (w ())) = Multiplicative.ofAdd (basisVector 1)
        rw [hm, show m (w ()) = Multiplicative.ofAdd (basisVector 0) from m.apply_symm_apply _,
          fixedRotation_basis_zero]
    have h2 : Multiplicative.ofAdd (basisVector 2) ∈ G.map m.toMonoidHom :=
      ⟨v (), subset_closure (Or.inl ⟨(), rfl⟩), m.apply_symm_apply _⟩
    exact mul_mem (mul_mem (pow_mem h0 _) (pow_mem h1 _)) (pow_mem h2 _)
  obtain ⟨f, u, _, hf, _, hfu⟩ := exists_frattini_orbit_generating_lifts hp a ha 2 v w hv hG
  exact ⟨f, u, hf, hfu⟩

/-- Each automorphism inverting a cubic rotation is determined by one
arbitrary image and one image in the fixed subgroup, at generator rank three. -/
theorem card_rank_three_cubic_inverters_le {N : Type*} [Group N] [Finite N]
    (hp : IsPGroup 2 N) (hr : Group.rank N = 3) (a : MulAut N) (ha : orderOf a = 3) :
    Nat.card {b : MulAut N // b * a = a⁻¹ * b} ≤ Nat.card N * Nat.card {x : N // a x = x} := by
  obtain ⟨f, u, hf, hgen⟩ := exists_rank_three_fixed_and_orbit_lifts hp hr a ha
  have hact (b : {b : MulAut N // b * a = a⁻¹ * b}) (x : N) :
      b.val (a x) = a⁻¹ (b.val x) := DFunLike.congr_fun b.property x
  let enc (b : {b : MulAut N // b * a = a⁻¹ * b}) : N × {x : N // a x = x} :=
    ⟨b.val (u ()), b.val (f ()), by
      have h := hact b (f ())
      rw [hf] at h
      have h' := congrArg a h
      simpa only [MulAut.inv_apply, MulEquiv.apply_symm_apply] using h'⟩
  have hinj : Function.Injective enc := by
    intro b c h
    have hu : b.val (u ()) = c.val (u ()) := congrArg Prod.fst h
    have hf' : b.val (f ()) = c.val (f ()) := congrArg (fun p => p.2.val) h
    apply Subtype.ext
    have hbc : b.val.toMonoidHom = c.val.toMonoidHom := by
      apply MonoidHom.eq_of_eqOn_dense hgen
      rintro _ (⟨⟨⟩, rfl⟩ | ⟨⟨j, ⟨⟩⟩, rfl⟩)
      · exact hf'
      · fin_cases j
        · exact hu
        · change b.val (a (u ())) = c.val (a (u ()))
          rw [hact, hact, hu]
    exact MulEquiv.toMonoidHom_injective hbc
  exact (Nat.card_le_card_of_injective enc hinj).trans_eq (Nat.card_prod _ _)

/-- The rank-three dihedral branch uses at most 256 times the square of the
rotation fixed count per kernel class. -/
theorem order1536_dihedral_rank_three_exact_fixed_le_of_kernel_bound
    (A F : ℕ) (hF : F < 256) (hA : gWith (fun N => Group.rank N = 3) 256 ≤ A) :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ Group.rank N = 3 ∧
      HasExactFixedDihedralRotation N F E) 1536 ≤ A * (256 * F * F) := by
  have h := gWith_by_restricted_kernel_le (fun N => Group.rank N = 3)
    (fun N E => HasExactFixedDihedralRotation N F E) 256 1536 (256 * F * F)
    (fun N N' E e hP => hasExactFixedDihedralRotation_changeKernel N N' E (F := F) e hP)
    (fun N hN hr => by
      let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      let P : Sylow 3 (frattiniQuotientMulAut N).range := Classical.choice inferInstance
      have hN' : Nat.card N = 2 ^ 8 := hN
      have hp := IsPGroup.of_card hN'
      have hdiv := card_sylow_three_frattini_image_dvd_gl_three_part hp P
      rw [hr, show (Higman.glCard 3).factorization 3 = 1 by decide +kernel] at hdiv
      have hcard : Nat.card P ≤ 3 := Nat.le_of_dvd (by decide) hdiv
      have hP : (Nat.card P - 1) / 2 ≤ 1 := by omega
      have h := gWith_exactFixed_dihedral_rotation_le N (n := 8) (B := 256 * F)
        hN' hF P hP (fun a ha hfix => by
          have hi := Nat.card_le_card_of_injective
            (fun b : {b : MulAut N // (frattiniQuotientMulAut N b) ^ 2 = 1 ∧ b * a = a⁻¹ * b} =>
              (⟨b.val, b.property.2⟩ : {b : MulAut N // b * a = a⁻¹ * b}))
            (fun _ _ e => Subtype.ext
              (congrArg (fun b : {b : MulAut N // b * a = a⁻¹ * b} => b.val) e))
          exact hi.trans ((card_rank_three_cubic_inverters_le hp hr a ha).trans_eq (by rw [hN, hfix])))
      simpa only [hN, one_mul] using h)
  exact h.trans (Nat.mul_le_mul_right _ hA)

end Erdos1160

/-- info: 'Erdos1160.card_rank_three_cubic_inverters_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_rank_three_cubic_inverters_le

/-- info: 'Erdos1160.order1536_dihedral_rank_three_exact_fixed_le_of_kernel_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1536_dihedral_rank_three_exact_fixed_le_of_kernel_bound
