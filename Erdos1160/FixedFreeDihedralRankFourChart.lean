module

public import Erdos1160.FixedFreeRotationKernelAction
public import Erdos1160.PrimeTriangularMarkedEquiv
public import Erdos1160.FixedFreeDihedralActions

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Recognizing rank-four fixed-free dihedral charts

Two marked lift orbits generate the elementary Frattini quotient. The two
seed squares and two cross commutators determine all relators, and
reflection defects are needed only at the seeds.
-/

@[expose] public section

open GroupExtension Subgroup
open scoped commutatorElement

namespace Erdos1160

/-- Interleave the seeds of two rotation orbits with their first images. -/
def rankFourRotationLifts {G : Type*} [Group G] (r : MulAut G) (x : Fin 2 → G) :
    Fin 4 → G := fun i =>
  match i.val with
  | 0 => x 0
  | 1 => r (x 0)
  | 2 => x 1
  | _ => r (x 1)

variable {N K L Q : Type*} [Group N] [Group K] [Group L] [Group Q]

private theorem dihedralRotation_cube {G : Type*} [Group G]
    (ψ : DihedralGroup 3 →* MulAut G) : ψ (.r 1) ^ 3 = 1 := by
  rw [← map_pow, show DihedralGroup.r (1 : ZMod 3) ^ 3 = 1 by decide, map_one]

private theorem dihedralReflection_rotation {G : Type*} [Group G]
    (ψ : DihedralGroup 3 →* MulAut G) (x : G) :
    ψ (.sr 0) (ψ (.r 1) x) = ψ (.r 1) (ψ (.r 1) (ψ (.sr 0) x)) := by
  have h := congrArg ψ (show DihedralGroup.sr (0 : ZMod 3) * DihedralGroup.r 1 =
    DihedralGroup.r 1 * (DihedralGroup.r 1 * DihedralGroup.sr 0) by decide)
  simp only [map_mul] at h
  exact DFunLike.congr_fun h x

private theorem paired_lift_conjugate_mem (S : GroupExtension N K Q) (T : GroupExtension N L Q)
    {x : K} {y : L} (he : S.conjAct x = T.conjAct y) {v : K × L}
    (hv : v ∈ (S.inl.prod T.inl).range) : (x, y) * v * (x, y)⁻¹ ∈ (S.inl.prod T.inl).range := by
  obtain ⟨n, rfl⟩ := hv
  refine ⟨S.conjAct x n, Prod.ext ?_ ?_⟩
  · exact S.inl_conjAct_comm
  · rw [he]
    exact T.inl_conjAct_comm

private theorem paired_range_rotation_mem (S : GroupExtension N K Q) (T : GroupExtension N L Q)
    (r : MulAut K) (s : MulAut L) (a : MulAut N)
    (hS : ∀ n, r (S.inl n) = S.inl (a n)) (hT : ∀ n, s (T.inl n) = T.inl (a n))
    {v : K × L} (hv : v ∈ (S.inl.prod T.inl).range) :
    r.prodCongr s v ∈ (S.inl.prod T.inl).range := by
  obtain ⟨n, rfl⟩ := hv
  exact ⟨a n, Prod.ext (hS n).symm (hT n).symm⟩

private theorem paired_conjAct_rotation_eq (S : GroupExtension N K Q) (T : GroupExtension N L Q)
    (r : MulAut K) (s : MulAut L) (a : MulAut N)
    (hS : ∀ n, r (S.inl n) = S.inl (a n)) (hT : ∀ n, s (T.inl n) = T.inl (a n))
    {x : K} {y : L} (he : S.conjAct x = T.conjAct y) :
    S.conjAct (r x) = T.conjAct (s y) := by
  ext n
  obtain ⟨n, rfl⟩ := a.surjective n
  have h₁ : S.conjAct (r x) (a n) = a (S.conjAct x n) := by
    apply S.inl_injective
    have hm := congrArg r (S.inl_conjAct_comm (e := x) (n := n))
    rw [hS, map_mul, map_mul, map_inv, hS] at hm
    rw [S.inl_conjAct_comm, hm]
  have h₂ : T.conjAct (s y) (a n) = a (T.conjAct y n) := by
    apply T.inl_injective
    have hm := congrArg s (T.inl_conjAct_comm (e := y) (n := n))
    rw [hT, map_mul, map_mul, map_inv, hT] at hm
    rw [T.inl_conjAct_comm, hm]
  rw [h₁, h₂, he]

private theorem commutator_mem_of_inverse_product
    {G : Type*} [Group G] (D : Subgroup G) (b c d : G)
    (hcn : ∀ ⦃v⦄, v ∈ D → c * v * c⁻¹ ∈ D)
    (hdn : ∀ ⦃v⦄, v ∈ D → d * v * d⁻¹ ∈ D)
    (hbd : ⁅b, d⁆ ∈ D) (hbcdi : ⁅b, (c * d)⁻¹⁆ ∈ D) : ⁅b, c⁆ ∈ D := by
  have hv : (c * d) * ⁅b, (c * d)⁻¹⁆⁻¹ * (c * d)⁻¹ ∈ D := by
    have h := hcn (hdn (D.inv_mem hbcdi))
    simpa only [mul_assoc, mul_inv_rev] using h
  have hbcd : ⁅b, c * d⁆ ∈ D := by
    have he := commutatorElement_inv_right b ((c * d)⁻¹)
    rw [inv_inv, ← commutatorElement_inv b ((c * d)⁻¹)] at he
    rw [he]
    exact hv
  have he : ⁅b, c⁆ = ⁅b, c * d⁆ * (c * ⁅b, d⁆ * c⁻¹)⁻¹ := by
    rw [commutatorElement_mul_right_eq_mul_conj]
    group
  rw [he]
  exact D.mul_mem hbcd (D.inv_mem (hcn hbd))

private theorem mulEquiv_intertwining_dihedral
    (e : K ≃* L) (ψ : DihedralGroup 3 →* MulAut K) (χ : DihedralGroup 3 →* MulAut L)
    (hr : ∀ x, e (ψ (.r 1) x) = χ (.r 1) (e x))
    (ht : ∀ x, e (ψ (.sr 0) x) = χ (.sr 0) (e x)) :
    Nonempty (K ⋊[ψ] DihedralGroup 3 ≃* L ⋊[χ] DihedralGroup 3) := by
  have hrotpow (n : ℕ) (x : K) : e (ψ (DihedralGroup.r (1 : ZMod 3) ^ n) x) =
      χ (DihedralGroup.r (1 : ZMod 3) ^ n) (e x) := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      simp only [pow_succ', map_mul, MulAut.mul_apply]
      rw [hr, ih]
  refine ⟨SemidirectProduct.congr e (MulEquiv.refl _) (fun q => ?_)⟩
  ext x
  change e (ψ q x) = χ q (e x)
  cases q with
  | r i =>
    have hi : (DihedralGroup.r (1 : ZMod 3)) ^ i.val = .r i := by
      rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]
    rw [← hi, hrotpow]
  | sr i =>
    have hi : DihedralGroup.sr (0 : ZMod 3) * (DihedralGroup.r (1 : ZMod 3)) ^ i.val = .sr i := by
      rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val, DihedralGroup.sr_mul_r, zero_add]
    rw [← hi]
    simp only [map_mul, MulAut.mul_apply, ht, hrotpow]

set_option maxHeartbeats 650000 in
/-- Equal seed data give isomorphic rank-four split extensions. The two
commutators recorded are the seed pair and the first seed with the rotation
of the second seed. -/
theorem rankFourFixedFreeDihedralEquiv_of_seed_data [Finite N] [Finite K] [Finite L]
    (S : GroupExtension N K Q) (T : GroupExtension N L Q)
    (ψ : DihedralGroup 3 →* MulAut K) (χ : DihedralGroup 3 →* MulAut L)
    (hf : ∀ k, ψ (.r 1) k = k → k = 1) (hg : ∀ k, χ (.r 1) k = k → k = 1)
    (a : MulAut N) (b : N → N)
    (hrS : ∀ n, ψ (.r 1) (S.inl n) = S.inl (a n))
    (hrT : ∀ n, χ (.r 1) (T.inl n) = T.inl (a n))
    (htS : ∀ n, ψ (.sr 0) (S.inl n) = S.inl (b n))
    (htT : ∀ n, χ (.sr 0) (T.inl n) = T.inl (b n))
    (q : Fin 4 → Q) (hQ : Nat.card Q = 16) (hq : closure (Set.range q) = ⊤)
    (x : Fin 2 → K) (y : Fin 2 → L)
    (hx : ∀ i, S.rightHom (rankFourRotationLifts (ψ (.r 1)) x i) = q i)
    (hy : ∀ i, T.rightHom (rankFourRotationLifts (χ (.r 1)) y i) = q i)
    (ha : ∀ i, S.conjAct (x i) = T.conjAct (y i))
    (hsq : ∀ i, ((x i, y i) : K × L) ^ 2 ∈ (S.inl.prod T.inl).range)
    (hcross₀ : ⁅((x 0, y 0) : K × L), (x 1, y 1)⁆ ∈ (S.inl.prod T.inl).range)
    (hcross₁ : ⁅((x 0, y 0) : K × L), (ψ (.r 1) (x 1), χ (.r 1) (y 1))⁆ ∈
      (S.inl.prod T.inl).range)
    (ht : ∀ i, ((ψ (.sr 0) (x i), χ (.sr 0) (y i)) : K × L) * (x i, y i)⁻¹ ∈
      (S.inl.prod T.inl).range) :
    Nonempty (K ⋊[ψ] DihedralGroup 3 ≃* L ⋊[χ] DihedralGroup 3) := by
  classical
  let r := ψ (.r 1)
  let s := χ (.r 1)
  let u := rankFourRotationLifts r x
  let v := rankFourRotationLifts s y
  let z (i : Fin 4) : K × L := (u i, v i)
  let D := (S.inl.prod T.inl).range
  have hfx (k : K) : r (r k) = (k * r k)⁻¹ := eq_inv_of_mul_eq_one_right
    (mul_apply_mul_apply_apply_eq_one_of_fixed_free_cube r (dihedralRotation_cube ψ) hf k)
  have hgy (k : L) : s (s k) = (k * s k)⁻¹ := eq_inv_of_mul_eq_one_right
    (mul_apply_mul_apply_apply_eq_one_of_fixed_free_cube s (dihedralRotation_cube χ) hg k)
  have hact (i : Fin 4) : S.conjAct (u i) = T.conjAct (v i) := by
    fin_cases i
    · exact ha 0
    · exact paired_conjAct_rotation_eq S T r s a hrS hrT (ha 0)
    · exact ha 1
    · exact paired_conjAct_rotation_eq S T r s a hrS hrT (ha 1)
  have hDrot {w : K × L} (hw : w ∈ D) : r.prodCongr s w ∈ D :=
    paired_range_rotation_mem S T r s a hrS hrT hw
  have hDsq (i : Fin 4) : z i ^ 2 ∈ D := by
    fin_cases i
    · exact hsq 0
    · change ((r (x 0), s (y 0)) : K × L) ^ 2 ∈ D
      have h := hDrot (hsq 0)
      rw [map_pow] at h
      exact h
    · exact hsq 1
    · change ((r (x 1), s (y 1)) : K × L) ^ 2 ∈ D
      have h := hDrot (hsq 1)
      rw [map_pow] at h
      exact h
  have hDrotComm₁ : ⁅z 1, z 3⁆ ∈ D := by
    have he := hDrot hcross₀
    rwa [map_commutatorElement] at he
  have hDrotComm₂ : ⁅z 1, (z 2 * z 3)⁻¹⁆ ∈ D := by
    have he := hDrot hcross₁
    rw [map_commutatorElement] at he
    change ⁅z 1, (r (r (x 1)), s (s (y 1)))⁆ ∈ D at he
    rwa [hfx, hgy] at he
  have hmiddle : ⁅z 1, z 2⁆ ∈ D :=
    commutator_mem_of_inverse_product D (z 1) (z 2) (z 3)
      (fun _ hw => paired_lift_conjugate_mem S T (hact 2) hw)
      (fun _ hw => paired_lift_conjugate_mem S T (hact 3) hw) hDrotComm₁ hDrotComm₂
  have hpair₀ : ⁅z 0, z 1⁆ = 1 :=
    commutatorElement_eq_one_iff_commute.mpr (Prod.ext
      (commute_apply_of_fixed_free_cube r (dihedralRotation_cube ψ) hf (x 0)).eq
      (commute_apply_of_fixed_free_cube s (dihedralRotation_cube χ) hg (y 0)).eq)
  have hpair₁ : ⁅z 2, z 3⁆ = 1 :=
    commutatorElement_eq_one_iff_commute.mpr (Prod.ext
      (commute_apply_of_fixed_free_cube r (dihedralRotation_cube ψ) hf (x 1)).eq
      (commute_apply_of_fixed_free_cube s (dihedralRotation_cube χ) hg (y 1)).eq)
  have hpairMem₀ : ⁅z 0, z 1⁆ ∈ D := hpair₀.symm ▸ D.one_mem
  have hpairMem₁ : ⁅z 2, z 3⁆ ∈ D := hpair₁.symm ▸ D.one_mem
  have hcomm (i j : Fin 4) (hij : j < i) : ⁅z i, z j⁆ ∈ D := by
    have he : ⁅z j, z i⁆ ∈ D := by
      fin_cases i <;> fin_cases j <;> simp [Fin.lt_def] at hij <;>
        first
        | exact hcross₀
        | exact hcross₁
        | exact hDrotComm₁
        | exact hmiddle
        | exact hpairMem₀
        | exact hpairMem₁
    rw [← commutatorElement_inv (z j) (z i)]
    exact D.inv_mem he
  obtain ⟨e, heinl, helift⟩ := PrimePresentation.mulEquiv_preserving_lifts_of_triangular_pair
    (p := 2) (by decide) hQ S T q hq u v hx hy hact
    (fun i => (le_sup_left : D ≤ D ⊔ PrimePresentation.generatorPrefix z i.val) (hDsq i))
    (fun i j h => (le_sup_left : D ≤ D ⊔ PrimePresentation.generatorPrefix z i.val) (hcomm i j h))
  have heX (i : Fin 2) : e (x i) = y i := by
    fin_cases i
    · exact helift 0
    · exact helift 2
  have heR (i : Fin 2) : e (r (x i)) = s (y i) := by
    fin_cases i
    · exact helift 1
    · exact helift 3
  have hgen : closure (Set.range S.inl ∪ Set.range u) = ⊤ := by
    rw [closure_union, show Set.range S.inl = (S.inl.range : Set K) from rfl, closure_eq]
    rw [S.range_inl_eq_ker_rightHom, sup_comm, ← Subgroup.comap_map_eq, MonoidHom.map_closure,
      ← Set.range_comp, show S.rightHom ∘ u = q from funext hx, hq, Subgroup.comap_top]
  have heRot : ∀ k, e (r k) = s (e k) := by
    have hm : e.toMonoidHom.comp r.toMonoidHom = s.toMonoidHom.comp e.toMonoidHom := by
      apply MonoidHom.eq_of_eqOn_dense hgen
      rintro _ (⟨n, rfl⟩ | ⟨i, rfl⟩)
      · change e (r (S.inl n)) = s (e (S.inl n))
        rw [hrS, heinl, heinl, hrT]
      · change e (r (u i)) = s (e (u i))
        fin_cases i
        · exact (heR 0).trans (congrArg s (heX 0)).symm
        · change e (r (r (x 0))) = s (e (r (x 0)))
          rw [heR, hfx, hgy, map_inv, map_mul, heX, heR]
        · exact (heR 1).trans (congrArg s (heX 1)).symm
        · change e (r (r (x 1))) = s (e (r (x 1)))
          rw [heR, hfx, hgy, map_inv, map_mul, heX, heR]
    exact fun k => DFunLike.congr_fun hm k
  have heTX (i : Fin 2) : e (ψ (.sr 0) (x i)) = χ (.sr 0) (y i) := by
    obtain ⟨n, hn⟩ := ht i
    have hn₁ : S.inl n = ψ (.sr 0) (x i) * (x i)⁻¹ := congrArg Prod.fst hn
    have hn₂ : T.inl n = χ (.sr 0) (y i) * (y i)⁻¹ := congrArg Prod.snd hn
    have hx' : ψ (.sr 0) (x i) = S.inl n * x i := by rw [hn₁, inv_mul_cancel_right]
    have hy' : χ (.sr 0) (y i) = T.inl n * y i := by rw [hn₂, inv_mul_cancel_right]
    rw [hx', hy', map_mul, heinl, heX]
  have heT : ∀ k, e (ψ (.sr 0) k) = χ (.sr 0) (e k) := by
    have hm : e.toMonoidHom.comp (ψ (.sr 0)).toMonoidHom =
        (χ (.sr 0)).toMonoidHom.comp e.toMonoidHom := by
      apply MonoidHom.eq_of_eqOn_dense hgen
      rintro _ (⟨n, rfl⟩ | ⟨i, rfl⟩)
      · change e (ψ (.sr 0) (S.inl n)) = χ (.sr 0) (e (S.inl n))
        rw [htS, heinl, heinl, htT]
      · change e (ψ (.sr 0) (u i)) = χ (.sr 0) (e (u i))
        fin_cases i
        · exact (heTX 0).trans (congrArg (χ (.sr 0)) (heX 0)).symm
        · change e (ψ (.sr 0) (ψ (.r 1) (x 0))) = χ (.sr 0) (e (r (x 0)))
          rw [dihedralReflection_rotation, heRot, heRot, heTX, heR, dihedralReflection_rotation]
        · exact (heTX 1).trans (congrArg (χ (.sr 0)) (heX 1)).symm
        · change e (ψ (.sr 0) (ψ (.r 1) (x 1))) = χ (.sr 0) (e (r (x 1)))
          rw [dihedralReflection_rotation, heRot, heRot, heTX, heR, dihedralReflection_rotation]
    exact fun k => DFunLike.congr_fun hm k
  exact mulEquiv_intertwining_dihedral e ψ χ heRot heT

end Erdos1160

/-- info: 'Erdos1160.rankFourFixedFreeDihedralEquiv_of_seed_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rankFourFixedFreeDihedralEquiv_of_seed_data
