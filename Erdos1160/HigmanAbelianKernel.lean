module

public import Erdos1160.HigmanWordMul
public import Erdos1160.HigmanBinaryOmega
public import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

set_option autoImplicit false

open Finset

namespace Erdos1160.Higman

variable {k : ℕ}

/-- A diagonal Higman coefficient family records the squares of the chosen lifts. -/
def abelianKernelCoeff (s : Fin k → ZMod 2) (p : Idx k) : Fin 1 → ZMod 2 :=
  fun _ => if p.val.1 = p.val.2 then s p.val.1 else 0

/-- The carry comes exactly from the coordinates in which both words have a bit. -/
theorem abelianKernelBeta (s v w : Fin k → ZMod 2) (j : Fin 1) :
    beta (abelianKernelCoeff s) v w j = ∑ i, s i * v i * w i := by
  classical
  let diag : Fin k ↪ Idx k :=
    ⟨fun i => ⟨(i, i), le_rfl⟩, fun _ _ h => congrArg (fun p : Idx k => p.val.1) h⟩
  let f (p : Idx k) := v p.val.1 * w p.val.2 * abelianKernelCoeff s p j
  change ∑ p, f p = _
  calc
    _ = ∑ p ∈ univ.map diag, f p := by
      symm
      apply sum_subset (subset_univ _)
      intro p _ hp
      have hne : p.val.1 ≠ p.val.2 := by
        intro h
        apply hp
        exact mem_map.mpr ⟨p.val.1, mem_univ _, Subtype.ext (Prod.ext rfl h)⟩
      simp [f, abelianKernelCoeff, hne]
    _ = _ := by
      rw [sum_map]
      apply sum_congr rfl
      intro i _
      change v i * w i * (if i = i then s i else 0) = _
      rw [ite_eq_left rfl, mul_comm (v i * w i), ← mul_assoc]

/-- The canonical kernel with binary square parameters `s`. -/
abbrev AbelianKernel (s : Fin k → ZMod 2) := HG (abelianKernelCoeff s)

instance (s : Fin k → ZMod 2) : CommGroup (AbelianKernel s) where
  __ := (inferInstance : Group (HG (abelianKernelCoeff s)))
  mul_comm x y := by
    apply HG.ext
    · exact add_comm _ _
    · rw [mul_w, mul_w, add_comm x.w y.w]
      congr 1
      funext j
      rw [abelianKernelBeta, abelianKernelBeta]
      exact sum_congr rfl fun i _ => by rw [mul_assoc, mul_assoc, mul_comm (x.v i)]

/-- The ordered first coordinates and the single final bit. -/
def abelianKernelEquivProd (s : Fin k → ZMod 2) :
    AbelianKernel s ≃ (Fin k → ZMod 2) × ZMod 2 where
  toFun x := (x.v, x.w 0)
  invFun p := ⟨p.1, fun _ => p.2⟩
  left_inv x := by
    apply HG.ext
    · rfl
    · change (fun _ : Fin 1 => x.w 0) = x.w
      funext j
      rw [Subsingleton.elim j 0]
  right_inv _ := rfl

/-- Coordinate multiplication on the canonical abelian kernel. -/
theorem abelianKernelEquivProd_mul (s : Fin k → ZMod 2) (x y : AbelianKernel s) :
    abelianKernelEquivProd s (x * y) =
      (x.v + y.v, x.w 0 + y.w 0 + ∑ i, s i * x.v i * y.v i) := by
  apply Prod.ext
  · rfl
  · exact congrArg (fun a => x.w 0 + y.w 0 + a) (abelianKernelBeta s x.v y.v 0)

theorem card_abelianKernel (s : Fin k → ZMod 2) :
    Nat.card (AbelianKernel s) = 2 ^ (k + 1) := card_HG (abelianKernelCoeff s)

/-- First-coordinate projection of the canonical kernel. -/
def abelianKernelFirst (s : Fin k → ZMod 2) :
    Additive (AbelianKernel s) →+ (Fin k → ZMod 2) where
  toFun x := (Additive.toMul x).v
  map_zero' := rfl
  map_add' _ _ := rfl

theorem abelianKernelFirst_surjective (s : Fin k → ZMod 2) :
    Function.Surjective (abelianKernelFirst s) :=
  fun w => ⟨Additive.ofMul ⟨w, 0⟩, rfl⟩

/-- The element represented by the final bit. -/
def abelianKernelZ (s : Fin k → ZMod 2) : AbelianKernel s := ⟨0, 1⟩

@[simp]
theorem abelianKernelFirst_z (s : Fin k → ZMod 2) :
    abelianKernelFirst s (Additive.ofMul (abelianKernelZ s)) = 0 := rfl

@[simp]
theorem abelianKernelZ_sq (s : Fin k → ZMod 2) : abelianKernelZ s ^ 2 = 1 := by
  rw [pow_two]
  apply HG.ext
  · simp [abelianKernelZ, mul_v, one_def]
  · rw [mul_w, one_def]
    funext j
    change (1 : ZMod 2) + 1 + beta (abelianKernelCoeff s) 0 0 j = 0
    simp only [beta_zero_left, Pi.zero_apply, CharTwo.add_self_eq_zero]

@[simp]
theorem abelianKernelZ_ne_one (s : Fin k → ZMod 2) : abelianKernelZ s ≠ 1 := by
  intro h
  have hw : (1 : ZMod 2) = 0 := congrArg (fun x : AbelianKernel s => x.w 0) h
  exact one_ne_zero hw

/-- The final-bit element belongs to the subgroup killed by two. -/
def abelianKernelOmegaZ (s : Fin k → ZMod 2) : binaryOmega (Additive (AbelianKernel s)) :=
  ⟨Additive.ofMul (abelianKernelZ s), mem_binaryOmega.mpr (abelianKernelZ_sq s)⟩

theorem abelianKernelOmegaZ_ne_zero (s : Fin k → ZMod 2) : abelianKernelOmegaZ s ≠ 0 :=
  fun h => abelianKernelZ_ne_one s (congrArg (fun x => Additive.toMul x.val) h)

/-- A binary functional on the elements killed by two, fixed for each square profile. -/
noncomputable def abelianKernelLambda (s : Fin k → ZMod 2) :
    binaryOmega (Additive (AbelianKernel s)) →+ ZMod 2 :=
  (exists_binaryOmega_addHom_eval_eq_one (abelianKernelOmegaZ_ne_zero s)).choose

@[simp]
theorem abelianKernelLambda_z (s : Fin k → ZMod 2) :
    abelianKernelLambda s (abelianKernelOmegaZ s) = 1 :=
  (exists_binaryOmega_addHom_eval_eq_one (abelianKernelOmegaZ_ne_zero s)).choose_spec

/-- An additive equivalence restricts to the subgroups killed by two. -/
def binaryOmegaCongr {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) :
    binaryOmega A ≃+ binaryOmega B where
  toFun x := ⟨e x.val, mem_binaryOmega.mpr (by rw [← map_nsmul, mem_binaryOmega.mp x.property, map_zero])⟩
  invFun y := ⟨e.symm y.val, mem_binaryOmega.mpr
    (by rw [← map_nsmul, mem_binaryOmega.mp y.property, map_zero])⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (e.map_add x.val y.val)

@[simp]
theorem binaryOmegaCongr_apply {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (x : binaryOmega A) : (binaryOmegaCongr e x).val = e x.val := rfl

variable {G : Type*} [Group G]

/-- Embed the final bit by taking the corresponding binary power of `z`. -/
def abelianKernelBitHom (z : G) (hz : z ^ 2 = 1) :
    Multiplicative (Fin 1 → ZMod 2) →* G where
  toFun w := z ^ ((Multiplicative.toAdd w) 0).val
  map_one' := by
    change z ^ (0 : ℕ) = 1
    rw [pow_zero]
  map_mul' a b := by
    let u := (Multiplicative.toAdd a) 0
    let v := (Multiplicative.toAdd b) 0
    change z ^ (u + v).val = z ^ u.val * z ^ v.val
    rw [bit_pow_mul_bit_pow, hz, one_pow, mul_one]

/-- The lift word with its final bit defines the coordinate isomorphism when
it is a bijection and the commuting lifts have the specified squares. -/
noncomputable def abelianKernelMulEquiv (s : Fin k → ZMod 2) (a : Fin k → G)
    (z : G) (hz : z ^ 2 = 1) (hcentral : ∀ x : G, Commute z x)
    (hcomm : ∀ i j, Commute (a i) (a j)) (hsq : ∀ i, a i ^ 2 = z ^ (s i).val)
    (hb : Function.Bijective (fun p : (Fin k → ZMod 2) × ZMod 2 => bitWord a p.1 * z ^ p.2.val)) :
    AbelianKernel s ≃* G := by
  let ι := abelianKernelBitHom z hz
  let C (w : Fin 1 → ZMod 2) := ι (Multiplicative.ofAdd w)
  have hC (w : Fin 1 → ZMod 2) (x : G) : Commute (C w) x :=
    (hcentral x).pow_left _
  have hdiag (i : Fin k) : a i ^ 2 = C (abelianKernelCoeff s ⟨(i, i), le_rfl⟩) := by
    simpa [C, ι, abelianKernelBitHom, abelianKernelCoeff] using hsq i
  have hswap (p : Idx k) (hp : p.val.1 < p.val.2) :
      a p.val.1 * a p.val.2 = a p.val.2 * a p.val.1 * C (abelianKernelCoeff s p) := by
    rw [show abelianKernelCoeff s p = 0 by funext j; simp [abelianKernelCoeff, hp.ne]]
    change a p.val.1 * a p.val.2 = a p.val.2 * a p.val.1 * ι 1
    rw [map_one, mul_one]
    exact (hcomm p.val.1 p.val.2).eq
  let F : AbelianKernel s →* G :=
    { toFun := fun x => bitWord a x.v * C x.w
      map_one' := by simp [one_def, C]
      map_mul' := fun x y => by
        let q := beta (abelianKernelCoeff s) x.v y.v
        have hword := bitWord_mul_of_coefficients ι hC a (abelianKernelCoeff s) hdiag hswap x.v y.v
        have hCadd (u v : Fin 1 → ZMod 2) : C (u + v) = C u * C v := map_mul ι _ _
        change bitWord a (x.v + y.v) * C (x.w + y.w + q) =
          (bitWord a x.v * C x.w) * (bitWord a y.v * C y.w)
        calc
          _ = bitWord a (x.v + y.v) * (C q * (C x.w * C y.w)) := by
            rw [add_comm (x.w + y.w), hCadd, hCadd x.w]
          _ = (bitWord a x.v * bitWord a y.v) * (C x.w * C y.w) := by
            rw [← mul_assoc]
            change (bitWord a (x.v + y.v) * ι (Multiplicative.ofAdd (beta _ _ _))) * _ = _
            rw [← hword]
          _ = _ := by
            simp only [mul_assoc]
            rw [← mul_assoc (bitWord a y.v), ← (hC x.w (bitWord a y.v)).eq, mul_assoc] }
  exact MulEquiv.ofBijective F (hb.comp (abelianKernelEquivProd s).bijective)

@[simp]
theorem abelianKernelMulEquiv_apply (s : Fin k → ZMod 2) (a : Fin k → G)
    (z : G) (hz : z ^ 2 = 1) (hcentral : ∀ x : G, Commute z x)
    (hcomm : ∀ i j, Commute (a i) (a j)) (hsq : ∀ i, a i ^ 2 = z ^ (s i).val)
    (hb : Function.Bijective (fun p : (Fin k → ZMod 2) × ZMod 2 => bitWord a p.1 * z ^ p.2.val))
    (x : AbelianKernel s) :
    abelianKernelMulEquiv s a z hz hcentral hcomm hsq hb x = bitWord a x.v * z ^ (x.w 0).val := rfl

@[simp]
theorem abelianKernelMulEquiv_z (s : Fin k → ZMod 2) (a : Fin k → G)
    (z : G) (hz : z ^ 2 = 1) (hcentral : ∀ x : G, Commute z x)
    (hcomm : ∀ i j, Commute (a i) (a j)) (hsq : ∀ i, a i ^ 2 = z ^ (s i).val)
    (hb : Function.Bijective (fun p : (Fin k → ZMod 2) × ZMod 2 => bitWord a p.1 * z ^ p.2.val)) :
    abelianKernelMulEquiv s a z hz hcentral hcomm hsq hb (abelianKernelZ s) = z := by
  simp [abelianKernelZ, ZMod.val_one_eq_one_mod]

theorem map_abelianKernelMulEquiv (s : Fin k → ZMod 2) (a : Fin k → G)
    (z : G) (hz : z ^ 2 = 1) (hcentral : ∀ x : G, Commute z x)
    (hcomm : ∀ i j, Commute (a i) (a j)) (hsq : ∀ i, a i ^ 2 = z ^ (s i).val)
    (hb : Function.Bijective (fun p : (Fin k → ZMod 2) × ZMod 2 => bitWord a p.1 * z ^ p.2.val))
    (π : G →* Multiplicative (Fin k → ZMod 2))
    (hπa : ∀ i, π (a i) = Multiplicative.ofAdd (Pi.single i 1)) (hπz : π z = 1)
    (x : AbelianKernel s) :
    π (abelianKernelMulEquiv s a z hz hcentral hcomm hsq hb x) = Multiplicative.ofAdd x.v := by
  rw [abelianKernelMulEquiv_apply, map_mul, map_pow, hπz, one_pow, mul_one]
  exact map_bitWord_coordinates π a hπa x.v

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.abelianKernelMulEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.abelianKernelMulEquiv

/-- info: 'Erdos1160.Higman.abelianKernelLambda_z' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.abelianKernelLambda_z
