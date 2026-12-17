module

public import Erdos1160.SplitActionCount
import all Erdos1160.OrderEighteenKleinActionConjugacy
import all Erdos1160.OrderTwicePrimeSquare

/-!
# Surjective order-eighteen actions on the Klein four group

Normalize the generator images in the permutation group on the three
nonidentity elements. The two generators of an elementary abelian
order-nine subgroup can then be chosen to diagonalize the involution
while keeping its first generator's image a fixed three-cycle.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory Equiv

namespace Erdos1160

private abbrev C2 := Multiplicative (ZMod 2)
private abbrev C9 := Multiplicative (ZMod 9)
private abbrev E9 := Multiplicative (ZMod 3 × ZMod 3)
private abbrev Klein72 := Multiplicative (ZMod 2 × ZMod 2)
private abbrev S3 := Perm (Fin 3)

private def a9 : C9 := Multiplicative.ofAdd 1

private def aE : E9 := Multiplicative.ofAdd (1, 0)

private def bE : E9 := Multiplicative.ofAdd (0, 1)

private theorem cyclic_generator (u : C9) : ∃ i j : ℕ, u = a9 ^ i * (1 : C9) ^ j := by
  have h : ∀ x : C9, ∃ i : Fin 9, x = a9 ^ i.val := by decide +kernel
  obtain ⟨i, hi⟩ := h u
  exact ⟨i, 0, by simpa only [pow_zero, mul_one] using hi⟩

private theorem plane_generators (u : E9) : ∃ i j : ℕ, u = aE ^ i * bE ^ j := by
  have h : ∀ x : E9, ∃ i j : Fin 3, x = aE ^ i.val * bE ^ j.val := by decide +kernel
  obtain ⟨i, j, hij⟩ := h u
  exact ⟨i, j, hij⟩

private theorem surjective_generator_images {N : Type} [Group N] {σ : C2 →* MulAut N}
    (a b : N) (hgen : ∀ u : N, ∃ i j : ℕ, u = a ^ i * b ^ j)
    (hpow : ∀ u : N, u ^ 9 = 1) (f : N ⋊[σ] C2 →* S3)
    (hf : Function.Surjective f) :
    let x := f (SemidirectProduct.inl a)
    let y := f (SemidirectProduct.inl b)
    let z := f (SemidirectProduct.inr twoGenerator)
    x ^ 9 = 1 ∧ y ^ 9 = 1 ∧ z ^ 2 = 1 ∧ (x ≠ 1 ∨ y ≠ 1) ∧ z ≠ 1 := by
  intro x y z
  have hx : x ^ 9 = 1 := by simp only [x, ← map_pow, hpow, map_one]
  have hy : y ^ 9 = 1 := by simp only [y, ← map_pow, hpow, map_one]
  have hz : z ^ 2 = 1 := by simp only [z, ← map_pow, two_generator_sq, map_one]
  have hprod (g : N ⋊[σ] C2) :
      f g = f (SemidirectProduct.inl g.left) * f (SemidirectProduct.inr g.right) := by
    rw [← map_mul, SemidirectProduct.inl_left_mul_inr_right]
  refine ⟨hx, hy, hz, ?_, ?_⟩
  · by_contra h
    push Not at h
    obtain ⟨g, hg⟩ := hf rotation
    obtain ⟨i, j, hij⟩ := hgen g.left
    have hleft : f (SemidirectProduct.inl g.left) = 1 := by
      rw [hij]
      simp only [map_mul, map_pow, show f (SemidirectProduct.inl a) = 1 from h.1,
        show f (SemidirectProduct.inl b) = 1 from h.2, one_pow, mul_one]
    have hright : f (SemidirectProduct.inr g.right) ^ 2 = 1 := by
      rcases two_generator_cases g.right with hg' | hg'
      · simp [hg']
      · simpa only [hg'] using hz
    have hrot : rotation ^ 2 ≠ 1 := by decide +kernel
    exact hrot (by rwa [← hg, hprod, hleft, one_mul])
  · intro hz'
    obtain ⟨g, hg⟩ := hf transposition
    have hright : f (SemidirectProduct.inr g.right) = 1 := by
      rcases two_generator_cases g.right with hg' | hg'
      · simp [hg']
      · simpa only [hg'] using hz'
    have hleft : f (SemidirectProduct.inl g.left) ^ 9 = 1 := by
      simp only [← map_pow, hpow, map_one]
    have htrans : transposition ^ 9 ≠ 1 := by decide +kernel
    exact htrans (by rwa [← hg, hprod, hright, mul_one])

private def surjectivePlanePair (i : Fin 4) : S3 × S3 :=
  ![(1, rotation), (rotation, 1), (rotation, rotation), (rotation, rotation⁻¹)] i

private def surjectivePlaneCode (i : Fin 4) : S3 × S3 × S3 :=
  ((surjectivePlanePair i).1, (surjectivePlanePair i).2, transposition)

private theorem surjective_cyclic_code :
    ∀ x z : S3, x ^ 9 = 1 → z ^ 2 = 1 → x ≠ 1 → z ≠ 1 →
      ∃ e : S3, (e * x * e⁻¹, (1 : S3), e * z * e⁻¹) = (rotation, 1, transposition) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem surjective_plane_code :
    ∀ x y z : S3, x ^ 9 = 1 → y ^ 9 = 1 → z ^ 2 = 1 → (x ≠ 1 ∨ y ≠ 1) → z ≠ 1 →
      ∃ (i : Fin 4) (e : S3),
        (e * x * e⁻¹, e * y * e⁻¹, e * z * e⁻¹) = surjectivePlaneCode i := by
  decide +kernel

private theorem conjugate_surjective_action {N : Type} [Group N] {σ : C2 →* MulAut N}
    (a b : N) (hgen : ∀ u : N, ∃ i j : ℕ, u = a ^ i * b ^ j)
    (hpow : ∀ u : N, u ^ 9 = 1) {I : Type} (codes : I → S3 × S3 × S3)
    (hcodes : ∀ x y z : S3, y = 1 ∨ b ≠ 1 →
      x ^ 9 = 1 → y ^ 9 = 1 → z ^ 2 = 1 → (x ≠ 1 ∨ y ≠ 1) → z ≠ 1 →
      ∃ (i : I) (e : S3), (e * x * e⁻¹, e * y * e⁻¹, e * z * e⁻¹) = codes i)
    (φ : N ⋊[σ] C2 →* MulAut Klein72) (hφ : Function.Surjective φ) :
    ∃ (i : I) (ψ : N ⋊[σ] C2 →* MulAut Klein72),
      actionCode a b ψ = codes i ∧
        Nonempty (Klein72 ⋊[φ] (N ⋊[σ] C2) ≃* Klein72 ⋊[ψ] (N ⋊[σ] C2)) := by
  let f := asPerm.toMonoidHom.comp φ
  obtain ⟨hx, hy, hz, hxy, hzne⟩ :=
    surjective_generator_images a b hgen hpow f (asPerm.surjective.comp hφ)
  have hb : f (SemidirectProduct.inl b) = 1 ∨ b ≠ 1 := by
    by_cases h : b = 1
    · left
      simp [h]
    · exact Or.inr h
  obtain ⟨i, e, he⟩ := hcodes _ _ _ hb hx hy hz hxy hzne
  let t := asPerm.symm e
  let ψ := (MulAut.conj t).toMonoidHom.comp φ
  have hj (x : N ⋊[σ] C2) : asPerm (ψ x) = e * f x * e⁻¹ := by
    change asPerm (t * φ x * t⁻¹) = _
    rw [map_mul, map_mul, map_inv]
    simp only [t, MulEquiv.apply_symm_apply, f, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  exact ⟨i, ψ, by simpa only [actionCode, hj] using he,
    ⟨SemidirectProduct.congr' (φ₁ := φ) t (MulEquiv.refl _)⟩⟩

private theorem cyclic_surjective_normalizes {σ : C2 →* MulAut C9}
    (φ : C9 ⋊[σ] C2 →* MulAut Klein72) (hφ : Function.Surjective φ) :
    ∃ ψ : C9 ⋊[σ] C2 →* MulAut Klein72,
      actionCode a9 1 ψ = (rotation, 1, transposition) ∧
        Nonempty (Klein72 ⋊[φ] (C9 ⋊[σ] C2) ≃* Klein72 ⋊[ψ] (C9 ⋊[σ] C2)) := by
  have hpow : ∀ u : C9, u ^ 9 = 1 := by decide +kernel
  have hcodes : ∀ x y z : S3, y = 1 ∨ (1 : C9) ≠ 1 →
      x ^ 9 = 1 → y ^ 9 = 1 → z ^ 2 = 1 → (x ≠ 1 ∨ y ≠ 1) → z ≠ 1 →
      ∃ (_i : Unit) (e : S3),
        (e * x * e⁻¹, e * y * e⁻¹, e * z * e⁻¹) = (rotation, 1, transposition) := by
    intro x y z hy hx _ hz hxy hzne
    have hy' : y = 1 := hy.resolve_right (not_not_intro rfl)
    subst y
    obtain ⟨e, he⟩ := surjective_cyclic_code x z hx hz
      (hxy.resolve_right (not_not_intro rfl)) hzne
    exact ⟨(), e, by simpa only [mul_one, mul_inv_cancel] using he⟩
  obtain ⟨_, ψ, hψ, e⟩ := conjugate_surjective_action a9 1 cyclic_generator hpow
    (fun _ : Unit => (rotation, 1, transposition)) hcodes φ hφ
  exact ⟨ψ, hψ, e⟩

private theorem plane_surjective_normalizes {σ : C2 →* MulAut E9}
    (φ : E9 ⋊[σ] C2 →* MulAut Klein72) (hφ : Function.Surjective φ) :
    ∃ (i : Fin 4) (ψ : E9 ⋊[σ] C2 →* MulAut Klein72),
      actionCode aE bE ψ = surjectivePlaneCode i ∧
        Nonempty (Klein72 ⋊[φ] (E9 ⋊[σ] C2) ≃* Klein72 ⋊[ψ] (E9 ⋊[σ] C2)) :=
  conjugate_surjective_action aE bE plane_generators (by decide +kernel) surjectivePlaneCode
    (fun x y z _ => surjective_plane_code x y z) φ hφ

private theorem c2_automorphism_involutive {N : Type} [Group N] (σ : C2 →* MulAut N)
    (x : N) : σ twoGenerator (σ twoGenerator x) = x := by
  have hs : σ twoGenerator ^ 2 = 1 := by
    rw [← map_pow, two_generator_sq, map_one]
  simpa only [pow_two, MulAut.mul_apply, MulAut.one_apply] using
    congrArg (fun e : MulAut N => e x) hs

private theorem image_involution_conjugates {N D : Type} [Group N] [Group D]
    {σ : C2 →* MulAut N} (f : N ⋊[σ] C2 →* D) (x : N) :
    f (SemidirectProduct.inl (σ twoGenerator x)) =
      f (SemidirectProduct.inr twoGenerator) * f (SemidirectProduct.inl x) *
        (f (SemidirectProduct.inr twoGenerator))⁻¹ := by
  rw [SemidirectProduct.inl_aut, map_mul, map_mul, ← map_inv f, ← map_inv]

private theorem cyclic_normalized_inverts (σ : C2 →* MulAut C9)
    (φ : C9 ⋊[σ] C2 →* MulAut Klein72)
    (hφ : actionCode a9 1 φ = (rotation, 1, transposition)) :
    σ twoGenerator a9 = a9⁻¹ := by
  have hgen : ∀ x : C9, ∃ i : Fin 9, x = a9 ^ i.val := by decide +kernel
  obtain ⟨i, hi⟩ := hgen (σ twoGenerator a9)
  have hroot : (a9 ^ i.val) ^ i.val = a9 := by
    have h := c2_automorphism_involutive σ a9
    rw [hi, map_pow, hi] at h
    exact h
  have hcases : ∀ j : Fin 9, (a9 ^ j.val) ^ j.val = a9 →
      a9 ^ j.val = a9 ∨ a9 ^ j.val = a9⁻¹ := by decide +kernel
  rcases hcases i hroot with hfix | hneg
  · have hf : σ twoGenerator a9 = a9 := hi.trans hfix
    let f := asPerm.toMonoidHom.comp φ
    have hx : f (SemidirectProduct.inl a9) = rotation := congrArg Prod.fst hφ
    have hz : f (SemidirectProduct.inr twoGenerator) = transposition :=
      congrArg (fun s : S3 × S3 × S3 => s.2.2) hφ
    have hc := image_involution_conjugates f a9
    rw [hf, hx, hz] at hc
    exact ((by decide +kernel : rotation ≠ transposition * rotation * transposition⁻¹) hc).elim
  · exact hi.trans hneg

private def inCoordinates {D : Type} [Group D] (x y : D) (u : E9) : D :=
  x ^ u.toAdd.1.val * y ^ u.toAdd.2.val

private theorem plane_decompose (u : E9) : inCoordinates aE bE u = u := by
  revert u
  decide +kernel

private theorem map_plane_coordinates {D : Type} [Group D] (f : E9 →* D) (u : E9) :
    f u = inCoordinates (f aE) (f bE) u := by
  calc
    f u = f (inCoordinates aE bE u) := congrArg f (plane_decompose u).symm
    _ = _ := by simp only [inCoordinates, map_mul, map_pow]

private def planeCoordinateHom (x y : E9) : E9 →* E9 where
  toFun := inCoordinates x y
  map_one' := by simp [inCoordinates]
  map_mul' := (by
    decide +kernel : ∀ a b u v : E9,
      inCoordinates a b (u * v) = inCoordinates a b u * inCoordinates a b v) x y

private def planeImageBasis (i : Fin 4) : E9 := ![bE, aE, aE, aE] i

private def planeKernelBasis (i : Fin 4) : E9 :=
  ![aE, bE, bE * aE⁻¹, bE * aE] i

private def planeNegativeBasis (i : Fin 4) (u v : E9) : E9 :=
  (planeImageBasis i * (inCoordinates u v (planeImageBasis i))⁻¹) ^ 2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem plane_basis_normalizes :
    ∀ (i : Fin 4) (u v : E9),
      inCoordinates u v u = aE → inCoordinates u v v = bE →
      let x := (surjectivePlanePair i).1
      let y := (surjectivePlanePair i).2
      inCoordinates x y u = transposition * x * transposition⁻¹ →
      inCoordinates x y v = transposition * y * transposition⁻¹ →
      let c := planeNegativeBasis i u v
      let d := planeKernelBasis i
      (∀ p q : E9, inCoordinates c d p = inCoordinates c d q → p = q) ∧
        inCoordinates u v c = c⁻¹ ∧
        (inCoordinates u v d = d ∨ inCoordinates u v d = d⁻¹) ∧
        inCoordinates x y c = rotation ∧ inCoordinates x y d = 1 := by
  decide +kernel

private theorem plane_normalized_diagonalizes (σ : C2 →* MulAut E9)
    (φ : E9 ⋊[σ] C2 →* MulAut Klein72) (i : Fin 4)
    (hφ : actionCode aE bE φ = surjectivePlaneCode i) :
    ∃ (b : Bool) (τ : C2 →* MulAut E9) (ψ : E9 ⋊[τ] C2 →* MulAut Klein72),
      τ twoGenerator aE = aE⁻¹ ∧
      τ twoGenerator bE = (if b then bE else bE⁻¹) ∧
      actionCode aE bE ψ = (rotation, 1, transposition) ∧
      Nonempty (Klein72 ⋊[φ] (E9 ⋊[σ] C2) ≃* Klein72 ⋊[ψ] (E9 ⋊[τ] C2)) := by
  let u := σ twoGenerator aE
  let v := σ twoGenerator bE
  let f := asPerm.toMonoidHom.comp φ
  let fN := f.comp SemidirectProduct.inl
  let x := (surjectivePlanePair i).1
  let y := (surjectivePlanePair i).2
  have hx : fN aE = x := congrArg Prod.fst hφ
  have hy : fN bE = y := congrArg (fun s : S3 × S3 × S3 => s.2.1) hφ
  have hz : f (SemidirectProduct.inr twoGenerator) = transposition :=
    congrArg (fun s : S3 × S3 × S3 => s.2.2) hφ
  have hs (w : E9) : σ twoGenerator w = inCoordinates u v w :=
    map_plane_coordinates (σ twoGenerator).toMonoidHom w
  have hf (w : E9) : fN w = inCoordinates x y w := by
    rw [map_plane_coordinates fN, hx, hy]
  have hu : inCoordinates u v u = aE :=
    (hs u).symm.trans (c2_automorphism_involutive σ aE)
  have hv : inCoordinates u v v = bE :=
    (hs v).symm.trans (c2_automorphism_involutive σ bE)
  have hfu : inCoordinates x y u = transposition * x * transposition⁻¹ := by
    rw [← hf u]
    change f (SemidirectProduct.inl (σ twoGenerator aE)) = _
    rw [image_involution_conjugates, hz, ← show fN aE = f (SemidirectProduct.inl aE) from rfl, hx]
  have hfv : inCoordinates x y v = transposition * y * transposition⁻¹ := by
    rw [← hf v]
    change f (SemidirectProduct.inl (σ twoGenerator bE)) = _
    rw [image_involution_conjugates, hz, ← show fN bE = f (SemidirectProduct.inl bE) from rfl, hy]
  obtain ⟨hinj, hc, hd, hfc, hfd⟩ := plane_basis_normalizes i u v hu hv hfu hfv
  let c := planeNegativeBasis i u v
  let d := planeKernelBasis i
  let e := MulEquiv.ofBijective (planeCoordinateHom c d)
    ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  have hea : e aE = c := by simp [e, planeCoordinateHom, inCoordinates, aE, ZMod.val_one]
  have heb : e bE = d := by simp [e, planeCoordinateHom, inCoordinates, bE, ZMod.val_one]
  have hsign : ∃ b : Bool, inCoordinates u v d = (if b then d else d⁻¹) := by
    rcases hd with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  obtain ⟨b, hb⟩ := hsign
  let τ := (MulAut.congr e.symm).toMonoidHom.comp σ
  let w : E9 ⋊[σ] C2 ≃* E9 ⋊[τ] C2 :=
    SemidirectProduct.congr' (φ₁ := σ) e.symm (MulEquiv.refl C2)
  let ψ := φ.comp w.symm.toMonoidHom
  refine ⟨b, τ, ψ, ?_, ?_, ?_, ⟨SemidirectProduct.congr' (φ₁ := φ) (MulEquiv.refl _) w⟩⟩
  · apply e.injective
    change e (e.symm (σ twoGenerator (e aE))) = _
    rw [e.apply_symm_apply, hea, hs, hc, map_inv, hea]
  · apply e.injective
    change e (e.symm (σ twoGenerator (e bE))) = _
    rw [e.apply_symm_apply, heb, hs, hb]
    cases b <;> simp [heb]
  · have hinl (p : E9) :
        w.symm (SemidirectProduct.inl p) = SemidirectProduct.inl (e p) := by
      ext <;> rfl
    have hinr : w.symm (SemidirectProduct.inr twoGenerator) =
        SemidirectProduct.inr twoGenerator := by
      change (⟨e 1, twoGenerator⟩ : E9 ⋊[σ] C2) = ⟨1, twoGenerator⟩
      rw [map_one]
    change (f (w.symm (SemidirectProduct.inl aE)), f (w.symm (SemidirectProduct.inl bE)),
      f (w.symm (SemidirectProduct.inr twoGenerator))) = (rotation, 1, transposition)
    rw [hinl, hinl, hinr, hea, heb, hz]
    change (fN c, fN d, transposition) = _
    rw [hf c, hf d, hfc, hfd]

private theorem normalized_models_equiv {N : Type} [Group N]
    {a b : N} (hgen : ∀ u : N, ∃ i j : ℕ, u = a ^ i * b ^ j)
    {σ τ : C2 →* MulAut N} {φ : N ⋊[σ] C2 →* MulAut Klein72}
    {ψ : N ⋊[τ] C2 →* MulAut Klein72}
    (ha : σ twoGenerator a = τ twoGenerator a)
    (hb : σ twoGenerator b = τ twoGenerator b)
    (hcode : actionCode a b φ = actionCode a b ψ) :
    Nonempty (Klein72 ⋊[φ] (N ⋊[σ] C2) ≃* Klein72 ⋊[ψ] (N ⋊[τ] C2)) := by
  have hστ : σ = τ := by
    apply MonoidHom.ext
    intro t
    rcases two_generator_cases t with rfl | rfl
    · simp only [map_one]
    · apply MulEquiv.ext
      intro x
      obtain ⟨i, j, rfl⟩ := hgen x
      simp only [map_mul, map_pow, ha, hb]
  subst τ
  have hφψ := action_eq_of_code_eq hgen hcode
  subst ψ
  exact ⟨MulEquiv.refl _⟩

private theorem models_of_normalized_actions {N : Type} [Group N] [Finite N] {I : Type}
    {a b : N} (hgen : ∀ u : N, ∃ i j : ℕ, u = a ^ i * b ^ j)
    (imageA imageB : I → N) (normalize : ∀ (σ : C2 →* MulAut N)
      (φ : N ⋊[σ] C2 →* MulAut Klein72), Function.Surjective φ →
      ∃ (i : I) (τ : C2 →* MulAut N) (ψ : N ⋊[τ] C2 →* MulAut Klein72),
        τ twoGenerator a = imageA i ∧ τ twoGenerator b = imageB i ∧
        actionCode a b ψ = (rotation, 1, transposition) ∧
        Nonempty (Klein72 ⋊[φ] (N ⋊[σ] C2) ≃* Klein72 ⋊[ψ] (N ⋊[τ] C2))) :
    ∃ model : I → FiniteGrp.{0}, ∀ (σ : C2 →* MulAut N)
      (φ : N ⋊[σ] C2 →* MulAut Klein72), Function.Surjective φ →
        ∃ i, Nonempty (Klein72 ⋊[φ] (N ⋊[σ] C2) ≃* model i) := by
  classical
  let (D Q : Type) [Group D] [Group Q] [Finite D] [Finite Q]
      (φ : Q →* MulAut D) : Finite (D ⋊[φ] Q) :=
    Finite.of_equiv (D × Q) SemidirectProduct.equivProd.symm
  let W := Σ σ : C2 →* MulAut N, N ⋊[σ] C2 →* MulAut Klein72
  let Match (i : I) (w : W) : Prop :=
    w.1 twoGenerator a = imageA i ∧ w.1 twoGenerator b = imageB i ∧
      actionCode a b w.2 = (rotation, 1, transposition)
  let rep (i : I) : W := if h : ∃ w, Match i w then h.choose else ⟨1, 1⟩
  refine ⟨fun i => FiniteGrp.of (Klein72 ⋊[(rep i).2] (N ⋊[(rep i).1] C2)), ?_⟩
  intro σ φ hφ
  obtain ⟨i, τ, ψ, hτa, hτb, hcode, ⟨e⟩⟩ := normalize σ φ hφ
  have hex : ∃ w, Match i w := ⟨⟨τ, ψ⟩, hτa, hτb, hcode⟩
  have hrep : Match i (rep i) := by simpa only [rep, dite_eq_left hex] using hex.choose_spec
  obtain ⟨f⟩ := normalized_models_equiv hgen (hτa.trans hrep.1.symm)
    (hτb.trans hrep.2.1.symm) (hcode.trans hrep.2.2.symm)
  exact ⟨i, ⟨e.trans f⟩⟩

/-- Three groups cover all split extensions of an order-eighteen group
acting surjectively on the Klein four group. -/
theorem exists_order_eighteen_surjective_klein_models :
    ∃ model : Unit ⊕ Bool → FiniteGrp.{0},
      ∀ (H : Type) [Group H] [Finite H], Nat.card H = 18 →
        ∀ φ : H →* MulAut (Multiplicative (ZMod 2 × ZMod 2)), Function.Surjective φ →
          ∃ i, Nonempty ((Multiplicative (ZMod 2 × ZMod 2) ⋊[φ] H) ≃* model i) := by
  have hcyclic : ∀ (σ : C2 →* MulAut C9) (φ : C9 ⋊[σ] C2 →* MulAut Klein72),
      Function.Surjective φ →
        ∃ (_i : Unit) (τ : C2 →* MulAut C9) (ψ : C9 ⋊[τ] C2 →* MulAut Klein72),
          τ twoGenerator a9 = a9⁻¹ ∧ τ twoGenerator 1 = 1 ∧
          actionCode a9 1 ψ = (rotation, 1, transposition) ∧
          Nonempty (Klein72 ⋊[φ] (C9 ⋊[σ] C2) ≃* Klein72 ⋊[ψ] (C9 ⋊[τ] C2)) := by
    intro σ φ hφ
    obtain ⟨ψ, hψ, e⟩ := cyclic_surjective_normalizes φ hφ
    exact ⟨(), σ, ψ, cyclic_normalized_inverts σ ψ hψ, map_one _, hψ, e⟩
  obtain ⟨C, hC⟩ := models_of_normalized_actions cyclic_generator
    (fun _ : Unit => a9⁻¹) (fun _ => 1) hcyclic
  obtain ⟨E, hE⟩ := models_of_normalized_actions plane_generators
      (fun _ : Bool => aE⁻¹) (fun b => if b then bE else bE⁻¹) (by
    intro σ φ hφ
    obtain ⟨i, ψ, hψ, ⟨e⟩⟩ := plane_surjective_normalizes φ hφ
    obtain ⟨b, τ, χ, ha, hb, hc, ⟨f⟩⟩ := plane_normalized_diagonalizes σ ψ i hψ
    exact ⟨b, τ, χ, ha, hb, hc, ⟨e.trans f⟩⟩)
  refine ⟨Sum.elim C E, ?_⟩
  intro H _ _ hH φ hφ
  rcases order_twice_prime_square_models Nat.prime_three (by decide) H hH with
      ⟨σ, ⟨e⟩⟩ | ⟨σ, ⟨e⟩⟩
  · let f := SemidirectProduct.congr' (φ₁ := φ) (MulEquiv.refl Klein72) e
    let ψ := (MulAut.congr (MulEquiv.refl Klein72)).toMonoidHom.comp (φ.comp e.symm.toMonoidHom)
    have hψ : Function.Surjective ψ :=
      (MulAut.congr (MulEquiv.refl Klein72)).surjective.comp (hφ.comp e.symm.surjective)
    obtain ⟨i, ⟨u⟩⟩ := hC σ ψ hψ
    exact ⟨Sum.inl i, ⟨f.trans u⟩⟩
  · let f := SemidirectProduct.congr' (φ₁ := φ) (MulEquiv.refl Klein72) e
    let ψ := (MulAut.congr (MulEquiv.refl Klein72)).toMonoidHom.comp (φ.comp e.symm.toMonoidHom)
    have hψ : Function.Surjective ψ :=
      (MulAut.congr (MulEquiv.refl Klein72)).surjective.comp (hφ.comp e.symm.surjective)
    obtain ⟨i, ⟨u⟩⟩ := hE σ ψ hψ
    exact ⟨Sum.inr i, ⟨f.trans u⟩⟩

/--
info: 'Erdos1160.exists_order_eighteen_surjective_klein_models' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_order_eighteen_surjective_klein_models

end Erdos1160
