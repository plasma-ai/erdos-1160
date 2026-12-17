module

public import Erdos1160.PrimeRelativeNormalForm

/-!
# Right kernel coordinates for marked lower words
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation

variable {G : Type*} [Group G]

/-- The kernel factor remaining on the right after removing the lower
word of the quotient class. -/
def quotientRightRemainder (K : Subgroup G) [K.Normal] (s : G ⧸ K → G)
    (hs : Function.RightInverse s (QuotientGroup.mk' K)) (z : G) : K :=
  ⟨(s (QuotientGroup.mk' K z))⁻¹ * z, by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' K ((s (QuotientGroup.mk' K z))⁻¹ * z) = 1
    rw [map_mul, map_inv, hs, inv_mul_cancel]⟩

/-- Read the kernel factors in their ordered normal form. -/
def quotientKernelDigits {D : Type*} (K : Subgroup G) [K.Normal]
    (s : G ⧸ K → G) (hs : Function.RightInverse s (QuotientGroup.mk' K))
    (decode : D ≃ K) (z : G) : D :=
  decode.symm (quotientRightRemainder K s hs z)

/-- The lower quotient class and the kernel digits jointly determine an
element. The quotient class fixes the same lower word in both factors. -/
theorem quotientKernelDigits_joint_injective {D : Type*} (K : Subgroup G) [K.Normal]
    (s : G ⧸ K → G) (hs : Function.RightInverse s (QuotientGroup.mk' K)) (decode : D ≃ K) :
    Function.Injective fun z => (QuotientGroup.mk' K z, quotientKernelDigits K s hs decode z) := by
  intro z t h
  have hq : QuotientGroup.mk' K z = QuotientGroup.mk' K t := congrArg Prod.fst h
  have hk : quotientRightRemainder K s hs z = quotientRightRemainder K s hs t :=
    decode.symm.injective (congrArg Prod.snd h)
  have he := congrArg Subtype.val hk
  change (s (QuotientGroup.mk' K z))⁻¹ * z = (s (QuotientGroup.mk' K t))⁻¹ * t at he
  rw [hq] at he
  exact mul_left_cancel he

/-- Reading the digits of a written lower word followed by a kernel word
returns the kernel word's digits. -/
theorem quotientKernelDigits_lower_mul {D : Type*} (K : Subgroup G) [K.Normal]
    (s : G ⧸ K → G) (hs : Function.RightInverse s (QuotientGroup.mk' K))
    (decode : D ≃ K) (v : G ⧸ K) (d : D) :
    quotientKernelDigits K s hs decode (s v * (decode d : G)) = d := by
  have hK : QuotientGroup.mk' K (decode d : G) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (decode d).property
  have hq : QuotientGroup.mk' K (s v * (decode d : G)) = v := by
    rw [map_mul, hs, hK, mul_one]
  apply decode.injective
  change decode (decode.symm (quotientRightRemainder K s hs (s v * (decode d : G)))) = decode d
  rw [decode.apply_symm_apply]
  apply Subtype.ext
  change (s (QuotientGroup.mk' K (s v * (decode d : G))))⁻¹ * (s v * (decode d : G)) = (decode d : G)
  rw [hq, inv_mul_cancel_left]

/-- A lower word section on a quotient subgroup can be retained while
choosing a section on all other quotient classes. -/
theorem exists_quotientSection_extending (K : Subgroup G) [K.Normal]
    (L : Subgroup (G ⧸ K)) (t : L → G)
    (ht : ∀ v : L, QuotientGroup.mk' K (t v) = (v : G ⧸ K)) :
    ∃ s : G ⧸ K → G, Function.RightInverse s (QuotientGroup.mk' K) ∧ ∀ v : L, s v = t v := by
  classical
  choose u hu using fun v : G ⧸ K => QuotientGroup.mk'_surjective K v
  let s (v : G ⧸ K) := if h : v ∈ L then t ⟨v, h⟩ else u v
  refine ⟨s, fun v => ?_, fun v => ?_⟩
  · change QuotientGroup.mk' K (if h : v ∈ L then t ⟨v, h⟩ else u v) = v
    split
    · exact ht _
    · exact hu v
  · change (if h : (v : G ⧸ K) ∈ L then t ⟨v, h⟩ else u v) = t v
    simp only [dite_eq_left v.property]

/-- Ordered normal forms on the lower strip quotient and its kernel give
a genuine joint coordinate on the ambient group. The digit extraction
preserves the order of the marked lower and kernel words. -/
theorem exists_quotientKernelDigits_of_relativeWords
    (K : Subgroup G) [K.Normal] (L : Subgroup (G ⧸ K)) {n m : ℕ}
    (a : Fin n → G) (b : Fin m → K) (r₃ : Fin n → ℕ) (r₄ : Fin m → ℕ)
    (hL : ∀ j, QuotientGroup.mk' K (a j) ∈ L)
    (e₃ : ((j : Fin n) → Fin (r₃ j)) ≃ L)
    (he₃ : ∀ d, e₃ d = relativePrefixWord (fun j => ⟨QuotientGroup.mk' K (a j), hL j⟩)
      r₃ le_rfl d)
    (e₄ : ((j : Fin m) → Fin (r₄ j)) ≃ K)
    (he₄ : ∀ d, e₄ d = relativePrefixWord b r₄ le_rfl d) :
    ∃ coeff : G → ((j : Fin m) → Fin (r₄ j)),
      Function.Injective (fun z => (QuotientGroup.mk' K z, coeff z)) ∧
      ∀ d₃ d₄, coeff (relativePrefixWord a r₃ le_rfl d₃ *
        relativePrefixWord (fun j => (b j : G)) r₄ le_rfl d₄) = d₄ := by
  let q := QuotientGroup.mk' K
  have h₃ (d : (j : Fin n) → Fin (r₃ j)) :
      q (relativePrefixWord a r₃ le_rfl d) = (e₃ d : G ⧸ K) := by
    change q (relativePrefixWord a r₃ le_rfl d) = L.subtype (e₃ d)
    rw [he₃, map_relativePrefixWord, map_relativePrefixWord]
    rfl
  let t (v : L) := relativePrefixWord a r₃ le_rfl (e₃.symm v)
  have ht (v : L) : q (t v) = (v : G ⧸ K) :=
    (h₃ (e₃.symm v)).trans (congrArg Subtype.val (e₃.apply_symm_apply v))
  obtain ⟨s, hs, hsl⟩ := exists_quotientSection_extending K L t ht
  refine ⟨quotientKernelDigits K s hs e₄, quotientKernelDigits_joint_injective K s hs e₄, ?_⟩
  intro d₃ d₄
  have hlow : s (e₃ d₃) = relativePrefixWord a r₃ le_rfl d₃ := by
    rw [hsl]
    change relativePrefixWord a r₃ le_rfl (e₃.symm (e₃ d₃)) = relativePrefixWord a r₃ le_rfl d₃
    rw [e₃.symm_apply_apply]
  have htop : (e₄ d₄ : G) = relativePrefixWord (fun j => (b j : G)) r₄ le_rfl d₄ := by
    change K.subtype (e₄ d₄) = _
    rw [he₄, map_relativePrefixWord]
    rfl
  rw [← hlow, ← htop]
  exact quotientKernelDigits_lower_mul K s hs e₄ (e₃ d₃ : G ⧸ K) d₄

end Erdos1160.Higman
