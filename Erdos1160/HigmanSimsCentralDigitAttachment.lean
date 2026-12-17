module

public import Erdos1160.HigmanSimsCentralStripDifference
public import Erdos1160.HigmanSimsKernelCoordinates

/-!
# Attaching central strip differences to stored kernel digits
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation

variable {A P T Q : Type*} [Group A] [Group P] [Group T] [Group Q]
variable {S : Subgroup P}

/-- A map that carries both sets of marks transports the written lower word
and the written kernel word without changing their relative digits. -/
theorem map_simsRelativeWordPair_of_marks {n m : ℕ} (f : A →* T)
    (a₀ : Fin n → A) (a₁ : Fin n → T) (b₀ : Fin m → A) (b₁ : Fin m → T)
    (ha : ∀ j, f (a₀ j) = a₁ j) (hb : ∀ j, f (b₀ j) = b₁ j)
    (r : Fin n → ℕ) (t : Fin m → ℕ) (d : (j : Fin n) → Fin (r j))
    (c : (j : Fin m) → Fin (t j)) :
    f (relativePrefixWord a₀ r le_rfl d * relativePrefixWord b₀ t le_rfl c) =
      relativePrefixWord a₁ r le_rfl d * relativePrefixWord b₁ t le_rfl c := by
  rw [map_mul, map_relativePrefixWord, map_relativePrefixWord,
    show f ∘ a₀ = a₁ from funext ha, show f ∘ b₀ = b₁ from funext hb]

/-- Agreement after projection puts the difference of two high-cut maps
in the projection kernel. -/
theorem simsCentralStripDifference_match_of_map (q : T →* Q)
    (f₀ f₁ : S →* T) (hquot : ∀ v, q (f₁ v) = q (f₀ v)) :
    ∀ v, f₁ v / f₀ v ∈ q.ker := by
  intro v
  change q (f₁ v / f₀ v) = 1
  rw [map_div, hquot v, div_self']

private theorem simsQuotient_relativeLowerWord {K : Subgroup T} [K.Normal]
    {L : Subgroup (T ⧸ K)} {n : ℕ} (a : Fin n → T) (r : Fin n → ℕ)
    (ha : ∀ j, QuotientGroup.mk' K (a j) ∈ L)
    (e : ((j : Fin n) → Fin (r j)) ≃ L)
    (he : ∀ d, e d = relativePrefixWord (fun j => ⟨QuotientGroup.mk' K (a j), ha j⟩)
      r le_rfl d) (d : (j : Fin n) → Fin (r j)) :
    QuotientGroup.mk' K (relativePrefixWord a r le_rfl d) = (e d : T ⧸ K) := by
  change QuotientGroup.mk' K (relativePrefixWord a r le_rfl d) = L.subtype (e d)
  rw [he, map_relativePrefixWord, map_relativePrefixWord]
  rfl

/-- Two ordered factorizations with the same lower quotient have the same
lower digit tuple, even if their kernel words differ. -/
theorem simsRelativeLowerDigits_eq_of_quotient {K : Subgroup T} [K.Normal]
    {L : Subgroup (T ⧸ K)} {n : ℕ} (a : Fin n → T) (r : Fin n → ℕ)
    (ha : ∀ j, QuotientGroup.mk' K (a j) ∈ L)
    (e : ((j : Fin n) → Fin (r j)) ≃ L)
    (he : ∀ d, e d = relativePrefixWord (fun j => ⟨QuotientGroup.mk' K (a j), ha j⟩)
      r le_rfl d) (d₀ d₁ : (j : Fin n) → Fin (r j)) (c₀ c₁ : K)
    (h : QuotientGroup.mk' K (relativePrefixWord a r le_rfl d₀ * (c₀ : T)) =
      QuotientGroup.mk' K (relativePrefixWord a r le_rfl d₁ * (c₁ : T))) : d₀ = d₁ := by
  have hkill (c : K) : QuotientGroup.mk' K (c : T) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr c.property
  apply e.injective
  apply Subtype.ext
  simpa only [map_mul, hkill, mul_one, simsQuotient_relativeLowerWord a r ha e he] using h

/-- The ordered kernel evaluator reads the stored digits and computes the
central difference by dividing the two decoded kernel words. The lower
word is reconstructed from the common quotient class. -/
theorem exists_simsCentralStripDifference_digitEvaluator
    {K : Subgroup T} [K.Normal] (hK : K ≤ center T) (L : Subgroup (T ⧸ K))
    (f₀ f₁ : S →* T) (hmatch : ∀ v, f₁ v / f₀ v ∈ K)
    {n m : ℕ} (a : Fin n → T) (b : Fin m → K) (r : Fin n → ℕ) (t : Fin m → ℕ)
    (ha : ∀ j, QuotientGroup.mk' K (a j) ∈ L)
    (e₃ : ((j : Fin n) → Fin (r j)) ≃ L)
    (he₃ : ∀ d, e₃ d = relativePrefixWord (fun j => ⟨QuotientGroup.mk' K (a j), ha j⟩)
      r le_rfl d)
    (e₄ : ((j : Fin m) → Fin (t j)) ≃ K)
    (he₄ : ∀ c, e₄ c = relativePrefixWord b t le_rfl c) :
    ∃ coeff : T → ((j : Fin m) → Fin (t j)),
      Function.Injective (fun z => (QuotientGroup.mk' K z, coeff z)) ∧
      (∀ d c, coeff (relativePrefixWord a r le_rfl d *
        relativePrefixWord (fun j => (b j : T)) t le_rfl c) = c) ∧
      ∀ v, QuotientGroup.mk' K (f₀ v) ∈ L →
        simsCentralStripDifference hK f₀ f₁ hmatch v =
          e₄ (coeff (f₁ v)) / e₄ (coeff (f₀ v)) := by
  obtain ⟨coeff, hinj, hread⟩ := exists_quotientKernelDigits_of_relativeWords K L a b r t ha e₃ he₃ e₄ he₄
  refine ⟨coeff, hinj, hread, ?_⟩
  intro v hv
  let q := QuotientGroup.mk' K
  let d := e₃.symm ⟨q (f₀ v), hv⟩
  let w := relativePrefixWord a r le_rfl d
  have hw : q w = q (f₀ v) :=
    (simsQuotient_relativeLowerWord a r ha e₃ he₃ d).trans
      (congrArg Subtype.val (e₃.apply_symm_apply ⟨q (f₀ v), hv⟩))
  have htop (c : (j : Fin m) → Fin (t j)) :
      (e₄ c : T) = relativePrefixWord (fun j => (b j : T)) t le_rfl c := by
    change K.subtype (e₄ c) = _
    rw [he₄, map_relativePrefixWord]
    rfl
  have hkill (c : K) : q (c : T) = 1 := (QuotientGroup.eq_one_iff _).mpr c.property
  have hfac (z : T) (hz : q z = q (f₀ v)) : z = w * (e₄ (coeff z) : T) := by
    apply hinj
    apply Prod.ext
    · change q z = q (w * (e₄ (coeff z) : T))
      rw [map_mul, hkill, mul_one, hw, hz]
    · change coeff z = coeff (w * (e₄ (coeff z) : T))
      rw [htop]
      exact (hread d (coeff z)).symm
  have hquot : q (f₁ v) = q (f₀ v) := by
    have hd : q (f₁ v / f₀ v) = 1 := (QuotientGroup.eq_one_iff _).mpr (hmatch v)
    rwa [map_div, div_eq_one] at hd
  have hcomm (z : T) : w * (e₄ (coeff z) : T) = (e₄ (coeff z) : T) * w :=
    mem_center_iff.mp (hK (e₄ (coeff z)).property) w
  apply Subtype.ext
  change f₁ v / f₀ v = (e₄ (coeff (f₁ v)) : T) / (e₄ (coeff (f₀ v)) : T)
  calc
    _ = ((e₄ (coeff (f₁ v)) : T) * w) / ((e₄ (coeff (f₀ v)) : T) * w) :=
      congrArg₂ (· / ·) ((hfac (f₁ v) hquot).trans (hcomm (f₁ v)))
        ((hfac (f₀ v) rfl).trans (hcomm (f₀ v)))
    _ = _ := mul_div_mul_right_eq_div _ _ _

/-- A surjective projection to the lower strip supplies the quotient and
matching hypotheses directly. The stored lower digits are given on its
actual codomain. -/
theorem exists_simsCentralStripDifference_digitEvaluator_of_surjective
    (q : T →* Q) (hq : Function.Surjective q) (hK : q.ker ≤ center T)
    (f₀ f₁ : S →* T) (hquot : ∀ v, q (f₁ v) = q (f₀ v))
    {n m : ℕ} (a : Fin n → T) (b : Fin m → q.ker) (r : Fin n → ℕ) (t : Fin m → ℕ)
    (e₃ : ((j : Fin n) → Fin (r j)) ≃ Q)
    (he₃ : ∀ d, e₃ d = relativePrefixWord (q ∘ a) r le_rfl d)
    (e₄ : ((j : Fin m) → Fin (t j)) ≃ q.ker)
    (he₄ : ∀ c, e₄ c = relativePrefixWord b t le_rfl c) :
    ∃ coeff : T → ((j : Fin m) → Fin (t j)),
      Function.Injective (fun z => (q z, coeff z)) ∧
      (∀ d c, coeff (relativePrefixWord a r le_rfl d *
        relativePrefixWord (fun j => (b j : T)) t le_rfl c) = c) ∧
      ∀ v, simsCentralStripDifference hK f₀ f₁
        (simsCentralStripDifference_match_of_map q f₀ f₁ hquot) v =
        e₄ (coeff (f₁ v)) / e₄ (coeff (f₀ v)) := by
  let E := QuotientGroup.quotientKerEquivOfSurjective q hq
  let L : Subgroup (T ⧸ q.ker) := ⊤
  let a' (j : Fin n) : L := ⟨QuotientGroup.mk' q.ker (a j), mem_top _⟩
  let e' : ((j : Fin n) → Fin (r j)) ≃ L :=
    e₃.trans (E.symm.toEquiv.trans Subgroup.topEquiv.symm.toEquiv)
  have he' (d : (j : Fin n) → Fin (r j)) : e' d = relativePrefixWord a' r le_rfl d := by
    apply Subtype.ext
    apply E.injective
    change E (E.symm (e₃ d)) = E.toMonoidHom (L.subtype (relativePrefixWord a' r le_rfl d))
    rw [E.apply_symm_apply, map_relativePrefixWord, map_relativePrefixWord]
    exact he₃ d
  let hmatch := simsCentralStripDifference_match_of_map q f₀ f₁ hquot
  obtain ⟨coeff, hinj, hread, hdiff⟩ := exists_simsCentralStripDifference_digitEvaluator
    hK L f₀ f₁ hmatch a b r t (fun j => (a' j).property) e' he' e₄ he₄
  refine ⟨coeff, ?_, hread, fun v => hdiff v (mem_top _)⟩
  intro z₀ z₁ hz
  apply hinj
  apply Prod.ext
  · change QuotientGroup.mk' q.ker z₀ = QuotientGroup.mk' q.ker z₁
    apply E.injective
    change q z₀ = q z₁
    exact congrArg Prod.fst hz
  · exact congrArg (fun z : Q × ((j : Fin m) → Fin (t j)) => z.2) hz

end Erdos1160.Higman
