module

public import Erdos1160.Cancellation
public import Erdos1160.Classes
public import Mathlib.GroupTheory.Exponent

/-!
# Monotonicity of `g` along powers of two

Taking a direct product with a group of order two sends groups of order `n`
to groups of order `2n`. Cancellation of that factor makes the map injective
on isomorphism classes, so `g n ≤ g (2n)`. When `n` is even the cyclic group
of order `2n` is not in the image, since a product `G × C₂` with `|G|` even
has exponent dividing `|G|`. Hence `g n < g (2n)` for even `n`, and
`g (2^r) < g (2^s)` whenever `r < s` and `s ≥ 2`.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- The group of order two used as the extra direct factor. -/
abbrev C2 : Type := Multiplicative (ZMod 2)

/-- The class of `G × C2`, which depends only on the class of `G`. -/
noncomputable def doubleClass : Quotient (isIsomorphicSetoid FiniteGrp.{0}) →
    Quotient (isIsomorphicSetoid FiniteGrp.{0}) :=
  Quotient.map (fun G => FiniteGrp.of (G × C2)) fun G H hGH => by
    obtain ⟨e⟩ := (cls_eq_iff G H).1 (Quotient.sound hGH)
    exact Quotient.exact ((cls_eq_iff _ _).2 ⟨e.prodCongr (MulEquiv.refl C2)⟩)

theorem doubleClass_cls (G : FiniteGrp.{0}) :
    doubleClass (cls G) = cls (FiniteGrp.of (G × C2)) := rfl

theorem doubleClass_mapsTo (n : ℕ) :
    Set.MapsTo doubleClass (cls '' {G : FiniteGrp.{0} | Nat.card G = n})
      (cls '' {G : FiniteGrp.{0} | Nat.card G = 2 * n}) := by
  rintro _ ⟨G, hG, rfl⟩
  refine ⟨FiniteGrp.of (G × C2), ?_, rfl⟩
  show Nat.card (G × C2) = 2 * n
  rw [Nat.card_prod, hG, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, mul_comm]

theorem doubleClass_injOn (n : ℕ) :
    Set.InjOn doubleClass (cls '' {G : FiniteGrp.{0} | Nat.card G = n}) := by
  rintro _ ⟨G, -, rfl⟩ _ ⟨H, -, rfl⟩ hGH
  rw [doubleClass_cls, doubleClass_cls, cls_eq_iff] at hGH
  obtain ⟨e⟩ := hGH
  exact (cls_eq_iff G H).2 (directFactorCancellation G H ⟨e⟩)

/-- `g n ≤ g (2 * n)` for every `n`. -/
theorem g_le_g_two_mul (n : ℕ) : g n ≤ g (2 * n) :=
  Set.ncard_le_ncard_of_injOn doubleClass (doubleClass_mapsTo n) (doubleClass_injOn n)
    (classes_finite (2 * n))

/-- If `|G|` is even, then `G × C2` is not cyclic. -/
theorem not_isCyclic_prod_C2 (G : Type) [Group G] [Finite G] (heven : 2 ∣ Nat.card G) :
    ¬ IsCyclic (G × C2) := by
  intro hcyc
  have hexp := IsCyclic.exponent_eq_card (α := G × C2)
  have hC2 : Monoid.exponent C2 ∣ 2 := by
    refine Monoid.exponent_dvd_of_forall_pow_eq_one fun t => ?_
    revert t
    decide
  have hdvd : Monoid.exponent (G × C2) ∣ Nat.card G := by
    rw [Monoid.exponent_prod]
    exact lcm_dvd Group.exponent_dvd_nat_card (hC2.trans heven)
  rw [hexp, Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hdvd
  have hpos : 0 < Nat.card G := Nat.card_pos
  have := Nat.le_of_dvd hpos hdvd
  omega

/-- `g n < g (2 * n)` for every positive even `n`: the cyclic group of order `2n` is not a
product with a factor of order two. -/
theorem g_lt_g_two_mul {n : ℕ} (hn : 0 < n) (heven : 2 ∣ n) : g n < g (2 * n) := by
  have : NeZero (2 * n) := ⟨by omega⟩
  have : Finite (Multiplicative (ZMod (2 * n))) := inferInstanceAs (Finite (ZMod (2 * n)))
  let Z := FiniteGrp.of (Multiplicative (ZMod (2 * n)))
  have hZ : Nat.card Z = 2 * n := by
    show Nat.card (Multiplicative (ZMod (2 * n))) = 2 * n
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hnot : cls Z ∉ doubleClass '' (cls '' {G : FiniteGrp.{0} | Nat.card G = n}) := by
    rintro ⟨_, ⟨G, hG, rfl⟩, h⟩
    rw [doubleClass_cls, cls_eq_iff] at h
    obtain ⟨e⟩ := h
    have : IsCyclic Z := inferInstanceAs (IsCyclic (Multiplicative (ZMod (2 * n))))
    exact not_isCyclic_prod_C2 G (hG ▸ heven) (isCyclic_of_surjective e.symm e.symm.surjective)
  rw [g, g, ← (doubleClass_injOn n).ncard_image]
  refine Set.ncard_lt_ncard ⟨(doubleClass_mapsTo n).image_subset, fun hsub => hnot ?_⟩
    (classes_finite (2 * n))
  exact hsub ⟨Z, hZ, rfl⟩

/-- `g (2^r) ≤ g (2^s)` whenever `r ≤ s`. -/
theorem g_pow_mono {r s : ℕ} (hrs : r ≤ s) : g (2 ^ r) ≤ g (2 ^ s) := by
  refine monotone_nat_of_le_succ (f := fun k => g (2 ^ k)) (fun k => ?_) hrs
  rw [pow_succ, mul_comm]
  exact g_le_g_two_mul _

/-- `g (2^r) < g (2^s)` whenever `r < s` and `s ≥ 2`. -/
theorem g_pow_strictMono {r s : ℕ} (hrs : r < s) (hs : 2 ≤ s) : g (2 ^ r) < g (2 ^ s) := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  calc g (2 ^ r) ≤ g (2 ^ k) := g_pow_mono (by omega)
    _ < g (2 * 2 ^ k) := g_lt_g_two_mul (by positivity) (dvd_pow_self 2 (by omega))
    _ = g (2 ^ (k + 1)) := by rw [pow_succ, mul_comm]

end Erdos1160
