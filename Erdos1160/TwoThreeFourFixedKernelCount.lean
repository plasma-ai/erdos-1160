module

public import Erdos1160.TwoThreeFourKernelEightCount

/-!
# Fixed relator values in extensions of a triangle quotient
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

namespace TwoThreeFourLiftData

variable {N E Q : Type} [Group N] [Group E] [Group Q]

/-- The square and fourth-power relator values are fixed by their lifts. -/
theorem Realized.fixedRelatorValues {S : GroupExtension N E Q} {a b : Q}
    {d : TwoThreeFourLiftData N} (h : d.Realized S a b) :
    d.action false d.square = d.square ∧
      (d.action false * d.action true) d.fourth = d.fourth := by
  obtain ⟨lift, _, _, hconj, hsq, _, hfour⟩ := h
  refine ⟨?_, ?_⟩
  · apply S.inl_injective
    apply mul_right_cancel (b := lift false)
    rw [← hconj false d.square, ← hsq]
    exact ((Commute.refl (lift false)).pow_right 2).eq
  · apply S.inl_injective
    apply mul_right_cancel (b := lift false * lift true)
    change S.inl (d.action false (d.action true d.fourth)) * (lift false * lift true) =
      S.inl d.fourth * (lift false * lift true)
    rw [← mul_assoc, ← hconj false, mul_assoc, ← hconj true, ← mul_assoc, ← hfour]
    exact ((Commute.refl (lift false * lift true)).pow_right 4).eq

/-- For an abelian kernel the realized action has the triangle relations
and the relator values satisfy the corresponding fixed-point equations. -/
theorem Realized.admissibleOfCommute {S : GroupExtension N E Q} {a b : Q}
    {d : TwoThreeFourLiftData N} (h : d.Realized S a b)
    (hcomm : ∀ n m : N, Commute n m) : d.Admissible := by
  have htriv (n : N) : MulAut.conj n = 1 := by
    apply MulEquiv.ext
    intro m
    change n * m * n⁻¹ = m
    rw [(hcomm n m).eq, mul_inv_cancel_right]
  have hinner := h.innerAdmissible
  have hfix := h.fixedRelatorValues
  exact ⟨hinner.square_inner.trans (htriv _), hinner.action_cube,
    hinner.fourth_inner.trans (htriv _), hfix.1, hfix.2⟩

end TwoThreeFourLiftData

/-- For an abelian order-eight kernel, count the fixed square and
fourth-power values for each pair of representatives. -/
theorem gWith_two_three_four_kernel_eight_le_of_fixed_fibers
    {N Q I : Type} [Group N] [Finite N] [Group Q] [Fintype I]
    (hN : Nat.card N = 8) (hcomm : ∀ n m : N, Commute n m)
    {a b : Q} (ha : a ^ 2 = 1) (hb : b ^ 3 = 1) (hab : (a * b) ^ 4 = 1)
    (hgen : Subgroup.closure ({a, b} : Set Q) = ⊤)
    (action : I → Bool → MulAut N)
    (hcover : ∀ d : TwoThreeFourLiftData N, d.Admissible →
      ∃ i, ∃ e : MulAut N, ∀ t n, e (d.action t n) = action i t (e n))
    {B : ℕ}
    (hcount : (∑ i : I, Nat.card {x : N // action i false x = x} *
      Nat.card {x : N // (action i false * action i true) x = x}) ≤ B) :
    gWith (fun G => Nonempty (GroupExtension N G Q)) 192 ≤ B := by
  classical
  let R (i : I) := {x : N // action i false x = x} ×
    {x : N // (action i false * action i true) x = x}
  let J := Σ i : I, R i
  let d (j : J) : TwoThreeFourLiftData N := ⟨action j.1, j.2.1.val, j.2.2.val⟩
  let model (j : J) : FiniteGrp.{0} :=
    have : Finite (TwoThreeFourLiftGroup (d j)) := (twoThreeFourLiftGroup_finite_card_le (d j)).1
    FiniteGrp.of (TwoThreeFourLiftGroup (d j))
  have hsub : classesWith (fun G => Nonempty (GroupExtension N G Q)) 192 ⊆
      Set.range (cls ∘ model) := by
    rintro _ ⟨G, ⟨hG, ⟨S⟩⟩, rfl⟩
    obtain ⟨data, hr⟩ := TwoThreeFourLiftData.exists_realized_of_card_eight S hN ha hb hab
    obtain ⟨i, e, he⟩ := hcover data (hr.admissibleOfCommute hcomm)
    let d' : TwoThreeFourLiftData N := ⟨action i, e data.square, e data.fourth⟩
    have hr' : d'.Realized (changeKernel e.symm S) a b :=
      hr.changeKernel e he rfl rfl
    have hfix := hr'.fixedRelatorValues
    let j : J := ⟨i, ⟨d'.square, hfix.1⟩, ⟨d'.fourth, hfix.2⟩⟩
    have hrj : (d j).Realized (changeKernel e.symm S) a b := hr'
    obtain ⟨f, hf⟩ := hrj.surjects hgen
    let : Finite (TwoThreeFourLiftGroup (d j)) := (twoThreeFourLiftGroup_finite_card_le (d j)).1
    have hle := (twoThreeFourLiftGroup_finite_card_le (d j)).2
    have hge := Nat.card_le_card_of_surjective f hf
    have hcard : Nat.card (TwoThreeFourLiftGroup (d j)) = Nat.card G := by
      rw [hN] at hle
      omega
    exact ⟨j, (cls_eq_iff (model j) G).2 ⟨MulEquiv.ofBijective f
      ((Nat.bijective_iff_surjective_and_card f).2 ⟨hf, hcard⟩)⟩⟩
  calc
    _ ≤ (Set.range (cls ∘ model)).ncard := Set.ncard_le_ncard hsub (Set.finite_range _)
    _ ≤ Nat.card J := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = ∑ i : I, Nat.card (R i) := Nat.card_sigma
    _ = ∑ i : I, Nat.card {x : N // action i false x = x} *
        Nat.card {x : N // (action i false * action i true) x = x} := by
      simp only [R, Nat.card_prod]
    _ ≤ B := hcount

end Erdos1160

/-- info: 'Erdos1160.gWith_two_three_four_kernel_eight_le_of_fixed_fibers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_two_three_four_kernel_eight_le_of_fixed_fibers
