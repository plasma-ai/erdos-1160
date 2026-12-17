module

public import Erdos1160.QuadraticSwapFiveRank
public import Erdos1160.HigmanLinearAutOrder
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.FinCases

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private abbrev V := Fin 5 → ZMod 2
private abbrev G := Multiplicative (AddAut V)
private abbrev std (i : Fin 5) : V := Pi.single i 1
private abbrev s₁ : AddAut V := binaryPermAut binarySwapOneFive
private abbrev s₂ : AddAut V := binaryPermAut binarySwapTwoFive

/-- The conjugation orbit of a binary coordinate permutation. -/
abbrev binaryPermOrbitFive (s : Equiv.Perm (Fin 5)) :=
  MulAction.orbit (ConjAct (Multiplicative (AddAut (Fin 5 → ZMod 2))))
    (Multiplicative.ofAdd (binaryPermAut s))

private abbrev Stab (s : AddAut V) :=
  MulAction.stabilizer (ConjAct G) (Multiplicative.ofAdd s)

private abbrev underlying (f : ConjAct G) : AddAut V :=
  Multiplicative.toAdd (ConjAct.ofConjAct f)

private theorem stabilizer_commutes (s : AddAut V) (f : Stab s) (x : V) :
    underlying f.val (s x) = s (underlying f.val x) := by
  have h := MulAction.mem_stabilizer_iff.mp f.property
  rw [ConjAct.smul_def, mul_inv_eq_iff_eq_mul] at h
  exact congrArg (fun F : G => Multiplicative.toAdd F x) h

private theorem ext_std {f g : AddAut V} (h : ∀ i : Fin 5, f (std i) = g (std i)) : f = g := by
  let f' := f.toAddMonoidHom.toZModLinearMap 2
  let g' := g.toAddMonoidHom.toZModLinearMap 2
  have he : f' = g' := by
    apply (Pi.basisFun (ZMod 2) (Fin 5)).ext
    intro i
    rw [Pi.basisFun_apply]
    change f (std i) = g (std i)
    exact h i
  apply AddEquiv.ext
  intro x
  change f' x = g' x
  exact DFunLike.congr_fun he x

private theorem s₁_std_zero : s₁ (std 0) = std 1 := by decide +kernel
private theorem s₁_std_two : s₁ (std 2) = std 2 := by decide +kernel
private theorem s₁_std_three : s₁ (std 3) = std 3 := by decide +kernel
private theorem s₁_std_four : s₁ (std 4) = std 4 := by decide +kernel
private theorem s₂_std_zero : s₂ (std 0) = std 1 := by decide +kernel
private theorem s₂_std_two : s₂ (std 2) = std 3 := by decide +kernel
private theorem s₂_std_four : s₂ (std 4) = std 4 := by decide +kernel

private theorem forced_mate {s : AddAut V} (f g : Stab s) {i j : Fin 5}
    (hs : s (std i) = std j) (he : underlying f.val (std i) = underlying g.val (std i)) :
    underlying f.val (std j) = underlying g.val (std j) := by
  simpa only [hs] using (stabilizer_commutes s f (std i)).trans
    ((congrArg s he).trans (stabilizer_commutes s g (std i)).symm)

private abbrev W := Fin 3 → ZMod 2
private abbrev tail (v : V) : W := fun j => v (Fin.natAdd 2 j)
private abbrev e₁ : V := std 0 + std 1
private abbrev e₂ : V := std 2 + std 3

private theorem fixed_one_equal_first_coordinates (v : V) (h : s₁ v = v) :
    v 1 = v 0 := congrFun h 0

private theorem one_tail_zero (v : V) (hfix : s₁ v = v) (htail : tail v = 0) :
    v = 0 ∨ v = e₁ := by
  have h₁ := fixed_one_equal_first_coordinates v hfix
  have h₂ : v 2 = 0 := congrFun htail 0
  have h₃ : v 3 = 0 := congrFun htail 1
  have h₄ : v 4 = 0 := congrFun htail 2
  have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide +kernel
  rcases hz (v 0) with h₀ | h₀
  · left
    funext i
    fin_cases i
    · exact h₀
    · exact h₁.trans h₀
    · exact h₂
    · exact h₃
    · exact h₄
  · right
    funext i
    fin_cases i
    · exact h₀
    · exact h₁.trans h₀
    · exact h₂
    · exact h₃
    · exact h₄

private theorem one_fix_image (f : Stab s₁) {v : V} (hv : s₁ v = v) :
    s₁ (underlying f.val v) = underlying f.val v := by
  rw [← stabilizer_commutes, hv]

private theorem one_displacement_image (f : Stab s₁) :
    underlying f.val e₁ = e₁ := by
  let A := underlying f.val
  have h0 : s₁ (A (std 0)) = A (std 1) := by
    simpa only [A, s₁_std_zero] using (stabilizer_commutes s₁ f (std 0)).symm
  have h : ∀ v : V, v + s₁ v = 0 ∨ v + s₁ v = e₁ := by decide +kernel
  rcases h (A (std 0)) with hz | he
  · rw [h0, ← A.map_add] at hz
    exact ((by decide +kernel : e₁ ≠ 0)
      (A.injective (hz.trans A.map_zero.symm))).elim
  · rwa [h0, ← A.map_add] at he

private theorem one_nonzero_tail (f : Stab s₁) {v : V} (hv : s₁ v = v)
    (hzero : v ≠ 0) (he : v ≠ e₁) : tail (underlying f.val v) ≠ 0 := by
  intro h
  let A := underlying f.val
  rcases one_tail_zero (A v) (one_fix_image f hv) h with hz | h₁
  · exact hzero (A.injective (hz.trans A.map_zero.symm))
  · exact he (A.injective (h₁.trans (one_displacement_image f).symm))

private def independentThree (u v w : W) : Prop :=
  u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ u + v ≠ w

private instance (u v w : W) : Decidable (independentThree u v w) := by
  unfold independentThree
  infer_instance

private theorem tail_image_std_independent (f : Stab s₁) :
    independentThree (tail (underlying f.val (std 2))) (tail (underlying f.val (std 3)))
      (tail (underlying f.val (std 4))) := by
  let A := underlying f.val
  change independentThree (tail (A (std 2))) (tail (A (std 3))) (tail (A (std 4)))
  have h2 := one_nonzero_tail f s₁_std_two (by decide +kernel) (by decide +kernel)
  have h3 := one_nonzero_tail f s₁_std_three (by decide +kernel) (by decide +kernel)
  have h4 := one_nonzero_tail f s₁_std_four (by decide +kernel) (by decide +kernel)
  have hsum : ∀ x y : W, x = y → x + y = 0 := by decide +kernel
  refine ⟨h2, h3, h4, ?_, ?_, ?_, ?_⟩
  · intro h
    have h₂₃ := one_nonzero_tail f (v := std 2 + std 3)
      (by simp [s₁_std_two, s₁_std_three]) (by decide +kernel) (by decide +kernel)
    rw [map_add] at h₂₃
    exact h₂₃ (hsum _ _ h)
  · intro h
    have h₂₄ := one_nonzero_tail f (v := std 2 + std 4)
      (by simp [s₁_std_two, s₁_std_four]) (by decide +kernel) (by decide +kernel)
    rw [map_add] at h₂₄
    exact h₂₄ (hsum _ _ h)
  · intro h
    have h₃₄ := one_nonzero_tail f (v := std 3 + std 4)
      (by simp [s₁_std_three, s₁_std_four]) (by decide +kernel) (by decide +kernel)
    rw [map_add] at h₃₄
    exact h₃₄ (hsum _ _ h)
  · intro h
    have h₂₃₄ := one_nonzero_tail f (v := std 2 + std 3 + std 4)
      (by simp [s₁_std_two, s₁_std_three, s₁_std_four]) (by decide +kernel) (by decide +kernel)
    rw [map_add, map_add] at h₂₃₄
    exact h₂₃₄ (hsum _ _ h)

private theorem one_fixed_ext {v w : V} (hv : s₁ v = v) (hw : s₁ w = w)
    (hhead : v 0 = w 0) (htail : tail v = tail w) : v = w := by
  funext i
  fin_cases i
  · exact hhead
  · exact (fixed_one_equal_first_coordinates v hv).trans
      (hhead.trans (fixed_one_equal_first_coordinates w hw).symm)
  · exact congrFun htail 0
  · exact congrFun htail 1
  · exact congrFun htail 2

private abbrev OneMoving := {a : V // s₁ a ≠ a}
private abbrev OneTails := {p : W × W × W // independentThree p.1 p.2.1 p.2.2}

private theorem card_stab_one_le : Nat.card (Stab s₁) ≤ 21504 := by
  let encode (f : Stab s₁) : OneMoving × OneTails × (ZMod 2 × ZMod 2 × ZMod 2) := by
    let A := underlying f.val
    have h0 : s₁ (A (std 0)) = A (std 1) := by
      simpa only [A, s₁_std_zero] using (stabilizer_commutes s₁ f (std 0)).symm
    have hmove : s₁ (A (std 0)) ≠ A (std 0) := by
      rw [h0]
      exact A.injective.ne (by decide +kernel)
    exact (⟨A (std 0), hmove⟩,
      ⟨(tail (A (std 2)), tail (A (std 3)), tail (A (std 4))), tail_image_std_independent f⟩,
      (A (std 2) 0, A (std 3) 0, A (std 4) 0))
  have he : Function.Injective encode := by
    intro f g h
    have h0 := congrArg (fun p => p.1.val) h
    have h₂ := one_fixed_ext (one_fix_image f s₁_std_two) (one_fix_image g s₁_std_two)
      (congrArg (fun p => p.2.2.1) h) (congrArg (fun p => p.2.1.val.1) h)
    have h₃ := one_fixed_ext (one_fix_image f s₁_std_three) (one_fix_image g s₁_std_three)
      (congrArg (fun p => p.2.2.2.1) h) (congrArg (fun p => p.2.1.val.2.1) h)
    have h₄ := one_fixed_ext (one_fix_image f s₁_std_four) (one_fix_image g s₁_std_four)
      (congrArg (fun p => p.2.2.2.2) h) (congrArg (fun p => p.2.1.val.2.2) h)
    apply Subtype.ext
    apply ConjAct.ofConjAct.injective
    apply Multiplicative.toAdd.injective
    apply ext_std
    intro i
    fin_cases i
    · exact h0
    · exact forced_mate f g s₁_std_zero h0
    · exact h₂
    · exact h₃
    · exact h₄
  have hm : Fintype.card OneMoving = 16 := by decide +kernel
  have ht : Fintype.card OneTails = 168 := by decide +kernel
  have hc : Nat.card (OneMoving × OneTails × (ZMod 2 × ZMod 2 × ZMod 2)) = 21504 := by
    simp [Nat.card_eq_fintype_card, hm, ht]
  exact (Nat.card_le_card_of_injective encode he).trans_eq hc

private abbrev twoComponents (v : V) : ZMod 2 × ZMod 2 := (v 0, v 2)

private theorem two_fixed_ext {v w : V} (hv : s₂ v = v) (hw : s₂ w = w)
    (hpair : twoComponents v = twoComponents w) (hlast : v 4 = w 4) : v = w := by
  have hv₁ : v 1 = v 0 := congrFun hv 0
  have hw₁ : w 1 = w 0 := congrFun hw 0
  have hv₃ : v 3 = v 2 := congrFun hv 2
  have hw₃ : w 3 = w 2 := congrFun hw 2
  have h₀ := congrArg Prod.fst hpair
  have h₂ := congrArg Prod.snd hpair
  funext i
  fin_cases i
  · exact h₀
  · exact hv₁.trans (h₀.trans hw₁.symm)
  · exact h₂
  · exact hv₃.trans (h₂.trans hw₃.symm)
  · exact hlast

private theorem two_fix_image (f : Stab s₂) {v : V} (hv : s₂ v = v) :
    s₂ (underlying f.val v) = underlying f.val v := by
  rw [← stabilizer_commutes, hv]

private theorem two_last_one (f : Stab s₂) : underlying f.val (std 4) 4 = 1 := by
  let A := underlying f.val
  have h0 : s₂ (A (std 0)) = A (std 1) := by
    simpa only [A, s₂_std_zero] using (stabilizer_commutes s₂ f (std 0)).symm
  have h2 : s₂ (A (std 2)) = A (std 3) := by
    simpa only [A, s₂_std_two] using (stabilizer_commutes s₂ f (std 2)).symm
  have hlast : ∀ v : V, (v + s₂ v) 4 = 0 := by decide +kernel
  have h₁ : A e₁ 4 = 0 := by
    have h := hlast (A (std 0))
    rwa [h0, ← A.map_add] at h
  have h₂ : A e₂ 4 = 0 := by
    have h := hlast (A (std 2))
    rwa [h2, ← A.map_add] at h
  have hf₁ := two_fix_image f (v := e₁) (by decide +kernel)
  have hf₂ := two_fix_image f (v := e₂) (by decide +kernel)
  have hf₁₂ : s₂ (A e₁ + A e₂) = A e₁ + A e₂ := by
    rw [map_add, hf₁, hf₂]
  have hne₁ : twoComponents (A e₁) ≠ 0 := by
    intro h
    have he : A e₁ = 0 := two_fixed_ext hf₁ s₂.map_zero h h₁
    exact (by decide +kernel : e₁ ≠ 0) (A.injective (he.trans A.map_zero.symm))
  have hne₂ : twoComponents (A e₂) ≠ 0 := by
    intro h
    have he : A e₂ = 0 := two_fixed_ext hf₂ s₂.map_zero h h₂
    exact (by decide +kernel : e₂ ≠ 0) (A.injective (he.trans A.map_zero.symm))
  have hne₁₂ : twoComponents (A e₁) ≠ twoComponents (A e₂) := by
    intro h
    have he := two_fixed_ext hf₁ hf₂ h (h₁.trans h₂.symm)
    exact (by decide +kernel : e₁ ≠ e₂) (A.injective he)
  have hspan : ∀ u v w : ZMod 2 × ZMod 2, u ≠ 0 → v ≠ 0 → u ≠ v →
      w = 0 ∨ w = u ∨ w = v ∨ w = u + v := by
    rintro ⟨u₁, u₂⟩ ⟨v₁, v₂⟩ ⟨w₁, w₂⟩
    revert u₁ u₂ v₁ v₂ w₁ w₂
    decide +kernel
  have hbit : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide +kernel
  rcases hbit (A (std 4) 4) with hz | hz
  · exfalso
    have hf := two_fix_image f s₂_std_four
    rcases hspan _ _ (twoComponents (A (std 4))) hne₁ hne₂ hne₁₂ with h | h | h | h
    · have he : A (std 4) = 0 := two_fixed_ext hf s₂.map_zero h hz
      exact (by decide +kernel : std 4 ≠ 0) (A.injective (he.trans A.map_zero.symm))
    · exact (by decide +kernel : std 4 ≠ e₁) (A.injective
        (two_fixed_ext hf hf₁ h (hz.trans h₁.symm)))
    · exact (by decide +kernel : std 4 ≠ e₂) (A.injective
        (two_fixed_ext hf hf₂ h (hz.trans h₂.symm)))
    · have h₁₂ : (A e₁ + A e₂) 4 = 0 := by simp only [Pi.add_apply, h₁, h₂, add_zero]
      have he := two_fixed_ext hf hf₁₂ h (hz.trans h₁₂.symm)
      rw [← A.map_add] at he
      exact (by decide +kernel : std 4 ≠ e₁ + e₂) (A.injective he)
  · exact hz

private def twoCodeGood (w : V × V) : Bool :=
  let (a, b) := w
  decide (s₂ a ≠ a ∧ s₂ b ≠ b ∧ a + s₂ a ≠ b + s₂ b)

private theorem code_two (f : Stab s₂) :
    twoCodeGood (underlying f.val (std 0), underlying f.val (std 2)) = true := by
  let A := underlying f.val
  have h0 : s₂ (A (std 0)) = A (std 1) := by
    simpa only [A, s₂_std_zero] using (stabilizer_commutes s₂ f (std 0)).symm
  have h2 : s₂ (A (std 2)) = A (std 3) := by
    simpa only [A, s₂_std_two] using (stabilizer_commutes s₂ f (std 2)).symm
  apply decide_eq_true
  change s₂ (A (std 0)) ≠ A (std 0) ∧ s₂ (A (std 2)) ≠ A (std 2) ∧
    A (std 0) + s₂ (A (std 0)) ≠ A (std 2) + s₂ (A (std 2))
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]
    exact A.injective.ne (by decide +kernel)
  · rw [h2]
    exact A.injective.ne (by decide +kernel)
  · rw [h0, h2, ← A.map_add, ← A.map_add]
    exact A.injective.ne (by decide +kernel)

private abbrev TwoMoving := {p : V × V // twoCodeGood p = true}

private theorem card_stab_two_le : Nat.card (Stab s₂) ≤ 1536 := by
  let encode (f : Stab s₂) : TwoMoving × (ZMod 2 × ZMod 2) :=
    (⟨(underlying f.val (std 0), underlying f.val (std 2)), code_two f⟩,
      twoComponents (underlying f.val (std 4)))
  have he : Function.Injective encode := by
    intro f g h
    have h0 := congrArg (fun p => p.1.val.1) h
    have h2 := congrArg (fun p => p.1.val.2) h
    have h4 := two_fixed_ext (two_fix_image f s₂_std_four) (two_fix_image g s₂_std_four)
      (congrArg Prod.snd h) ((two_last_one f).trans (two_last_one g).symm)
    apply Subtype.ext
    apply ConjAct.ofConjAct.injective
    apply Multiplicative.toAdd.injective
    apply ext_std
    intro i
    fin_cases i
    · exact h0
    · exact forced_mate f g s₂_std_zero h0
    · exact h2
    · exact forced_mate f g s₂_std_two h2
    · exact h4
  have hm : Fintype.card TwoMoving = 384 := by decide +kernel
  have hc : Nat.card (TwoMoving × (ZMod 2 × ZMod 2)) = 1536 := by
    simp [Nat.card_eq_fintype_card, hm]
  exact (Nat.card_le_card_of_injective encode he).trans_eq hc

private theorem card_binaryPermOrbitFive_mul (s : Equiv.Perm (Fin 5)) :
    Nat.card (binaryPermOrbitFive s) * Nat.card (Stab (binaryPermAut s)) = 9999360 := by
  rw [← Nat.card_prod, Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup
    (ConjAct G) (Multiplicative.ofAdd (binaryPermAut s)))]
  have h := Nat.card_congr (ConjAct.ofConjAct (G := G)).toEquiv
  rw [h, Nat.card_congr Multiplicative.toAdd, card_addAut_eq_glCard]
  decide +kernel

/-- There are at least 465 binary automorphisms conjugate to the single swap in dimension five. -/
theorem card_binarySwapOneFive_orbit_ge : 465 ≤ Nat.card (binaryPermOrbitFive binarySwapOneFive) := by
  have h := card_binaryPermOrbitFive_mul binarySwapOneFive
  have h' := Nat.mul_le_mul_left (Nat.card (binaryPermOrbitFive binarySwapOneFive)) card_stab_one_le
  rw [h] at h'
  omega

/-- There are at least 6510 binary automorphisms conjugate to the double swap in dimension five. -/
theorem card_binarySwapTwoFive_orbit_ge : 6510 ≤ Nat.card (binaryPermOrbitFive binarySwapTwoFive) := by
  have h := card_binaryPermOrbitFive_mul binarySwapTwoFive
  have h' := Nat.mul_le_mul_left (Nat.card (binaryPermOrbitFive binarySwapTwoFive)) card_stab_two_le
  rw [h] at h'
  omega

end Erdos1160.Higman
