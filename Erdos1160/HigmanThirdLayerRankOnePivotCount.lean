module

public import Erdos1160.HigmanThirdLayerRankOneCount
public import Erdos1160.BinarySpanningPivotCount
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

local notation "𝔽₂" => ZMod 2

/-- The rank-one action, an alternating normal form for some functional, and standard tail pivots. -/
def RankOneThirdLayerPivotRelators {d k : ℕ} (hk : 1 ≤ k) (t : ℕ) (c : ThirdLayerRelatorData d k) : Prop :=
  c.action = (fun i j => diagonalCommutatorPairing hk i (Pi.single j 1)) ∧
    (∃ τ : binaryOmega (Additive (AbelianKernel c.lowerSquare)) →+ 𝔽₂,
      τ (abelianKernelOmegaZ c.lowerSquare) = 1 ∧
        ∀ p : RankOneHPair d, ∃ x : binaryOmega (Additive (AbelianKernel c.lowerSquare)),
          x.val = rankOneThirdLayerCoordinateEquiv c.lowerSquare (c.coeff p.val) ∧
          rankOneThirdLayerSigma hk c.lowerSquare x.val = 0 ∧ τ x = rankOneThirdLayerValue t p) ∧
    ∃ piv : Fin (k - 1) ↪ Idx d, ∀ i (j : Fin (k - 1)),
      (c.coeff (piv i)).1 (Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd 1 j)) =
        (Pi.single i 1 : Fin (k - 1) → 𝔽₂) j

/-- Groups charted by the rank-one relators with standard tail pivots. -/
def HasRankOneThirdLayerPivotChart {k : ℕ} (d : ℕ) (hk : 1 ≤ k) (t : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ c : ThirdLayerRelatorData d k, RankOneThirdLayerPivotRelators hk t c ∧ Nonempty (ThirdLayerChart c G)

private theorem binary_add_one_of_ne : ∀ x y : 𝔽₂, x ≠ y → x + 1 = y := by decide

private theorem rankOneThirdLayerCoordinate_snd_eq {k : ℕ} {s : Fin k → 𝔽₂}
    (τ : binaryOmega (Additive (AbelianKernel s)) →+ 𝔽₂) (hz : τ (abelianKernelOmegaZ s) = 1)
    {p q : ThirdLayerCoordinate k} {x y : binaryOmega (Additive (AbelianKernel s))}
    (hx : x.val = rankOneThirdLayerCoordinateEquiv s p)
    (hy : y.val = rankOneThirdLayerCoordinateEquiv s q) (hfst : p.1 = q.1) (hτ : τ x = τ y) :
    p.2 = q.2 := by
  by_contra hn
  have hb := binary_add_one_of_ne p.2 q.2 hn
  have hxy : x + abelianKernelOmegaZ s = y := by
    apply Subtype.ext
    change x.val + (abelianKernelOmegaZ s).val = y.val
    rw [hx, hy]
    change Additive.ofMul ((abelianKernelEquivProd s).symm p * abelianKernelZ s) =
      Additive.ofMul ((abelianKernelEquivProd s).symm q)
    have hm : (abelianKernelEquivProd s).symm p * abelianKernelZ s =
        (abelianKernelEquivProd s).symm q := by
      apply (abelianKernelEquivProd s).injective
      rw [abelianKernelEquivProd_mul, Equiv.apply_symm_apply]
      change (p.1 + 0, p.2 + 1 + ∑ i, s i * p.1 i * (0 : Fin k → 𝔽₂) i) = q
      simp [hfst, hb]
    exact congrArg (fun z : AbelianKernel s => Additive.ofMul z) hm
  have h := congrArg τ hxy
  rw [map_add, hz, hτ] at h
  exact one_ne_zero (add_left_cancel (h.trans (add_zero _).symm))

private theorem card_rankOneThirdLayerFunctionals_le {k : ℕ} (s : Fin k → 𝔽₂) :
    Nat.card (binaryOmega (Additive (AbelianKernel s)) →+ 𝔽₂) ≤ 2 ^ (k + 1) := by
  let A := binaryOmega (Additive (AbelianKernel s))
  let _ : Module 𝔽₂ A := AddCommGroup.zmodModule binaryOmega_two_nsmul_eq_zero
  let _ : Module.Finite 𝔽₂ A := Module.Finite.of_finite
  have hA : Nat.card A ≤ 2 ^ (k + 1) := by
    exact (Nat.card_le_card_of_injective (fun x : A => x.val) Subtype.val_injective).trans_eq
      (card_abelianKernel s)
  calc
    _ = Nat.card (A →ₗ[𝔽₂] 𝔽₂) := Nat.card_congr (AddMonoidHom.toZModLinearMapEquiv 2).toEquiv
    _ = Nat.card A := by
      rw [Module.natCard_eq_pow_finrank (K := 𝔽₂) (V := A →ₗ[𝔽₂] 𝔽₂),
        Module.finrank_linearMap_self, ← Module.natCard_eq_pow_finrank]
    _ ≤ _ := hA

/-- On strict hyperplane pairs, the tail and the fixed functional determine the other two bits. -/
theorem gWith_rankOneThirdLayerPivotChart_le {d k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    gWith (HasRankOneThirdLayerPivotChart d hk t) (2 ^ ((k + 1) + d)) ≤
      2 ^ k * (2 ^ (k + 1) *
        (((d * (d + 1) / 2) ^ (k - 1) * 2 ^ ((k - 1) * (d * (d + 1) / 2 - (k - 1)))) *
          2 ^ (2 * (d * (d + 1) / 2 - (d - 1).choose 2)))) := by
  classical
  let X := {c : ThirdLayerRelatorData d k // RankOneThirdLayerPivotRelators hk t c}
  let Λ (s : Fin k → 𝔽₂) := binaryOmega (Additive (AbelianKernel s)) →+ 𝔽₂
  let T := {b : Idx d → Fin (k - 1) → 𝔽₂ //
    ∃ piv : Fin (k - 1) ↪ Idx d, ∀ i, b (piv i) = Pi.single i 1}
  let R := {p : Idx d // ¬ (p.val.1 < p.val.2 ∧ 0 < p.val.1.val)}
  let E := R → 𝔽₂ × 𝔽₂
  let eIdx := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  let encodeTail (c : X) : T :=
    ⟨fun p i => (c.val.coeff p).1 (Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd 1 i)), by
      obtain ⟨piv, hpiv⟩ := c.property.2.2
      exact ⟨piv, fun i => funext (hpiv i)⟩⟩
  let encodeOther (c : X) : E := fun p => ((c.val.coeff p).1 ⟨0, hk⟩, (c.val.coeff p).2)
  let encode (c : X) : Σ s, Λ s × T × E :=
    ⟨c.val.lowerSquare, c.property.2.1.choose, encodeTail c, encodeOther c⟩
  have hinj : Function.Injective encode := by
    rintro ⟨⟨a, s, act⟩, ha⟩ ⟨⟨b, s', act'⟩, hb⟩ he
    have hs : s = s' := congrArg Sigma.fst he
    subst s'
    let A : X := ⟨⟨a, s, act⟩, ha⟩
    let B : X := ⟨⟨b, s, act'⟩, hb⟩
    have hv : (ha.2.1.choose, encodeTail A, encodeOther A) =
        (hb.2.1.choose, encodeTail B, encodeOther B) := eq_of_heq (Sigma.mk.inj_iff.mp he).2
    have hτ : ha.2.1.choose = hb.2.1.choose := congrArg (fun v : Λ s × T × E => v.1) hv
    have htail := congrArg (fun v : Λ s × T × E => v.2.1.val) hv
    have hother : encodeOther A = encodeOther B := congrArg (fun v : Λ s × T × E => v.2.2) hv
    have hact : act = act' := ha.1.trans hb.1.symm
    have hcoeff : a = b := by
      funext p
      have hleading : (a p).1 ⟨0, hk⟩ = (b p).1 ⟨0, hk⟩ := by
        by_cases hp : p.val.1 < p.val.2 ∧ 0 < p.val.1.val
        · obtain ⟨x, hx, hσx, _⟩ := ha.2.1.choose_spec.2 ⟨p, hp⟩
          obtain ⟨y, hy, hσy, _⟩ := hb.2.1.choose_spec.2 ⟨p, hp⟩
          rw [hx] at hσx
          rw [hy] at hσy
          exact hσx.trans hσy.symm
        · exact congrArg Prod.fst (congrFun hother ⟨p, hp⟩)
      have hfirst : (a p).1 = (b p).1 := by
        funext j
        obtain ⟨i, rfl⟩ := eIdx.surjective j
        cases i with
        | inl i =>
          have hleft : eIdx (Sum.inl i) = (⟨0, hk⟩ : Fin k) := by
            have hi : i = 0 := Subsingleton.elim i 0
            subst i
            rfl
          rw [hleft]
          exact hleading
        | inr i =>
          have hright : eIdx (Sum.inr i) =
              Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd 1 i) := rfl
          rw [hright]
          exact congrFun (congrFun htail p) i
      apply Prod.ext hfirst
      by_cases hp : p.val.1 < p.val.2 ∧ 0 < p.val.1.val
      · obtain ⟨x, hx, _, hτx⟩ := ha.2.1.choose_spec.2 ⟨p, hp⟩
        obtain ⟨y, hy, _, hτy⟩ := hb.2.1.choose_spec.2 ⟨p, hp⟩
        have hτxy := hτx.trans (hτy.symm.trans (congrArg (fun τ : Λ s => τ y) hτ.symm))
        exact rankOneThirdLayerCoordinate_snd_eq _ ha.2.1.choose_spec.1 hx hy hfirst hτxy
      · exact congrArg (fun q : 𝔽₂ × 𝔽₂ => q.2) (congrFun hother ⟨p, hp⟩)
    cases hcoeff
    cases hact
    rfl
  let M := (d * (d + 1) / 2) ^ (k - 1) * 2 ^ ((k - 1) * (d * (d + 1) / 2 - (k - 1)))
  let N := 2 ^ (2 * (d * (d + 1) / 2 - (d - 1).choose 2))
  have htailCard : Nat.card T ≤ M := by
    have hIdx : Nat.card (Idx d) = d * (d + 1) / 2 :=
      (Nat.card_eq_fintype_card (α := Idx d)).trans (card_idx d)
    simpa only [T, M, hIdx] using (card_binary_pivot_tables_exists_le (I := Idx d) (m := k - 1))
  have hotherCard : Nat.card E = N := by
    have hR : Nat.card R = d * (d + 1) / 2 - (d - 1).choose 2 := by
      rw [Nat.card_eq_fintype_card]
      exact (Fintype.card_subtype_compl _).trans (by rw [card_idx, card_rankOneHPair])
    change Nat.card (R → 𝔽₂ × 𝔽₂) = _
    rw [Nat.card_fun, Nat.card_prod, Nat.card_zmod, hR, show (2 : ℕ) * 2 = 2 ^ 2 by decide, ← pow_mul]
  let _ (s : Fin k → 𝔽₂) : Finite (Λ s) := Finite.of_injective
    (fun f : Λ s => (f : binaryOmega (Additive (AbelianKernel s)) → 𝔽₂)) DFunLike.coe_injective
  have hcount (s : Fin k → 𝔽₂) : Nat.card (Λ s × T × E) ≤ 2 ^ (k + 1) * (M * N) := by
    rw [Nat.card_prod, Nat.card_prod, hotherCard]
    exact Nat.mul_le_mul (card_rankOneThirdLayerFunctionals_le s) (Nat.mul_le_mul_right _ htailCard)
  calc
    _ ≤ Nat.card X := gWith_thirdLayerChart_le (RankOneThirdLayerPivotRelators hk t)
    _ ≤ Nat.card (Σ s, Λ s × T × E) := Nat.card_le_card_of_injective encode hinj
    _ = ∑ s, Nat.card (Λ s × T × E) := Nat.card_sigma
    _ ≤ ∑ _s : Fin k → 𝔽₂, 2 ^ (k + 1) * (M * N) := Finset.sum_le_sum fun s _ => hcount s
    _ = _ := by simp [ZMod.card, M, N]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_rankOneThirdLayerPivotChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_rankOneThirdLayerPivotChart_le
