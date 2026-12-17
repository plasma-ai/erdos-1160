module

public import Erdos1160.SemidirectPrimePowerNormalizer
public import Erdos1160.SemidirectRelatorCount
public import Erdos1160.SemidirectSylowAction

/-!
# Binary-kernel extensions over prime-power semidirect quotients
-/

@[expose] public section

namespace Erdos1160

variable {H B : Type} [Group H] [Finite H] [Group B] [Finite B]
variable {p r s u d : ℕ} [Fact p.Prime]

/-- Exact Sylow sizes bound the odd action part of a semidirect extension chart. -/
theorem primePowerSemidirect_fixed_kernel_le_of_sylow_bound
    (N : Type) [Group N] [Finite N] (hp2 : p ≠ 2) (φ : B →* MulAut H)
    (hN : Nat.card N = 2 ^ r) (hH : Nat.card H = p ^ s) (hB : Nat.card B = 2 ^ u)
    (hd : Group.rank B ≤ d) {M : ℕ} (hM : 0 < M)
    (hS : ∀ S : Sylow p (MulAut N), Nat.card S ≤ M) :
    gWith (fun E => Nonempty (GroupExtension N E (H ⋊[φ] B)))
      (Nat.card N * Nat.card (H ⋊[φ] B)) ≤
        M ^ s * 2 ^ (d * r.choose 2) * (2 ^ r) ^ (u + 1).choose 2 := by
  classical
  let : Finite (MulAut N) :=
    Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let R : Sylow p (MulAut N) := default
  let A (a : H →* MulAut N) : Prop := a.range ≤ R.toSubgroup
  let U (a : H →* MulAut N) : Subgroup (MulAut N) := normalizerSylowTwo a.range
  obtain ⟨Y, hY, hgen⟩ := Group.rank_spec B
  let z : Y → B := Subtype.val
  have hz : Subgroup.closure (Set.range z) = ⊤ := by
    change Subgroup.closure (Set.range (Subtype.val : Y → B)) = ⊤
    rw [Subtype.range_val, hgen]
  have hNH : (Nat.card N).Coprime p := by
    rw [hN]
    exact (Nat.coprime_two_left.mpr ((Fact.out : p.Prime).odd_of_ne_two hp2)).pow_left r
  have hHpg : IsPGroup p H := IsPGroup.of_card hH
  have hBpg : IsPGroup 2 B := IsPGroup.of_card hB
  have hcardY : Nat.card Y = Group.rank B := by simpa [Nat.card_eq_fintype_card] using hY
  have hOdd : Nat.card {f : H →* MulAut N // f.range ≤ R.toSubgroup} ≤ M ^ s := by
    let : Finite (H →* R) :=
      Finite.of_injective (fun f : H →* R => (f : H → R)) DFunLike.coe_injective
    let X := {f : H →* MulAut N // f.range ≤ R.toSubgroup}
    let restrict (f : X) : H →* R := f.val.codRestrict R.toSubgroup fun h => f.property ⟨h, rfl⟩
    have hinj : Function.Injective restrict := by
      intro f g hfg
      apply Subtype.ext
      apply MonoidHom.ext
      intro x
      exact congrArg (fun f : H →* R => (f x : MulAut N)) hfg
    calc
      Nat.card X ≤ Nat.card (H →* R) := Nat.card_le_card_of_injective restrict hinj
      _ ≤ Nat.card R ^ Group.rank H := card_monoidHom_le_card_pow_rank
      _ ≤ M ^ s := (Nat.pow_le_pow_left (hS R) _).trans
        (Nat.pow_le_pow_right hM (rank_le_of_card_prime_pow H Fact.out hH))
  have hActions : Nat.card {a : (H →* MulAut N) × (Y → MulAut N) //
      A a.1 ∧ ∀ i, a.2 i ∈ U a.1} ≤ M ^ s * 2 ^ (d * r.choose 2) := by
    let : Finite (H →* MulAut N) :=
      Finite.of_injective (fun a : H →* MulAut N => (a : H → MulAut N)) DFunLike.coe_injective
    let X := {a : (H →* MulAut N) × (Y → MulAut N) // a.1.range ≤ R.toSubgroup ∧
      ∀ i, a.2 i ∈ normalizerSylowTwo a.1.range}
    let F := {f : H →* MulAut N // f.range ≤ R.toSubgroup}
    let : Fintype F := Fintype.ofFinite F
    let Z (f : F) := normalizerSylowTwo f.val.range
    let encode (a : X) : Σ f : F, Y → Z f :=
      ⟨⟨a.val.1, a.property.1⟩, fun i => ⟨a.val.2 i, a.property.2 i⟩⟩
    have hinj : Function.Injective encode := by
      intro a b hab
      apply Subtype.ext
      let forget (c : Σ f : F, Y → Z f) : (H →* MulAut N) × (Y → MulAut N) :=
        (c.1.val, fun i => (c.2 i).val)
      exact congrArg forget hab
    calc
      Nat.card X ≤ Nat.card (Σ f : F, Y → Z f) := Nat.card_le_card_of_injective encode hinj
      _ = ∑ f : F, Nat.card (Y → Z f) := Nat.card_sigma
      _ ≤ ∑ _ : F, 2 ^ (Nat.card Y * r.choose 2) := by
        refine Finset.sum_le_sum fun f _ => ?_
        rw [Nat.card_fun, mul_comm (Nat.card Y), pow_mul]
        exact Nat.pow_le_pow_left (card_normalizerSylowTwo_mulAut_le N hN f.val.range) _
      _ = Nat.card F * 2 ^ (Nat.card Y * r.choose 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card, Nat.cast_id]
      _ ≤ M ^ s * 2 ^ (d * r.choose 2) := by
        rw [hcardY]
        exact Nat.mul_le_mul hOdd (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hd))
  have hc := gWith_semidirect_extension_le_of_relator_cover φ z hz hB A U hActions
    (fun E S => by
      obtain ⟨D, L, hL, hLN, _, hLift⟩ :=
        GroupExtension.exists_semidirectSection_with_complementLift_in_two_subgroup_of_odd_pGroup
          (S := S) hNH hHpg hBpg
      let l := D.complementLift ∘ z
      obtain ⟨e, he, hl⟩ := exists_changeKernel_sylow_actions S D.normalLift L l hHpg hL hLN
        (fun i => hLift (z i)) R
      exact ⟨changeKernel e S, D.normalLift, l, D.normalLift_rightHom,
        (fun i => D.complementLift_rightHom (z i)), (fun i => D.commute (z i)), he, hl⟩)
  simpa only [hN] using hc

end Erdos1160
