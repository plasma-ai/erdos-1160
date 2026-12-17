module

public import Erdos1160.SemidirectPrimePowerNormalizer
public import Erdos1160.SemidirectRelatorCount
public import Erdos1160.SemidirectSylowAction

/-!
# Binary-kernel extensions over prime-square semidirect quotients
-/

@[expose] public section

namespace Erdos1160

variable {H B : Type} [Group H] [Finite H] [Group B] [Finite B]
variable {p r u d : ℕ} [Fact p.Prime]

/-- An odd prime-square normal factor and a binary complement give an
extension bound with two odd action images, at most `d` binary action images,
and one kernel element per triangular relator of the complement. -/
theorem gWith_primeSquareSemidirect_fixed_kernel_le
    (N : Type) [Group N] [Finite N] (hp2 : p ≠ 2) (φ : B →* MulAut H)
    (hN : Nat.card N = 2 ^ r) (hH : Nat.card H = p ^ 2) (hB : Nat.card B = 2 ^ u)
    (hd : Group.rank B ≤ d) :
    gWith (fun E => Nonempty (GroupExtension N E (H ⋊[φ] B)))
      (Nat.card N * Nat.card (H ⋊[φ] B)) ≤ 2 ^ (4 * r + d * r.choose 2 + r * (u + 1).choose 2) := by
  classical
  let : Finite (MulAut N) :=
    Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let R : Sylow p (MulAut N) := default
  let A (a : H →* MulAut N) : Prop := a.range ≤ R.toSubgroup
  let U (a : H →* MulAut N) : Subgroup (MulAut N) := normalizerSylowTwo a.range
  obtain ⟨Y, hY, hgen⟩ := Group.rank_spec B
  let z : Y → B := Subtype.val
  have hz : Subgroup.closure (Set.range z) = ⊤ := by
    have he : Set.range z = (Y : Set B) := by
      ext b
      constructor
      · rintro ⟨i, rfl⟩
        exact i.property
      · intro hb
        exact ⟨⟨b, hb⟩, rfl⟩
    rw [he, hgen]
  have hNH : (Nat.card N).Coprime p := by
    rw [hN]
    exact (Nat.coprime_two_left.mpr ((Fact.out : p.Prime).odd_of_ne_two hp2)).pow_left r
  have hHpg : IsPGroup p H := IsPGroup.of_card hH
  have hBpg : IsPGroup 2 B := IsPGroup.of_card hB
  have hcardY : Nat.card Y = Group.rank B := by simpa [Nat.card_eq_fintype_card] using hY
  have hActions : Nat.card {a : (H →* MulAut N) × (Y → MulAut N) //
      A a.1 ∧ ∀ i, a.2 i ∈ U a.1} ≤ 2 ^ (4 * r + d * r.choose 2) := by
    refine (card_normal_and_complement_actions_into_sylow_le (I := Y) hp2 hN hH R).trans ?_
    rw [hcardY, show 2 * r * 2 = 4 * r by omega]
    exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (Nat.mul_le_mul_right _ hd) _)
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
  refine hc.trans_eq ?_
  rw [hN, ← pow_mul, ← pow_add]

/-- Sum the prime-square semidirect extension count over all binary kernels
of the prescribed order. -/
theorem gWith_extensionOfKernelOrder_primeSquareSemidirect_le
    (hp2 : p ≠ 2) (φ : B →* MulAut H)
    (hH : Nat.card H = p ^ 2) (hB : Nat.card B = 2 ^ u) (hd : Group.rank B ≤ d) (r : ℕ) :
    gWith (ExtensionOfKernelOrder (2 ^ r) (H ⋊[φ] B)) (2 ^ r * (p ^ 2 * 2 ^ u)) ≤
      g (2 ^ r) * 2 ^ (4 * r + d * r.choose 2 + r * (u + 1).choose 2) := by
  have hQ : Nat.card (H ⋊[φ] B) = p ^ 2 * 2 ^ u := by
    rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hH, hB]
  apply gWith_by_kernel_le (fun N E => Nonempty (GroupExtension N E (H ⋊[φ] B)))
  · rintro _ _ _ e ⟨S⟩
    exact ⟨changeKernel e S⟩
  · intro N hN
    have h := gWith_primeSquareSemidirect_fixed_kernel_le N hp2 φ hN hH hB hd
    rwa [hN, hQ] at h

end Erdos1160

/-- info: 'Erdos1160.gWith_extensionOfKernelOrder_primeSquareSemidirect_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_extensionOfKernelOrder_primeSquareSemidirect_le
