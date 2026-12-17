module

public import Erdos1160.PrimeSquareSemidirectExtensionCount
import all Erdos1160.TwentyOneSmallCoreExtensions
import Erdos1160.Order10240Count

/-! # Binary kernel extensions over prime-square quotients -/

@[expose] public section

namespace Erdos1160.SquareKernel

variable {p L : ℕ} [Fact p.Prime]

def cost (L r u d : ℕ) := L ^ 2 * (2 ^ r.choose 2) ^ d * (2 ^ r) ^ (u + 1).choose 2

variable {H B : Type} [Group H] [Finite H] [Group B] [Finite B] {r u d : ℕ}

private theorem fixed_kernel (N : Type) [Group N] [Finite N] (φ : B →* MulAut H)
    (hN : Nat.card N = 2 ^ r) (hp2 : p ≠ 2) (hH : Nat.card H = p ^ 2)
    (hL : ∀ (N : Type) [Group N] [Finite N], Nat.card N = 2 ^ r →
      ∀ R : Sylow p (MulAut N), Nat.card R ≤ L)
    (hB : Nat.card B = 2 ^ u) (hd : Group.rank B ≤ d) :
    gWith (fun E => Nonempty (GroupExtension N E (H ⋊[φ] B)))
      (Nat.card N * Nat.card (H ⋊[φ] B)) ≤ cost L r u d := by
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
  have hs := hL N hN R
  let : Finite (H →* R) :=
    Finite.of_injective (fun f : H →* R => (f : H → R)) DFunLike.coe_injective
  let X := {f : H →* MulAut N // f.range ≤ R.toSubgroup}
  let restrict (f : X) := f.val.codRestrict R.toSubgroup (fun x => f.property ⟨x, rfl⟩)
  have hpos : 0 < L := Nat.card_pos.trans_le hs
  have hX : Nat.card X ≤ L ^ 2 := by
    refine (Nat.card_le_card_of_injective restrict (fun f g h => Subtype.ext (MonoidHom.ext fun x =>
      congrArg (fun t : H →* R => (t x : MulAut N)) h))).trans ?_
    exact (card_monoidHom_le_card_pow_rank H R).trans
      ((Nat.pow_le_pow_left hs _).trans (Nat.pow_le_pow_right (by positivity)
        (rank_le_of_card_prime_pow H (Fact.out : p.Prime) hH)))
  have hActions : Nat.card {a : (H →* MulAut N) × (Y → MulAut N) //
      A a.1 ∧ ∀ i, a.2 i ∈ U a.1} ≤ L ^ 2 * (2 ^ r.choose 2)^d := by
    refine (card_action_pairs_le (fun V => V ≤ R.toSubgroup) hX
      (card_normalizerSylowTwo_mulAut_le N hN)).trans ?_
    rw [hcardY]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) hd)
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
  simpa only [hN, cost] using hc

theorem fixed_quotient (φ : B →* MulAut H) (hp2 : p ≠ 2) (hH : Nat.card H = p ^ 2)
    (hL : ∀ (N : Type) [Group N] [Finite N], Nat.card N = 2 ^ r →
      ∀ R : Sylow p (MulAut N), Nat.card R ≤ L)
    (hB : Nat.card B = 2 ^ u) (hd : Group.rank B ≤ d) :
    gWith (ExtensionOfKernelOrder (2 ^ r) (H ⋊[φ] B)) (2 ^ r * (p ^ 2 * 2 ^ u)) ≤
      g (2 ^ r) * cost L r u d := by
  have hQ : Nat.card (H ⋊[φ] B) = p ^ 2 * 2 ^ u := by
    rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hH, hB]
  apply gWith_by_kernel_le (fun N E => Nonempty (GroupExtension N E (H ⋊[φ] B)))
  · rintro _ _ _ e ⟨S⟩
    exact ⟨changeKernel e S⟩
  · intro N hN
    have h := fixed_kernel N φ hN hp2 hH hL hB hd
    rwa [hN, hQ] at h

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

theorem five_sylow (hr : r ≤ 13) (N : Type) [Group N] [Finite N]
    (hN : Nat.card N = 2 ^ r) (R : Sylow 5 (MulAut N)) : Nat.card R ≤ 5 ^ (r / 4) := by
  have hR := card_sylow_mulAut_dvd_gl_prime_part (by decide : (5 : ℕ) ≠ 2)
    (IsPGroup.of_card hN) R
  have hrank := rank_le_of_card_two_pow N hN
  have hval : (Higman.glCard (Group.rank N)).factorization 5 ≤ r / 4 := by
    rw [Higman.factorization_glCard_odd_period (p := 5) (e := 4) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)]
    have hcheck : ∀ i : Fin 4, i.val.factorial.factorization 5 = 0 := by decide +kernel
    rw [hcheck ⟨Group.rank N / 4, by omega⟩, add_zero]
    omega
  exact (Nat.le_of_dvd (pow_pos (by decide : 0 < (5 : ℕ)) _) hR).trans
    (Nat.pow_le_pow_right (by decide) hval)

end Erdos1160.SquareKernel

/-- info: 'Erdos1160.SquareKernel.fixed_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SquareKernel.fixed_quotient
