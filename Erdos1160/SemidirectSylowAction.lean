module

public import Erdos1160.BinaryOddSylowAut
public import Erdos1160.NormalizerSylowTwo
public import Erdos1160.PrimePowerSylowAutBound
public import Erdos1160.SplitActionCount

/-!
# Normalized actions for semidirect quotient extensions
-/

@[expose] public section

open MulAction

namespace Erdos1160

/-- Put the odd action in a prescribed Sylow subgroup, then normalize the
complement actions while preserving the odd action image. -/
theorem exists_changeKernel_sylow_actions {N E Q H I : Type}
    [Group N] [Finite N] [Group E] [Group Q] [Group H]
    {p : ℕ} [Fact p.Prime] (S : GroupExtension N E Q) (α : H →* E) (K : Subgroup E)
    (l : I → E) (hp : IsPGroup p H) (hK : IsPGroup 2 K)
    (hle : K ≤ Subgroup.normalizer (α.range : Set E)) (hl : ∀ i, l i ∈ K)
    (R : Sylow p (MulAut N)) :
    ∃ e : MulAut N, ((changeKernel e S).conjAct.comp α).range ≤ R.toSubgroup ∧
      ∀ i, (changeKernel e S).conjAct (l i) ∈
        normalizerSylowTwo ((changeKernel e S).conjAct.comp α).range := by
  let : Finite (MulAut N) :=
    Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let ψ := S.conjAct.comp α
  have hψ := hp.of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective
  obtain ⟨P, hP⟩ := hψ.exists_le_sylow
  obtain ⟨e, he⟩ := exists_smul_eq (MulAut N) P R
  let S₁ := changeKernel e⁻¹ S
  have hR : (S₁.conjAct.comp α).range ≤ R.toSubgroup := by
    rintro _ ⟨h, rfl⟩
    change (changeKernel e⁻¹ S).conjAct (α h) ∈ R.toSubgroup
    rw [conjAct_changeKernel_eq, inv_inv]
    change MulAut.conj e (ψ h) ∈ (R : Set (MulAut N))
    rw [← he, Sylow.coe_smul]
    exact Set.smul_mem_smul_set (hP ⟨h, rfl⟩)
  obtain ⟨f, hImage, hLift⟩ := exists_changeKernel_normalizerSylowTwo S₁ α K l hK hle hl
  have hAct : (changeKernel (e⁻¹ * f) S).conjAct = (changeKernel f S₁).conjAct := by
    ext g n
    change (changeKernel (e⁻¹ * f) S).conjAct g n =
      (changeKernel f (changeKernel e⁻¹ S)).conjAct g n
    simp only [conjAct_changeKernel_eq, mul_inv_rev, inv_inv, mul_assoc]
  refine ⟨e⁻¹ * f, ?_, ?_⟩
  · rw [hAct, hImage]
    exact hR
  · rw [hAct, hImage]
    exact hLift

/-- The chosen two-subgroup of any action normalizer obeys the same bound. -/
theorem card_normalizerSylowTwo_mulAut_le (N : Type*) [Group N] [Finite N] {r : ℕ}
    (hN : Nat.card N = 2 ^ r) (U : Subgroup (MulAut N)) :
    Nat.card (normalizerSylowTwo U) ≤ 2 ^ (r.choose 2) := by
  let : Finite (MulAut N) :=
    Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  obtain ⟨R, hR⟩ := (isPGroup_normalizerSylowTwo U).exists_le_sylow
  exact (Nat.card_le_card_of_injective (Subgroup.inclusion hR) (Subgroup.inclusion_injective _)).trans
    (card_sylow_mulAut_prime_pow_le_choose_two hN R)

private theorem card_odd_actions_into_sylow_le {N H : Type*}
    [Group N] [Finite N] [Group H] [Finite H] {p r s : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hN : Nat.card N = 2 ^ r) (hH : Nat.card H = p ^ s)
    (R : Sylow p (MulAut N)) :
    Nat.card {f : H →* MulAut N // f.range ≤ R.toSubgroup} ≤ 2 ^ (2 * r * s) := by
  let : Finite (MulAut N) :=
    Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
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
    _ ≤ (4 ^ r) ^ s := by
      apply (Nat.pow_le_pow_left (card_sylow_odd_prime_mulAut_le_four_pow hp2 hN R) _).trans
      exact Nat.pow_le_pow_right (pow_pos (by decide) _) (rank_le_of_card_prime_pow H Fact.out hH)
    _ = 2 ^ (2 * r * s) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_mul, mul_assoc]

/-- Count normalized odd actions and complement generator actions by the
orders of the prescribed odd Sylow subgroup and the chosen two-subgroups. -/
theorem card_normal_and_complement_actions_into_sylow_le {N H I : Type*}
    [Group N] [Finite N] [Group H] [Finite H] [Finite I] {p r s : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hN : Nat.card N = 2 ^ r) (hH : Nat.card H = p ^ s)
    (R : Sylow p (MulAut N)) :
    Nat.card {a : (H →* MulAut N) × (I → MulAut N) // a.1.range ≤ R.toSubgroup ∧
      ∀ i, a.2 i ∈ normalizerSylowTwo a.1.range} ≤
      2 ^ (2 * r * s + Nat.card I * r.choose 2) := by
  classical
  let : Finite (MulAut N) :=
    Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let : Finite (H →* MulAut N) :=
    Finite.of_injective (fun a : H →* MulAut N => (a : H → MulAut N)) DFunLike.coe_injective
  let X := {a : (H →* MulAut N) × (I → MulAut N) // a.1.range ≤ R.toSubgroup ∧
    ∀ i, a.2 i ∈ normalizerSylowTwo a.1.range}
  let Y := {f : H →* MulAut N // f.range ≤ R.toSubgroup}
  let : Fintype Y := Fintype.ofFinite Y
  let Z (f : Y) := normalizerSylowTwo f.val.range
  let encode (a : X) : Σ f : Y, I → Z f :=
    ⟨⟨a.val.1, a.property.1⟩, fun i => ⟨a.val.2 i, a.property.2 i⟩⟩
  have hinj : Function.Injective encode := by
    intro a b hab
    apply Subtype.ext
    let forget (c : Σ f : Y, I → Z f) : (H →* MulAut N) × (I → MulAut N) :=
      (c.1.val, fun i => (c.2 i).val)
    exact congrArg forget hab
  calc
    Nat.card X ≤ Nat.card (Σ f : Y, I → Z f) := Nat.card_le_card_of_injective encode hinj
    _ = ∑ f : Y, Nat.card (I → Z f) := Nat.card_sigma
    _ ≤ ∑ _ : Y, 2 ^ (Nat.card I * r.choose 2) := by
      refine Finset.sum_le_sum fun f _ => ?_
      rw [Nat.card_fun, mul_comm (Nat.card I), pow_mul]
      exact Nat.pow_le_pow_left (card_normalizerSylowTwo_mulAut_le N hN f.val.range) _
    _ = Nat.card Y * 2 ^ (Nat.card I * r.choose 2) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card, Nat.cast_id]
    _ ≤ 2 ^ (2 * r * s + Nat.card I * r.choose 2) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (card_odd_actions_into_sylow_le hp2 hN hH R)

end Erdos1160

/-- info: 'Erdos1160.exists_changeKernel_sylow_actions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_changeKernel_sylow_actions

/-- info: 'Erdos1160.card_normal_and_complement_actions_into_sylow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_normal_and_complement_actions_into_sylow_le
