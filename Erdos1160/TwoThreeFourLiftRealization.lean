module

public import Erdos1160.TwoThreeFourExtension
public import Erdos1160.GroupExtensionKernelCount
import Mathlib.Tactic.Group

/-!
# Admissible lift data for an abelian kernel of order four

The quotient relations restrict the two automorphisms and the two kernel
coordinates. Changing the kernel coordinates preserves the extension class.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

namespace TwoThreeFourLiftData

variable {N E Q : Type} [Group N] [Group E] [Group Q]

/-- Relations in the quotient and fixed kernel elements of the lifts. -/
structure Admissible (d : TwoThreeFourLiftData N) : Prop where
  action_sq : d.action false ^ 2 = 1
  action_cube : d.action true ^ 3 = 1
  action_fourth : (d.action false * d.action true) ^ 4 = 1
  square_fixed : d.action false d.square = d.square
  fourth_fixed : (d.action false * d.action true) d.fourth = d.fourth

/-- Lift data is realized by lifts of the chosen quotient generators. -/
def Realized (d : TwoThreeFourLiftData N) (S : GroupExtension N E Q) (a b : Q) : Prop :=
  ∃ lift : Bool → E, S.rightHom (lift false) = a ∧ S.rightHom (lift true) = b ∧
    (∀ s n, lift s * S.inl n = S.inl (d.action s n) * lift s) ∧
    lift false ^ 2 = S.inl d.square ∧ lift true ^ 3 = 1 ∧
    (lift false * lift true) ^ 4 = S.inl d.fourth

/-- Changing the kernel coordinates transports realized lift data. -/
theorem Realized.changeKernel {S : GroupExtension N E Q} {a b : Q} {d d' : TwoThreeFourLiftData N}
    (hr : d.Realized S a b) (e : N ≃* N)
    (ha : ∀ t n, e (d.action t n) = d'.action t (e n))
    (hs : e d.square = d'.square) (hf : e d.fourth = d'.fourth) :
    d'.Realized (changeKernel e.symm S) a b := by
  obtain ⟨lift, hqa, hqb, hconj, hsq, hcube, hfour⟩ := hr
  refine ⟨lift, hqa, hqb, ?_, ?_, hcube, ?_⟩
  · intro t n
    change lift t * S.inl (e.symm n) = S.inl (e.symm (d'.action t n)) * lift t
    have h := (ha t (e.symm n)).symm
    rw [e.apply_symm_apply] at h
    rw [h, e.symm_apply_apply]
    exact hconj t (e.symm n)
  · change lift false ^ 2 = S.inl (e.symm d'.square)
    rw [← hs, e.symm_apply_apply, hsq]
  · change (lift false * lift true) ^ 4 = S.inl (e.symm d'.fourth)
    rw [← hf, e.symm_apply_apply, hfour]

/-- Realized data covers an extension of the triangle quotient. -/
theorem Realized.surjects {S : GroupExtension N E Q} {a b : Q} {d : TwoThreeFourLiftData N}
    (hr : d.Realized S a b) (hgen : Subgroup.closure ({a, b} : Set Q) = ⊤) :
    ∃ f : TwoThreeFourLiftGroup d →* E, Function.Surjective f := by
  obtain ⟨lift, hqa, hqb, hconj, hsq, hcube, hfour⟩ := hr
  exact twoThreeFourLiftGroup_surjects d S.inl S.rightHom lift S.range_inl_eq_ker_rightHom
    (by rw [hqa, hqb, hgen]) hconj hsq hcube hfour

/-- When the kernel is abelian of order four, lifts of the triangle generators
can be chosen with admissible data and with the second lift of cube one. -/
theorem exists_admissible_realized [Finite N] (S : GroupExtension N E Q) (hN : Nat.card N = 4)
    (hcomm : ∀ n m : N, Commute n m) {a b : Q} (ha : a ^ 2 = 1) (hb : b ^ 3 = 1) (hab : (a * b) ^ 4 = 1) :
    ∃ d : TwoThreeFourLiftData N, d.Admissible ∧ d.Realized S a b := by
  have hinl (v : E) (hv : S.rightHom v = 1) : ∃ n : N, S.inl n = v := by
    rw [← MonoidHom.mem_range, S.range_inl_eq_ker_rightHom]
    exact MonoidHom.mem_ker.mpr hv
  obtain ⟨x, hx⟩ := S.rightHom_surjective a
  obtain ⟨z, hz⟩ := S.rightHom_surjective b
  obtain ⟨k, hk⟩ := hinl (z ^ 3) (by rw [map_pow, hz, hb])
  let y := z ^ 4
  have hy : S.rightHom y = b := by
    rw [show y = z ^ 4 from rfl, map_pow, hz, pow_succ, hb, one_mul]
  have hyp : y ^ 3 = 1 := by
    change (z ^ 4) ^ 3 = 1
    rw [← pow_mul, show 4 * 3 = 3 * 4 by rfl, pow_mul, ← hk, ← map_pow]
    have hpow := pow_card_eq_one' (x := k)
    rw [hN] at hpow
    rw [hpow, map_one]
  obtain ⟨u, hu⟩ := hinl (x ^ 2) (by rw [map_pow, hx, ha])
  obtain ⟨v, hv⟩ := hinl ((x * y) ^ 4) (by rw [map_pow, map_mul, hx, hy, hab])
  let lift : Bool → E := fun t => if t then y else x
  let d : TwoThreeFourLiftData N := ⟨fun t => S.conjAct (lift t), u, v⟩
  have htriv (n : N) : S.conjAct (S.inl n) = 1 := by
    apply MulEquiv.ext
    intro m
    apply S.inl_injective
    change S.inl (S.conjAct (S.inl n) m) = S.inl m
    rw [S.inl_conjAct_comm, ← map_mul, ← map_inv, ← map_mul, (hcomm n m).eq, mul_inv_cancel_right]
  have hfix (w : E) (n : N) (r : ℕ) (h : S.inl n = w ^ r) : S.conjAct w n = n := by
    apply S.inl_injective
    rw [S.inl_conjAct_comm, h, ((Commute.refl w).pow_right r).eq, mul_inv_cancel_right]
  have hrad : d.Admissible := by
    refine ⟨?_, ?_, ?_, hfix x u 2 hu, ?_⟩
    · change S.conjAct x ^ 2 = 1
      rw [← map_pow, ← hu, htriv]
    · change S.conjAct y ^ 3 = 1
      rw [← map_pow, hyp, map_one]
    · change (S.conjAct x * S.conjAct y) ^ 4 = 1
      rw [← map_mul, ← map_pow, ← hv, htriv]
    · change (S.conjAct x * S.conjAct y) v = v
      rw [← map_mul]
      exact hfix (x * y) v 4 hv
  refine ⟨d, hrad, lift, hx, hy, ?_, hu.symm, hyp, hv.symm⟩
  intro t n
  change lift t * S.inl n = S.inl (S.conjAct (lift t) n) * lift t
  rw [S.inl_conjAct_comm, inv_mul_cancel_right]

end TwoThreeFourLiftData

/-- A finite list of admissible lift data bounds the extension classes with
abelian kernel of order four and the given triangle quotient. -/
theorem gWith_two_three_four_extension_le {N Q I : Type} [Group N] [Finite N] [Group Q] [Finite I]
    (hN : Nat.card N = 4) (hcomm : ∀ n m : N, Commute n m) {a b : Q}
    (ha : a ^ 2 = 1) (hb : b ^ 3 = 1) (hab : (a * b) ^ 4 = 1)
    (hgen : Subgroup.closure ({a, b} : Set Q) = ⊤) (model : I → TwoThreeFourLiftData N)
    (hcover : ∀ d : TwoThreeFourLiftData N, d.Admissible → ∃ i, ∃ e : MulAut N,
      (∀ t n, e (d.action t n) = (model i).action t (e n)) ∧
      e d.square = (model i).square ∧ e d.fourth = (model i).fourth) :
    gWith (fun G => Nonempty (GroupExtension N G Q)) 96 ≤ Nat.card I := by
  classical
  let code (i : I) : FiniteGrp.{0} :=
    have : Finite (TwoThreeFourLiftGroup (model i)) := (twoThreeFourLiftGroup_finite_card_le (model i)).1
    FiniteGrp.of (TwoThreeFourLiftGroup (model i))
  have hsub : classesWith (fun G => Nonempty (GroupExtension N G Q)) 96 ⊆ Set.range (cls ∘ code) := by
    rintro _ ⟨G, ⟨hG, ⟨S⟩⟩, rfl⟩
    obtain ⟨d, hd, hr⟩ := TwoThreeFourLiftData.exists_admissible_realized S hN hcomm ha hb hab
    obtain ⟨i, e, haction, hsq, hfour⟩ := hcover d hd
    obtain ⟨f, hf⟩ := TwoThreeFourLiftData.Realized.surjects
      (TwoThreeFourLiftData.Realized.changeKernel hr e haction hsq hfour) hgen
    let : Finite (TwoThreeFourLiftGroup (model i)) := (twoThreeFourLiftGroup_finite_card_le (model i)).1
    let : Fintype (TwoThreeFourLiftGroup (model i)) := Fintype.ofFinite _
    let : Fintype G := Fintype.ofFinite _
    have hle := (twoThreeFourLiftGroup_finite_card_le (model i)).2
    have hge := Nat.card_le_card_of_surjective f hf
    have he : Fintype.card (TwoThreeFourLiftGroup (model i)) = Fintype.card G := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      rw [hN] at hle
      omega
    exact ⟨i, (cls_eq_iff (code i) G).2 ⟨MulEquiv.ofBijective f
      ((Fintype.bijective_iff_surjective_and_card f).2 ⟨hf, he⟩)⟩⟩
  exact (Set.ncard_le_ncard hsub (Set.finite_range _)).trans
    (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective)

/-- info: 'Erdos1160.TwoThreeFourLiftData.exists_admissible_realized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TwoThreeFourLiftData.exists_admissible_realized

end Erdos1160
