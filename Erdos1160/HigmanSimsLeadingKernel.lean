module

public import Erdos1160.HigmanSimsJacobiRecovery

import Erdos1160.HigmanSimsCurrentCodeBudget
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Fintype.BigOperators

meta import Mathlib.Tactic.Abel

/-!
# The ordinary Jacobi constraint on leading outside brackets
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

variable {V W T : Type*} [AddCommGroup V] [AddCommGroup W] [AddCommGroup T]

/-- The ordinary Jacobi relation for brackets of weights (1,1) and (2,1). -/
def SimsLeadingJacobi (B : V →+ V →+ W) (μ : W →+ V →+ T) : Prop :=
  ∀ x y z, μ (B x y) z + μ (B y z) x + μ (B z x) y = 0

/-- The core brackets and the selected mixed entries determine the full mixed
bracket. The remaining first-layer bracket differences lie in the kernel
of the common mixed adjoint of each core element. -/
theorem simsLeadingMixed_eq_and_outside_mem_ker {I : Type*} {s : ℕ}
    (B B' : V →+ V →+ W) (μ μ' : W →+ V →+ T) (x : Fin s → V) (a b : I → Fin s)
    (hab : ∀ j, a j < b j) (hgen : AddSubgroup.closure (Set.range fun j => B (x (a j)) (x (b j))) = ⊤)
    (hleft : ∀ k y, B (x k) y = B' (x k) y) (hright : ∀ k y, B y (x k) = B' y (x k))
    (hselected : ∀ k j, k ≤ b j → μ (B (x (a j)) (x (b j))) (x k) = μ' (B (x (a j)) (x (b j))) (x k))
    (hJ : SimsLeadingJacobi B μ) (hJ' : SimsLeadingJacobi B' μ') :
    μ = μ' ∧ ∀ h ∈ AddSubgroup.closure (Set.range x), ∀ p q, B p q - B' p q ∈ (μ.flip h).ker := by
  let δ (v : V) : W →+ T := μ.flip v - μ'.flip v
  have hdiff (p q r : V) (hpq : B p q = B' p q) (hqr : B q r = B' q r) (hrp : B r p = B' r p) :
      δ r (B p q) + δ p (B q r) + δ q (B r p) = 0 := by
    calc
      _ = (μ (B p q) r + μ (B q r) p + μ (B r p) q) -
          (μ' (B' p q) r + μ' (B' q r) p + μ' (B' r p) q) := by
        rw [← hpq, ← hqr, ← hrp]
        simp only [δ, AddMonoidHom.sub_apply, AddMonoidHom.flip_apply]
        abel
      _ = 0 := by rw [hJ, hJ', sub_self]
  have hcore (k : Fin s) (w : W) : δ (x k) w = 0 := by
    apply simsMixed_eq_zero_of_selected (fun i j => B (x i) (x j)) (fun i => δ (x i)) a b hab hgen
    · intro i j hij
      exact sub_eq_zero.mpr (hselected i j hij)
    · intro i j _
      exact hdiff _ _ _ (hleft (a j) (x (b j))) (hleft (b j) (x i)) (hleft i (x (a j)))
  have hδ (v : V) : δ v = 0 := by
    apply AddMonoidHom.eq_of_eqOn_dense hgen
    rintro _ ⟨j, rfl⟩
    have h := hdiff (x (a j)) (x (b j)) v
      (hleft (a j) (x (b j))) (hleft (b j) v) (hright (a j) v)
    simpa only [hcore, add_zero, AddMonoidHom.zero_apply] using h
  have hμ : μ = μ' := by
    ext w v
    exact sub_eq_zero.mp (DFunLike.congr_fun (hδ v) w)
  refine ⟨hμ, ?_⟩
  intro h hh p q
  have hqh : B q h = B' q h :=
    AddMonoidHom.eqOn_closure (f := B q) (g := B' q) (by rintro _ ⟨k, rfl⟩; exact hright k q) hh
  have hhp : B h p = B' h p :=
    AddMonoidHom.eqOn_closure (f := B.flip p) (g := B'.flip p) (by rintro _ ⟨k, rfl⟩; exact hleft k p) hh
  have hp := hJ p q h
  have hp' := hJ' p q h
  rw [← hμ, ← hqh, ← hhp] at hp'
  change μ (B p q - B' p q) h = 0
  rw [map_sub, AddMonoidHom.sub_apply, sub_eq_zero]
  exact add_right_cancel (add_right_cancel (hp.trans hp'.symm))

/-- A different maximizing adjoint can be chosen for each realized inner
code. A uniform kernel size bound gives one bound for the whole family. -/
theorem card_simsLeadingCode_le_of_fiberKernels {M C O A B : Type*}
    [Finite M] [Finite C] [Finite O] [Finite A] [AddCommGroup A] [AddCommGroup B]
    (inside : M → C) (outside : M → O → A) (kernelSize : ℕ)
    (φ : Set.range inside → A →+ B)
    (hinj : Function.Injective (fun x => (inside x, outside x)))
    (hker : ∀ c, Nat.card (φ c).ker ≤ kernelSize)
    (hφ : ∀ x y, inside x = inside y → ∀ j,
      φ ⟨inside x, Set.mem_range_self x⟩ (outside x j - outside y j) = 0) :
    Nat.card M ≤ Nat.card C * kernelSize ^ Nat.card O := by
  classical
  let code (x : M) : Set.range inside := ⟨inside x, Set.mem_range_self x⟩
  let : Fintype (Set.range inside) := Fintype.ofFinite _
  have hbound (c : Set.range inside) :
      Nat.card {x : M // code x = c} ≤ kernelSize ^ Nat.card O := by
    let F := {x : M // code x = c}
    have hseen : Function.Injective (fun x : F => ((), outside x.val)) := by
      intro x y h
      apply Subtype.ext
      apply hinj
      exact Prod.ext (congrArg Subtype.val (x.property.trans y.property.symm))
        (congrArg (fun c : Unit × (O → A) => c.2) h)
    have hvanish (x y : F) (j : O) : φ c (outside x.val j - outside y.val j) = 0 := by
      have hz := hφ x.val y.val (congrArg Subtype.val (x.property.trans y.property.symm)) j
      change φ (code x.val) (outside x.val j - outside y.val j) = 0 at hz
      rw [congrArg φ x.property] at hz
      exact hz
    have hc := card_simsCurrentCode_le_of_kernelDifferences (φ c) (fun _ : F => ())
      (fun x => outside x.val) hseen (fun x y _ j => hvanish x y j)
    have hpow := Nat.pow_le_pow_left (hker c) (Nat.card O)
    simpa using hc.trans (Nat.mul_le_mul_left (Nat.card Unit) hpow)
  calc
    _ = Nat.card (Σ c, {x : M // code x = c}) := (Nat.card_congr (Equiv.sigmaFiberEquiv code)).symm
    _ = ∑ c, Nat.card {x : M // code x = c} := Nat.card_sigma
    _ ≤ ∑ _c : Set.range inside, kernelSize ^ Nat.card O := Finset.sum_le_sum fun c _ => hbound c
    _ = Nat.card (Set.range inside) * kernelSize ^ Nat.card O := by
      rw [Nat.card_eq_fintype_card (α := Set.range inside)]
      simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective _ Subtype.val_injective)

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.simsLeadingMixed_eq_and_outside_mem_ker' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.simsLeadingMixed_eq_and_outside_mem_ker

/--
info: 'Erdos1160.Higman.card_simsLeadingCode_le_of_fiberKernels' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_simsLeadingCode_le_of_fiberKernels
