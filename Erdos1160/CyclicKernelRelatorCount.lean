module

public import Erdos1160.BinaryExtensionRelatorChart
import all Erdos1160.PrimeGroupCode

/-!
# Extension counts with binary action defects and restricted commutator fibers
-/

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped BigOperators

namespace Erdos1160

/-- The change in a kernel element under one lifted conjugation action. -/
def kernelActionDefect {N : Type*} [Group N] (a : MulAut N) (u : N) : N :=
  a u * u⁻¹

/-- The map on a kernel element determined by its square and its action defect. -/
def kernelTwistedSquare {N : Type*} [Group N] (a : MulAut N) (u : N) : N :=
  u ^ 2 * kernelActionDefect a u

/-- A common binary defect and bounds on all the twisted-square fibers. -/
abbrev CyclicKernelActionTuple (N : Type*) [Group N] (d k : ℕ) :=
  {p : N × (Fin d → MulAut N) //
    (∀ i u, kernelActionDefect (p.2 i) u = 1 ∨ kernelActionDefect (p.2 i) u = p.1) ∧
    ∀ i b, Nat.card {u : N // kernelTwistedSquare (p.2 i) u = b} ≤ 2 ^ k}

/-- Each action is determined by its binary defects on a generating tuple. -/
private theorem card_cyclicKernelActionTuple_le {N : Type*} [Group N] [Finite N] {d k : ℕ}
    (y : Fin k → N) (hy : closure (Set.range y) = ⊤) :
    Nat.card (CyclicKernelActionTuple N d k) ≤ Nat.card N * (2 ^ k) ^ d := by
  classical
  let U := CyclicKernelActionTuple N d k
  let f (p : U) : N × (Fin d → Fin k → Bool) :=
    (p.val.1, fun i j => decide (kernelActionDefect (p.val.2 i) (y j) = 1))
  have hf : Function.Injective f := by
    intro p q h
    have hz : p.val.1 = q.val.1 := congrArg (fun v : N × (Fin d → Fin k → Bool) => v.1) h
    have hbits := congrArg (fun v : N × (Fin d → Fin k → Bool) => v.2) h
    apply Subtype.ext
    apply Prod.ext hz
    funext i
    apply MulEquiv.toMonoidHom_injective
    apply MonoidHom.eq_of_eqOn_dense hy
    rintro _ ⟨j, rfl⟩
    have hj := congrFun (congrFun hbits i) j
    change decide (kernelActionDefect (p.val.2 i) (y j) = 1) =
      decide (kernelActionDefect (q.val.2 i) (y j) = 1) at hj
    have he : kernelActionDefect (p.val.2 i) (y j) = kernelActionDefect (q.val.2 i) (y j) := by
      by_cases hp : kernelActionDefect (p.val.2 i) (y j) = 1
      · have hq := of_decide_eq_true (hj.symm.trans (decide_eq_true hp))
        exact hp.trans hq.symm
      · have hq : kernelActionDefect (q.val.2 i) (y j) ≠ 1 := fun hq =>
          hp (of_decide_eq_true (hj.trans (decide_eq_true hq)))
        exact ((p.property.1 i (y j)).resolve_left hp).trans
          (hz.trans ((q.property.1 i (y j)).resolve_left hq).symm)
    change p.val.2 i (y j) = q.val.2 i (y j)
    exact mul_right_cancel he
  calc
    _ ≤ Nat.card (N × (Fin d → Fin k → Bool)) := Nat.card_le_card_of_injective f hf
    _ = _ := by
      rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin,
        Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]

/-- Once actions and squares are fixed, each strict commutator lies in a
specified twisted-square fiber. -/
abbrev CyclicKernelRelatorCode (N : Type*) [Group N] (d k : ℕ) :=
  Σ (p : CyclicKernelActionTuple N d k × (Fin d → N)),
    (i : Fin d) → (j : Fin i.val) →
      {u : N // kernelTwistedSquare (p.1.val.2 i) u =
        kernelActionDefect (p.1.val.2 (Fin.castLE i.isLt.le j)) (p.2 i)}

/-- Forget the restrictions on the relator entries to recover the chart data. -/
def CyclicKernelRelatorCode.data {N : Type*} [Group N] {d k : ℕ} (c : CyclicKernelRelatorCode N d k) :
    BinaryExtensionRelatorData N d :=
  ⟨c.1.1.val.2, c.1.2, fun i j => (c.2 i j).val⟩

private theorem card_cyclicKernelRelatorCode_le {N : Type*} [Group N] [Finite N] {d k : ℕ}
    (y : Fin k → N) (hy : closure (Set.range y) = ⊤) :
    Nat.card (CyclicKernelRelatorCode N d k) ≤
      (Nat.card N * (2 ^ k) ^ d * (Nat.card N) ^ d) * (2 ^ k) ^ d.choose 2 := by
  classical
  let A := CyclicKernelActionTuple N d k × (Fin d → N)
  let F (a : A) := (i : Fin d) → (j : Fin i.val) →
    {u : N // kernelTwistedSquare (a.1.val.2 i) u =
      kernelActionDefect (a.1.val.2 (Fin.castLE i.isLt.le j)) (a.2 i)}
  have hF (a : A) : Nat.card (F a) ≤ (2 ^ k) ^ d.choose 2 := by
    unfold F
    rw [Nat.card_pi]
    calc
      _ ≤ ∏ i : Fin d, (2 ^ k) ^ i.val := by
        apply Finset.prod_le_prod
        intro i _
        rw [Nat.card_pi]
        calc
          _ ≤ ∏ _j : Fin i.val, 2 ^ k := Finset.prod_le_prod fun _ _ => a.1.property.2 i _
          _ = _ := by simp
      _ = _ := by rw [Finset.prod_pow_eq_pow_sum, PrimePresentation.sum_fin_val]
  have hA : Nat.card A ≤ Nat.card N * (2 ^ k) ^ d * (Nat.card N) ^ d := by
    unfold A
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin]
    exact Nat.mul_le_mul_right _ (card_cyclicKernelActionTuple_le y hy)
  let _ : Fintype A := Fintype.ofFinite _
  calc
    _ = ∑ a : A, Nat.card (F a) := Nat.card_sigma
    _ ≤ ∑ _a : A, (2 ^ k) ^ d.choose 2 := Finset.sum_le_sum fun a _ => hF a
    _ = Nat.card A * (2 ^ k) ^ d.choose 2 := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_right _ hA

/-- The marked involution, action evaluations, square values and commutator fibers
bound the actual classes charted by these extensions. -/
theorem gWith_cyclicKernelRelatorCharts_le {N : Type*} [Group N] [Finite N] {d k n : ℕ}
    (y : Fin k → N) (hy : closure (Set.range y) = ⊤) :
    gWith (fun G => ∃ c : CyclicKernelRelatorCode N d k,
      Nonempty (BinaryExtensionRelatorChart c.data G)) n ≤
      (Nat.card N * (2 ^ k) ^ d * (Nat.card N) ^ d) * (2 ^ k) ^ d.choose 2 :=
  (gWith_binaryExtensionRelatorChart_le CyclicKernelRelatorCode.data).trans
    (card_cyclicKernelRelatorCode_le y hy)

end Erdos1160

/-- info: 'Erdos1160.gWith_cyclicKernelRelatorCharts_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_cyclicKernelRelatorCharts_le
