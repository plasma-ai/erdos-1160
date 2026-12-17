module

public import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.GroupAction.Quotient

/-! # Fixed points with at most one Sylow subgroup per point stabilizer -/

@[expose] public section

open Subgroup MulAction Equiv

namespace Erdos1160

theorem card_sylow_mul_fixedPoints_le {A X : Type*} [Group A] [Finite A]
    [MulAction A X] [Finite X] {p : ℕ} [Fact p.Prime] (R : Sylow p A)
    (hu : ∀ (x : X) (P Q : Sylow p A), P.toSubgroup ≤ stabilizer A x →
      Q.toSubgroup ≤ stabilizer A x → P = Q) :
    Nat.card (Sylow p A) * Nat.card (fixedPoints R X) ≤ Nat.card X := by
  classical
  choose g hg using (fun S : Sylow p A => exists_smul_eq A R S)
  let f (z : Sylow p A × fixedPoints R X) : X := g z.1 • z.2.val
  have hle (z : Sylow p A × fixedPoints R X) : z.1.toSubgroup ≤ stabilizer A (f z) := by
    change z.1.toSubgroup ≤ stabilizer A (g z.1 • z.2.val)
    rw [stabilizer_smul_eq_stabilizer_map_conj]
    have he : z.1.toSubgroup = R.toSubgroup.map (MulAut.conj (g z.1)).toMonoidHom :=
      (congrArg Sylow.toSubgroup (hg z.1)).symm
    rw [he]
    apply map_mono
    exact fun v hv => mem_fixedPoints.mp z.2.property (⟨v,hv⟩ : R)
  have hi : Function.Injective f := by
    rintro ⟨P,x⟩ ⟨Q,y⟩ he
    have hQ := hle (Q,y)
    rw [← he] at hQ
    have hePQ := hu _ _ _ (hle (P,x)) hQ
    change P = Q at hePQ
    subst Q
    exact Prod.ext rfl (Subtype.ext ((MulAction.injective (g P)) he))
  simpa only [Nat.card_prod] using Nat.card_le_card_of_injective f hi

end Erdos1160
