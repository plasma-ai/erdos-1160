module

public import Erdos1160.GroupExtensionKernelCount
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group

/-!
# Extension coordinates with a rotation of order five

A rotation of order five and a lift of a cyclic quotient complement give
ordered coordinates over the kernel. The two kernel actions, the
conjugation exponent, and the power of the complement lift determine the
extension group.
-/

@[expose] public section

namespace Erdos1160

/-- Marked kernel coordinates, two actions, and a complement power. -/
structure OrderFiveExtensionChart (N E : Type*) [Group N] [Group E] (d : ℕ) where
  inl : N →* E
  rotation : E
  complement : E
  rotationAction : MulAut N
  complementAction : MulAut N
  exponent : Fin 5
  defect : N
  order_rotation : orderOf rotation = 5
  order_rotationAction : orderOf rotationAction = 5
  inl_rotationAction (x : N) : inl (rotationAction x) = rotation * inl x * rotation⁻¹
  inl_complementAction (x : N) : inl (complementAction x) = complement * inl x * complement⁻¹
  conjugation : complement * rotation * complement⁻¹ = rotation ^ exponent.val
  inl_defect : inl defect = complement ^ d
  bijective_word :
    Function.Bijective (fun t : N × Fin 5 × Fin d => inl t.1 * rotation ^ t.2.1.val * complement ^ t.2.2.val)

namespace OrderFiveExtensionChart

variable {N E E' N' : Type*} [Group N] [Group E] [Group E'] [Group N'] {d : ℕ}

private def word (c : OrderFiveExtensionChart N E d) (t : N × Fin 5 × Fin d) : E :=
  c.inl t.1 * c.rotation ^ t.2.1.val * c.complement ^ t.2.2.val

private noncomputable def coordinates (c : OrderFiveExtensionChart N E d) :
    (N × Fin 5 × Fin d) ≃ E :=
  Equiv.ofBijective c.word c.bijective_word

private theorem inl_injective (c : OrderFiveExtensionChart N E d) (hd : 0 < d) :
    Function.Injective c.inl := by
  intro x y h
  let j : Fin d := ⟨0, hd⟩
  have hw : c.word (x, 0, j) = c.word (y, 0, j) := by
    simpa only [word, Fin.val_zero, j, pow_zero, mul_one] using h
  exact congrArg Prod.fst (c.bijective_word.1 hw)

private theorem pow_mul_kernel (c : OrderFiveExtensionChart N E d) (j : ℕ) (z : N) :
    c.complement ^ j * c.inl z = c.inl ((c.complementAction ^ j) z) * c.complement ^ j := by
  induction j generalizing z with
  | zero => simp
  | succ j ih =>
    have h := mul_inv_eq_iff_eq_mul.mp (c.inl_complementAction z).symm
    simp only [pow_succ, MulAut.mul_apply, mul_assoc]
    rw [h, ← mul_assoc (c.complement ^ j), ih, mul_assoc]

private theorem rotation_pow_mul_kernel (c : OrderFiveExtensionChart N E d) (i : ℕ) (z : N) :
    c.rotation ^ i * c.inl z = c.inl ((c.rotationAction ^ i) z) * c.rotation ^ i := by
  induction i generalizing z with
  | zero => simp
  | succ i ih =>
    have h := mul_inv_eq_iff_eq_mul.mp (c.inl_rotationAction z).symm
    simp only [pow_succ, MulAut.mul_apply, mul_assoc]
    rw [h, ← mul_assoc (c.rotation ^ i), ih, mul_assoc]

private theorem complement_pow_mul_rotation (c : OrderFiveExtensionChart N E d) (j : ℕ) :
    c.complement ^ j * c.rotation = c.rotation ^ (c.exponent.val ^ j) * c.complement ^ j := by
  have hconj (a : ℕ) : c.complement * c.rotation ^ a =
      c.rotation ^ (c.exponent.val * a) * c.complement := by
    have h := congrArg (fun z : E => z ^ a) c.conjugation
    rw [conj_pow, ← pow_mul] at h
    exact mul_inv_eq_iff_eq_mul.mp h
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, hconj, mul_assoc,
      pow_succ' c.exponent.val]

private theorem word_mul_kernel (c : OrderFiveExtensionChart N E d)
    (x z : N) (i : Fin 5) (j : Fin d) :
    c.word (x, i, j) * c.inl z =
      c.word (x * (c.rotationAction ^ i.val) ((c.complementAction ^ j.val) z), i, j) := by
  simp only [word, MonoidHom.map_mul]
  rw [mul_assoc, c.pow_mul_kernel]
  calc
    _ = c.inl x * (c.rotation ^ i.val * c.inl ((c.complementAction ^ j.val) z)) *
        c.complement ^ j.val := by group
    _ = _ := by
      rw [c.rotation_pow_mul_kernel]
      group

private theorem word_mul_rotation (c : OrderFiveExtensionChart N E d)
    (x : N) (i : Fin 5) (j : Fin d) :
    c.word (x, i, j) * c.rotation =
      c.word (x, ⟨(i.val + c.exponent.val ^ j.val) % 5, Nat.mod_lt _ (by decide)⟩, j) := by
  simp only [word]
  rw [mul_assoc, c.complement_pow_mul_rotation]
  calc
    _ = c.inl x * (c.rotation ^ i.val * c.rotation ^ (c.exponent.val ^ j.val)) *
        c.complement ^ j.val := by group
    _ = _ := by
      have h := pow_mod_orderOf c.rotation (i.val + c.exponent.val ^ j.val)
      rw [c.order_rotation] at h
      rw [← pow_add, h]

private theorem word_mul_complement (c : OrderFiveExtensionChart N E d)
    (x : N) (i : Fin 5) (j : Fin d) (hj : j.val + 1 < d) :
    c.word (x, i, j) * c.complement = c.word (x, i, ⟨j.val + 1, hj⟩) := by
  simp only [word, pow_succ, mul_assoc]

private theorem word_mul_complement_wrap (c : OrderFiveExtensionChart N E d)
    (hd : 0 < d) (x : N) (i : Fin 5) (j : Fin d) (hj : j.val + 1 = d) :
    c.word (x, i, j) * c.complement =
      c.word (x * (c.rotationAction ^ i.val) c.defect, i, ⟨0, hd⟩) := by
  simp only [word, pow_zero, mul_one, MonoidHom.map_mul]
  rw [mul_assoc, ← pow_succ, hj, ← c.inl_defect, mul_assoc, c.rotation_pow_mul_kernel]
  rw [← mul_assoc]

/-- Matching actions, conjugation exponent, and complement defect give
the same group. -/
theorem mulEquiv_of_same_data (c : OrderFiveExtensionChart N E d)
    (c' : OrderFiveExtensionChart N E' d) (hd : 0 < d)
    (hr : c.rotationAction = c'.rotationAction)
    (hb : c.complementAction = c'.complementAction)
    (he : c.exponent = c'.exponent) (hk : c.defect = c'.defect) :
    Nonempty (E ≃* E') := by
  classical
  let F := c.coordinates.symm.trans c'.coordinates
  have hF (x : N × Fin 5 × Fin d) : F (c.word x) = c'.word x := by
    change c'.coordinates (c.coordinates.symm (c.coordinates x)) = c'.coordinates x
    rw [Equiv.symm_apply_apply]
  have hK (x : E) (z : N) : F (x * c.inl z) = F x * c'.inl z := by
    obtain ⟨⟨u, i, j⟩, rfl⟩ := c.bijective_word.2 x
    change F (c.word (u, i, j) * c.inl z) = F (c.word (u, i, j)) * c'.inl z
    rw [c.word_mul_kernel, hF, hF, c'.word_mul_kernel, hr, hb]
  have hR (x : E) : F (x * c.rotation) = F x * c'.rotation := by
    obtain ⟨⟨u, i, j⟩, rfl⟩ := c.bijective_word.2 x
    change F (c.word (u, i, j) * c.rotation) = F (c.word (u, i, j)) * c'.rotation
    rw [c.word_mul_rotation, hF, hF, c'.word_mul_rotation, he]
  have hB (x : E) : F (x * c.complement) = F x * c'.complement := by
    obtain ⟨⟨u, i, j⟩, rfl⟩ := c.bijective_word.2 x
    change F (c.word (u, i, j) * c.complement) = F (c.word (u, i, j)) * c'.complement
    by_cases hj : j.val + 1 < d
    · rw [c.word_mul_complement u i j hj, hF, hF, c'.word_mul_complement u i j hj]
    · have hj' : j.val + 1 = d := by have := j.isLt; omega
      rw [c.word_mul_complement_wrap hd u i j hj', hF, hF,
        c'.word_mul_complement_wrap hd u i j hj', hr, hk]
  have hpow {a : E} {a' : E'} (h : ∀ x, F (x * a) = F x * a') (n : ℕ) (x : E) :
      F (x * a ^ n) = F x * a' ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ, ← mul_assoc, h, ih, mul_assoc]
  refine ⟨{ F with map_mul' := ?_ }⟩
  intro x y
  change F (x * y) = F x * F y
  obtain ⟨⟨u, i, j⟩, hy⟩ := c.bijective_word.2 y
  change c.word (u, i, j) = y at hy
  rw [← hy, hF]
  simp only [word]
  rw [← mul_assoc x, ← mul_assoc x, hpow hB, hpow hR, hK]
  group

/-- The two actions obey the same conjugation relation as the two lifts. -/
theorem action_conjugation (c : OrderFiveExtensionChart N E d) (hd : 0 < d) :
    c.complementAction * c.rotationAction * c.complementAction⁻¹ =
      c.rotationAction ^ c.exponent.val := by
  have hp (i : ℕ) (x : N) : c.inl ((c.rotationAction ^ i) x) =
      c.rotation ^ i * c.inl x * (c.rotation ^ i)⁻¹ := by
    rw [c.rotation_pow_mul_kernel, mul_inv_cancel_right]
  have hi (x : N) : c.inl (c.complementAction⁻¹ x) =
      c.complement⁻¹ * c.inl x * c.complement := by
    have h := c.inl_complementAction (c.complementAction⁻¹ x)
    rw [MulAut.apply_inv_self] at h
    rw [h]
    group
  ext x
  apply c.inl_injective hd
  rw [MulAut.mul_apply, MulAut.mul_apply, c.inl_complementAction, c.inl_rotationAction,
    hi, hp, ← c.conjugation]
  group

/-- The rotation action fixes the complement defect. -/
theorem rotationAction_defect (c : OrderFiveExtensionChart N E d) (hd : 0 < d) :
    c.rotationAction c.defect = c.defect := by
  apply c.inl_injective hd
  rw [c.inl_rotationAction, c.inl_defect]
  have hc (a : ℕ) (h : c.inl c.defect * c.rotation = c.rotation ^ a * c.inl c.defect) :
      a % 5 = 1 := by
    let i : Fin 5 := ⟨a % 5, Nat.mod_lt _ (by decide)⟩
    let j : Fin d := ⟨0, hd⟩
    have hx : c.word (c.defect, 1, j) =
        c.word ((c.rotationAction ^ i.val) c.defect, i, j) := by
      simp only [word, j, Fin.val_one, pow_zero, mul_one, pow_one]
      rw [h, ← c.rotation_pow_mul_kernel]
      change c.rotation ^ a * c.inl c.defect =
        c.rotation ^ (a % 5) * c.inl c.defect
      rw [← c.order_rotation, pow_mod_orderOf]
    exact congrArg (fun t : N × Fin 5 × Fin d => t.2.1.val) (c.bijective_word.1 hx).symm
  have he : (c.exponent.val ^ d) % 5 = 1 :=
    hc _ (c.inl_defect ▸ c.complement_pow_mul_rotation d)
  have hr : c.rotation ^ (c.exponent.val ^ d) = c.rotation := by
    rw [← pow_mod_orderOf, c.order_rotation, he, pow_one]
  have hcomm := c.complement_pow_mul_rotation d
  rw [hr] at hcomm
  rw [← hcomm, mul_inv_cancel_right]

/-- Rewrite the kernel using an isomorphic representative. -/
def changeKernel (c : OrderFiveExtensionChart N E d) (e : N' ≃* N) :
    OrderFiveExtensionChart N' E d where
  inl := c.inl.comp e.toMonoidHom
  rotation := c.rotation
  complement := c.complement
  rotationAction := e.trans (c.rotationAction.trans e.symm)
  complementAction := e.trans (c.complementAction.trans e.symm)
  exponent := c.exponent
  defect := e.symm c.defect
  order_rotation := c.order_rotation
  order_rotationAction := by
    let f : MulAut N ≃* MulAut N' :=
      { toFun := fun a => e.trans (a.trans e.symm)
        invFun := fun a => e.symm.trans (a.trans e)
        left_inv := fun a => MulEquiv.ext fun x => by simp
        right_inv := fun a => MulEquiv.ext fun x => by simp
        map_mul' := fun a b => MulEquiv.ext fun x => by simp [MulAut.mul_apply] }
    exact (orderOf_injective f.toMonoidHom f.injective c.rotationAction).trans c.order_rotationAction
  inl_rotationAction x := by simpa using c.inl_rotationAction (e x)
  inl_complementAction x := by simpa using c.inl_complementAction (e x)
  conjugation := c.conjugation
  inl_defect := by simpa using c.inl_defect
  bijective_word := c.bijective_word.comp (e.toEquiv.prodCongr (Equiv.refl _)).bijective

end OrderFiveExtensionChart

end Erdos1160
