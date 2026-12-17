module

public import Erdos1160.TernaryDisplacementPlaneCount

/-! # Conjugacy of dihedral actions on the one-plane displacement models -/

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 100

namespace Erdos1160

private abbrev D := DihedralGroup 3

private abbrev rot : D := .r 1

private abbrev ref : D := .sr 0

private theorem plane_relations {M : Type*} [Group M] (φ : D →* MulAut M) (x : M) :
    φ rot (φ rot (φ rot x)) = x ∧ φ ref (φ ref x) = x ∧
    φ ref (φ rot x) = φ rot (φ rot (φ ref x)) := by
  have h₁ : rot * (rot * rot) = 1 := by decide
  have h₂ : ref * ref = 1 := by decide
  have h₃ : ref * rot = rot * (rot * ref) := by decide
  simpa only [map_mul, map_one, MulAut.mul_apply, MulAut.one_apply] using
    And.intro (congrArg (fun g => φ g x) h₁)
      (And.intro (congrArg (fun g => φ g x) h₂) (congrArg (fun g => φ g x) h₃))

private theorem plane_intertwine {M : Type*} [Group M] (φ ψ : D →* MulAut M)
    (e : MulAut M) (hr : ∀ x, e (φ rot x) = ψ rot (e x))
    (hs : ∀ x, e (φ ref x) = ψ ref (e x)) : ∀ g x, e (φ g x) = ψ g (e x) := by
  have hp (i : ℕ) (x : M) : e (φ (rot ^ i) x) = ψ (rot ^ i) (e x) := by
    induction i generalizing x with
    | zero => simp
    | succ i ih => simp only [pow_succ, map_mul, MulAut.mul_apply, ih, hr]
  have ha (i : ZMod 3) (x : M) : e (φ (.r i) x) = ψ (.r i) (e x) := by
    simpa only [rot, DihedralGroup.r_one_pow, ZMod.natCast_zmod_val] using hp i.val x
  rintro (i | i) x
  · exact ha i x
  · have hh : DihedralGroup.sr i = ref * .r i := by simp only [ref, DihedralGroup.sr_mul_r, zero_add]
    simp only [hh, map_mul, MulAut.mul_apply, hs, ha]

private theorem plane_conjugacy_of_canonical {M : Type*} [Group M] (R S : M → M)
    (hc : ∀ φ : D →* MulAut M, orderOf (φ rot) = 3 → ∃ e : MulAut M,
      (∀ x, e (φ rot x) = R (e x)) ∧ ∀ x, e (φ ref x) = S (e x))
    (φ ψ : D →* MulAut M) (hφ : orderOf (φ rot) = 3) (hψ : orderOf (ψ rot) = 3) :
    ∃ e : MulAut M, ∀ g x, e (φ g x) = ψ g (e x) := by
  obtain ⟨f, hf, hf'⟩ := hc φ hφ
  obtain ⟨k, hk, hk'⟩ := hc ψ hψ
  refine ⟨f.trans k.symm, plane_intertwine φ ψ _ (fun x => k.injective ?_) (fun x => k.injective ?_)⟩
  · simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply, hf, hk]
  · simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply, hf', hk']

/-- A pair of generator images describes each model automorphism. Checking the dihedral relations
on pairs therefore suffices to conjugate the entire action to a fixed pair of maps. -/
private theorem plane_canonical_of_generator_images {M : Type*} [Group M] [Finite M]
    (a b : M) (act : M → M → M → M) (good : M → M → Prop) (R S : M → M)
    (rep : ∀ (e : MulAut M) x, e x = act (e a) (e b) x)
    (valid : ∀ u v, (∀ x y, act u v x = act u v y → x = y) → good u v)
    (realize : ∀ u v, good u v →
      (∀ x y, act u v (x * y) = act u v x * act u v y) ∧
      (∀ x y, act u v x = act u v y → x = y))
    (classify : ∀ u v, good u v → ∀ w t, good w t →
      let r := act u v
      let s := act w t
      (u ≠ a ∨ v ≠ b) →
      (∀ x, r (r (r x)) = x ∧ s (s x) = x ∧ s (r x) = r (r (s x))) →
      ∃ i j, good i j ∧ ∀ x, act i j (r x) = R (act i j x) ∧ act i j (s x) = S (act i j x))
    (φ : D →* MulAut M) (hφ : orderOf (φ rot) = 3) : ∃ e : MulAut M,
      (∀ x, e (φ rot x) = R (e x)) ∧ ∀ x, e (φ ref x) = S (e x) := by
  have hg (e : MulAut M) : good (e a) (e b) :=
    valid _ _ fun x y h => e.injective (by simpa only [← rep] using h)
  have hmove : φ rot a ≠ a ∨ φ rot b ≠ b := by
    by_contra! h
    have he : φ rot = 1 := by
      ext x
      rw [rep (φ rot), h.1, h.2]
      exact (rep (1 : MulAut M) x).symm
    simp [he] at hφ
  obtain ⟨i, j, hgij, h⟩ := classify _ _ (hg (φ rot)) _ _ (hg (φ ref)) hmove
    (fun x => by simpa only [← rep] using plane_relations φ x)
  obtain ⟨hm, hi⟩ := realize i j hgij
  have hinj : Function.Injective (act i j) := fun _ _ => hi _ _
  let e : MulAut M := { Equiv.ofBijective (act i j) ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩ with
                         map_mul' := hm }
  refine ⟨e, fun x => ?_, fun x => ?_⟩
  · change act i j (φ rot x) = R (act i j x)
    simpa only [← rep] using (h x).1
  · change act i j (φ ref x) = S (act i j x)
    simpa only [← rep] using (h x).2

private abbrev V := Multiplicative (Fin 2 → ZMod 2)

private abbrev Q := QuaternionGroup 2

private def va : V := Multiplicative.ofAdd ![1, 0]

private def vb : V := Multiplicative.ofAdd ![0, 1]

private def binaryMap (u v x : V) : V := u ^ (Multiplicative.toAdd x 0).val * v ^ (Multiplicative.toAdd x 1).val

private theorem binary_generator_images (e : MulAut V) (x : V) : e x = binaryMap (e va) (e vb) x := by
  have h : ∀ x : V, binaryMap va vb x = x := by decide +kernel
  conv_lhs => rw [← h x]
  simp only [binaryMap, map_mul, map_pow]

private def quaternionMap (u v : Q) : Q → Q
  | .a i => u ^ i.val
  | .xa i => v * u ^ i.val

private theorem quaternion_generator_images (e : MulAut Q) (x : Q) : e x = quaternionMap (e (.a 1)) (e (.xa 0)) x := by
  cases x with
  | a i =>
    have h := congrArg e (QuaternionGroup.a_one_pow (n := 2) i.val)
    simpa only [map_pow, ZMod.natCast_zmod_val, quaternionMap] using h.symm
  | xa i =>
    have h : QuaternionGroup.xa i = (.xa 0 : Q) * (.a 1 : Q) ^ i.val := by
      simp only [QuaternionGroup.a_one_pow, ZMod.natCast_zmod_val, QuaternionGroup.xa_mul_a, zero_add]
    conv_lhs => rw [h]
    simp only [quaternionMap, map_mul, map_pow]

private def binaryBasis (u v : V) := u ≠ 1 ∧ v ≠ 1 ∧ u ≠ v

private instance (u v : V) : Decidable (binaryBasis u v) := by unfold binaryBasis; infer_instance

private def quaternionBasis (u v : Q) := u ^ 2 = QuaternionGroup.a 2 ∧ v ^ 2 = QuaternionGroup.a 2 ∧
  u ≠ v ∧ u ≠ v⁻¹

private instance (u v : Q) : Decidable (quaternionBasis u v) := by unfold quaternionBasis; infer_instance

/-- All dihedral actions on the binary plane whose rotation has order three
are conjugate by an automorphism of the plane. -/
theorem dihedral_plane_actions_conjugate_binary
    (φ ψ : DihedralGroup 3 →* MulAut (Multiplicative (Fin 2 → ZMod 2)))
    (hφ : orderOf (φ (.r 1)) = 3) (hψ : orderOf (ψ (.r 1)) = 3) :
    ∃ e : MulAut (Multiplicative (Fin 2 → ZMod 2)), ∀ g x, e (φ g x) = ψ g (e x) := by
  apply plane_conjugacy_of_canonical (binaryMap vb (va * vb)) (binaryMap vb va) _ φ ψ hφ hψ
  apply plane_canonical_of_generator_images va vb binaryMap binaryBasis _ _ binary_generator_images
  all_goals decide +kernel

/-- All dihedral actions on the quaternion group of order eight whose rotation
has order three are conjugate by an automorphism of the quaternion group. -/
theorem dihedral_plane_actions_conjugate_quaternion
    (φ ψ : DihedralGroup 3 →* MulAut (QuaternionGroup 2))
    (hφ : orderOf (φ (.r 1)) = 3) (hψ : orderOf (ψ (.r 1)) = 3) :
    ∃ e : MulAut (QuaternionGroup 2), ∀ g x, e (φ g x) = ψ g (e x) := by
  apply plane_conjugacy_of_canonical (quaternionMap (.xa 0) (.xa 1)) (quaternionMap (.a 3) (.xa 3)) _ φ ψ hφ hψ
  apply plane_canonical_of_generator_images (.a 1) (.xa 0) quaternionMap quaternionBasis _ _ quaternion_generator_images
  all_goals decide +kernel

end Erdos1160

/-- info: 'Erdos1160.dihedral_plane_actions_conjugate_binary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.dihedral_plane_actions_conjugate_binary

/-- info: 'Erdos1160.dihedral_plane_actions_conjugate_quaternion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.dihedral_plane_actions_conjugate_quaternion
