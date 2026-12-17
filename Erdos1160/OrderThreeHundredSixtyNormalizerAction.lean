module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Conjugacy of order-thirty-six normalizer actions on ten points

The fixed point leaves a transitive action on nine points. Its stabilizers
are Sylow two subgroups, so an abstract normalizer isomorphism can align
the stabilizers and hence the permutation actions.
-/

@[expose] public section

open MulAction Equiv

namespace Erdos1160

/-- The permutation subgroup fixes one point and is transitive on the other nine. -/
def Order360NormalizerAction (N : Subgroup (Perm (Fin 10))) : Prop :=
  ∃ a b : Fin 10, b ≠ a ∧ (∀ n ∈ N, n a = a) ∧ (∀ c ≠ a, ∃ n ∈ N, n b = c)

private theorem order360_stabilizer_index {N : Subgroup (Perm (Fin 10))} {a b : Fin 10} (hb : b ≠ a)
    (hfix : ∀ n ∈ N, n a = a) (htrans : ∀ c ≠ a, ∃ n ∈ N, n b = c) :
    (stabilizer N b).index = 9 := by
  have he : orbit N b = ({a} : Set (Fin 10))ᶜ := by
    ext x
    rw [mem_orbit_iff]
    change (∃ n : N, (n : Perm (Fin 10)) b = x) ↔ x ≠ a
    constructor
    · rintro ⟨n, rfl⟩ h
      exact hb (n.val.injective (h.trans (hfix n.val n.property).symm))
    · intro h
      obtain ⟨n, hn, rfl⟩ := htrans x h
      exact ⟨⟨n, hn⟩, rfl⟩
  rw [index_stabilizer, he, Set.ncard_compl, Set.ncard_singleton, Nat.card_fin]

private theorem order360_stabilizer_isomorphism {N N' : Subgroup (Perm (Fin 10))} (hN : Nat.card N = 36)
    (e : N ≃* N') {b b' : Fin 10} (hI : (stabilizer N b).index = 9)
    (hI' : (stabilizer N' b').index = 9) :
    ∃ f : N ≃* N', (stabilizer N b).map f.toMonoidHom = stabilizer N' b' := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := stabilizer N b
  let L := stabilizer N' b'
  have hN' := (Nat.card_congr e.toEquiv).symm.trans hN
  have hK : Nat.card K = 4 := by
    have h := K.card_mul_index
    rw [hI, hN] at h
    omega
  have hL : Nat.card L = 4 := by
    have h := L.card_mul_index
    rw [hI', hN'] at h
    omega
  let P : Sylow 2 N := (IsPGroup.of_card (n := 2) hK).toSylow (by rw [hI]; decide)
  let Q : Sylow 2 N' := (IsPGroup.of_card (n := 2) hL).toSylow (by rw [hI']; decide)
  let P' := P.mapSurjective (f := e.toMonoidHom) e.surjective
  obtain ⟨g, hg⟩ := exists_smul_eq N' P' Q
  refine ⟨e.trans (MulAut.conj g), ?_⟩
  have h := congrArg Sylow.toSubgroup hg
  change (K.map e.toMonoidHom).map (MulAut.conj g).toMonoidHom = L at h
  rw [Subgroup.map_map] at h
  exact h

/-- Isomorphic order-thirty-six normalizers with this action are conjugate in
`Perm (Fin 10)`. -/
theorem order360_normalizer_action_conjugate (N N' : Subgroup (Perm (Fin 10)))
    (hN : Nat.card N = 36) (h₁ : Order360NormalizerAction N) (h₂ : Order360NormalizerAction N')
    (e : N ≃* N') : ∃ z : Perm (Fin 10), N.map (MulAut.conj z).toMonoidHom = N' := by
  classical
  obtain ⟨a, b, hb, hfix, htrans⟩ := h₁
  obtain ⟨a', b', hb', hfix', htrans'⟩ := h₂
  obtain ⟨f, hf⟩ := order360_stabilizer_isomorphism hN e
    (order360_stabilizer_index hb hfix htrans) (order360_stabilizer_index hb' hfix' htrans')
  have hstab (n : N) : n.val b = b ↔ (f n).val b' = b' := by
    change n ∈ stabilizer N b ↔ f n ∈ stabilizer N' b'
    constructor
    · intro hn
      rw [← hf]
      exact Subgroup.mem_map.mpr ⟨n, hn, rfl⟩
    · intro hn
      rw [← hf] at hn
      obtain ⟨m, hm, he⟩ := Subgroup.mem_map.mp hn
      exact f.injective he ▸ hm
  have hchoose (x : Fin 10) (hx : x ≠ a) : ∃ n : N, n.val b = x := by
    obtain ⟨n, hn, he⟩ := htrans x hx
    exact ⟨⟨n, hn⟩, he⟩
  let r (x : Fin 10) : N := if hx : x ≠ a then (hchoose x hx).choose else 1
  have hr {x : Fin 10} (hx : x ≠ a) : (r x).val b = x := by
    simpa only [r, dite_eq_left hx] using (hchoose x hx).choose_spec
  let z0 (x : Fin 10) := if x = a then a' else (f (r x)).val b'
  have hz0a : z0 a = a' := by simp [z0]
  have hz0ne {x : Fin 10} (hx : x ≠ a) : z0 x ≠ a' := by
    rw [show z0 x = (f (r x)).val b' from ite_eq_right hx]
    intro he
    exact hb' ((f (r x)).val.injective (he.trans (hfix' _ (f (r x)).property).symm))
  have hz0formula (n : N) : z0 (n.val b) = (f n).val b' := by
    let x := n.val b
    have hx : x ≠ a := fun h => hb (n.val.injective (h.trans (hfix n.val n.property).symm))
    have hs : ((r x)⁻¹ * n : N).val b = b := by
      change (r x).val.symm x = b
      calc
        (r x).val.symm x = (r x).val.symm ((r x).val b) := congrArg (r x).val.symm (hr hx).symm
        _ = b := (r x).val.symm_apply_apply b
    have hh := (hstab ((r x)⁻¹ * n)).mp hs
    rw [map_mul, map_inv] at hh
    change (f (r x)).val.symm ((f n).val b') = b' at hh
    have he := congrArg (f (r x)).val hh
    rw [Equiv.apply_symm_apply] at he
    exact (ite_eq_right hx).trans he.symm
  have hiz : Function.Injective z0 := by
    intro x y he
    by_cases hx : x = a
    · subst x
      by_contra hy
      exact hz0ne (Ne.symm hy) (he.symm.trans hz0a)
    · have hy : y ≠ a := by
        intro h
        subst y
        exact hz0ne hx (he.trans hz0a)
      have hfxy : (f (r x)).val b' = (f (r y)).val b' := by
        simpa only [z0, ite_eq_right hx, ite_eq_right hy] using he
      have hyfix : (f ((r x)⁻¹ * r y)).val b' = b' := by
        rw [map_mul, map_inv]
        change (f (r x)).val.symm ((f (r y)).val b') = b'
        rw [← hfxy, Equiv.symm_apply_apply]
      have hh := (hstab ((r x)⁻¹ * r y)).mpr hyfix
      change (r x).val.symm ((r y).val b) = b at hh
      have hxy := congrArg (r x).val hh
      rw [Equiv.apply_symm_apply, hr hx, hr hy] at hxy
      exact hxy.symm
  let z : Perm (Fin 10) := Equiv.ofBijective z0 (Finite.injective_iff_bijective.mp hiz)
  have hz (n : N) (x : Fin 10) : z (n.val x) = (f n).val (z x) := by
    change z0 (n.val x) = (f n).val (z0 x)
    by_cases hx : x = a
    · subst x
      rw [hfix _ n.property, hz0a, hfix' _ (f n).property]
    · obtain ⟨m, hm⟩ := hchoose x hx
      rw [← hm, hz0formula m]
      change z0 ((n * m : N).val b) = _
      rw [hz0formula (n * m), map_mul]
      rfl
  have hconj (n : N) : (MulAut.conj z) n.val = (f n).val := by
    apply Equiv.ext
    intro x
    rw [MulAut.conj_apply]
    change z (n.val (z.symm x)) = (f n).val x
    rw [hz, Equiv.apply_symm_apply]
  refine ⟨z, ?_⟩
  ext n
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨m, hm, rfl⟩
    rw [show (MulAut.conj z).toMonoidHom m = (f (⟨m, hm⟩ : N)).val from hconj ⟨m, hm⟩]
    exact (f (⟨m, hm⟩ : N)).property
  · intro hn
    obtain ⟨m, hm⟩ := f.surjective (⟨n, hn⟩ : N')
    exact ⟨m.val, m.property, (hconj m).trans (congrArg Subtype.val hm)⟩

end Erdos1160

/-- info: 'Erdos1160.order360_normalizer_action_conjugate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order360_normalizer_action_conjugate
