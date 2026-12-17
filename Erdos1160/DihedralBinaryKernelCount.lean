module

public import Erdos1160.DihedralExtensionCount
public import Mathlib.GroupTheory.Rank
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Factorization.Defs

/-!
# Generator bounds for binary kernels in dihedral extensions

The images of a generating set determine a kernel automorphism. A generating bound on the
kernel therefore gives an upper bound on the two conjugation actions in the dihedral chart.
-/

@[expose] public section

namespace Erdos1160

/-- An automorphism is determined by its values on a generating set of minimum size. -/
theorem card_mulAut_le_card_pow_rank (N : Type*) [Group N] [Finite N] :
    Nat.card (MulAut N) ≤ Nat.card N ^ Group.rank N := by
  classical
  obtain ⟨S, hcard, hgen⟩ := Group.rank_spec N
  let restrict (f : MulAut N) (x : S) := f x
  have hinj : Function.Injective restrict := by
    intro f g h
    have he : f.toMonoidHom = g.toMonoidHom :=
      MonoidHom.eq_of_eqOn_dense hgen (fun x hx => congrFun h ⟨x, hx⟩)
    exact MulEquiv.ext (fun x => DFunLike.congr_fun he x)
  simpa only [Nat.card_fun, Nat.card_eq_fintype_card (α := ↥S), Fintype.card_coe, hcard]
    using Nat.card_le_card_of_injective restrict hinj

private theorem extend_generators {G : Type*} [Group G] [Finite G] (s : Finset G) :
    ∃ t : Finset G, Subgroup.closure (t : Set G) = ⊤ ∧
      t.card ≤ s.card + (Subgroup.closure (s : Set G)).index.primeFactorsList.length := by
  classical
  let H := Subgroup.closure (s : Set G)
  by_cases h : H = ⊤
  · exact ⟨s, h, Nat.le_add_right _ _⟩
  have hn : ¬ ∀ x : G, x ∈ H := fun ha => h (eq_top_iff.mpr (fun x _ => ha x))
  obtain ⟨x, hx⟩ := not_forall.mp hn
  let s' := insert x s
  let K := Subgroup.closure (s' : Set G)
  have hHK : H < K := by
    have hle : H ≤ K := Subgroup.closure_mono (fun _ hy => Finset.mem_insert_of_mem hy)
    exact lt_of_le_of_ne hle (fun he => hx (he ▸ Subgroup.subset_closure (Finset.mem_insert_self x s)))
  have hi : H.relIndex K * K.index = H.index := Subgroup.relIndex_mul_index hHK.le
  have hr₀ : H.relIndex K ≠ 0 := by
    intro he
    exact H.index_ne_zero_of_finite (by simpa [he] using hi.symm)
  have hr₁ : H.relIndex K ≠ 1 := fun he => hHK.not_ge (Subgroup.relIndex_eq_one.mp he)
  have hlen := (Nat.perm_primeFactorsList_mul hr₀ K.index_ne_zero_of_finite).length_eq
  rw [hi, List.length_append] at hlen
  have hr : 0 < (H.relIndex K).primeFactorsList.length :=
    List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil _).mpr (by omega))
  have hdec : K.index.primeFactorsList.length < H.index.primeFactorsList.length := by omega
  obtain ⟨t, ht, hcard⟩ := extend_generators s'
  refine ⟨t, ht, ?_⟩
  have hcard' : s'.card ≤ s.card + 1 := Finset.card_insert_le _ _
  change t.card ≤ s'.card + K.index.primeFactorsList.length at hcard
  change t.card ≤ s.card + H.index.primeFactorsList.length
  omega
termination_by (Subgroup.closure (s : Set G)).index.primeFactorsList.length
decreasing_by simpa only [K, H, s', Finset.coe_insert] using hdec

/-- A group of order `p ^ a` for a prime `p` admits at most `a` generators. -/
theorem rank_le_of_card_prime_pow (N : Type*) [Group N] [Finite N] {p a : ℕ}
    (hp : p.Prime) (hN : Nat.card N = p ^ a) : Group.rank N ≤ a := by
  obtain ⟨s, hs, hcard⟩ := extend_generators (∅ : Finset N)
  exact (Group.rank_le hs).trans (by simpa [hN, hp.primeFactorsList_pow] using hcard)

/-- A group of order `2 ^ a` admits at most `a` generators. -/
theorem rank_le_of_card_two_pow (N : Type*) [Group N] [Finite N] {a : ℕ}
    (hN : Nat.card N = 2 ^ a) : Group.rank N ≤ a :=
  rank_le_of_card_prime_pow N Nat.prime_two hN

/-- The order of a binary kernel bounds the number of its automorphisms. -/
theorem card_mulAut_le_of_card_two_pow (N : Type*) [Group N] [Finite N] {a : ℕ}
    (hN : Nat.card N = 2 ^ a) : Nat.card (MulAut N) ≤ (2 ^ a) ^ a := by
  have hbound := card_mulAut_le_card_pow_rank N
  rw [hN] at hbound
  exact hbound.trans (Nat.pow_le_pow_right (by positivity) (rank_le_of_card_two_pow N hN))

/-- Count the dihedral extensions from those kernels of order `2 ^ a` that need at most
`d` generators. -/
theorem gWith_dihedralLifts_of_binary_kernel_rank_le (a d : ℕ) :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ a ∧ Group.rank N ≤ d ∧
      ∃ S : GroupExtension N E (DihedralGroup 3), Nonempty S.DihedralLifts) (2 ^ a * 6) ≤
      g (2 ^ a) * 2 ^ (a * (2 * d + 1)) := by
  let P (N E : FiniteGrp.{0}) := Group.rank N ≤ d ∧
    ∃ S : GroupExtension N E (DihedralGroup 3), Nonempty S.DihedralLifts
  apply gWith_by_kernel_le P
  · rintro _ _ _ e ⟨hr, S, ⟨l⟩⟩
    refine ⟨(Group.rank_congr e).trans_le hr, changeKernel e S, ⟨?_⟩⟩
    exact ⟨l.rotation, l.reflection, l.rightHom_rotation, l.rightHom_reflection,
      l.rotation_cube, l.conjugation⟩
  · intro N hN
    by_cases hr : Group.rank N ≤ d
    · have hEq : gWith (P N) (2 ^ a * 6) =
          gWith (fun E => ∃ S : GroupExtension N E (DihedralGroup 3), Nonempty S.DihedralLifts)
            (2 ^ a * 6) := by simp only [P, hr, true_and]
      rw [hEq]
      have h := gWith_dihedralLifts_le N
      rw [hN] at h
      have hAut : Nat.card (MulAut N) ≤ (2 ^ a) ^ d := by
        have hbound := card_mulAut_le_card_pow_rank N
        rw [hN] at hbound
        exact hbound.trans (Nat.pow_le_pow_right (by positivity) hr)
      refine h.trans ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hAut _)).trans_eq ?_)
      rw [← pow_mul, ← pow_mul, ← pow_add, Nat.mul_add, Nat.mul_one, mul_comm d 2]
    · have he : {E : FiniteGrp.{0} | Nat.card E = 2 ^ a * 6 ∧ P N E} = ∅ := by
        ext E
        simp [P, hr]
      rw [gWith, he, Set.image_empty, Set.ncard_empty]
      exact Nat.zero_le _

/-- Count the dihedral extensions over arbitrary kernels of order `2 ^ a`. -/
theorem gWith_dihedralLifts_of_binary_kernel_le (a : ℕ) :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ a ∧
      ∃ S : GroupExtension N E (DihedralGroup 3), Nonempty S.DihedralLifts) (2 ^ a * 6) ≤
      g (2 ^ a) * 2 ^ (a * (2 * a + 1)) := by
  have h := gWith_dihedralLifts_of_kernelOrder_le (2 ^ a) ((2 ^ a) ^ a)
    (fun N hN => card_mulAut_le_of_card_two_pow N hN)
  refine h.trans_eq ?_
  rw [← pow_mul, ← pow_mul, ← pow_add, Nat.mul_add, Nat.mul_one, mul_comm a 2]

end Erdos1160

/-- info: 'Erdos1160.gWith_dihedralLifts_of_binary_kernel_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_dihedralLifts_of_binary_kernel_le
