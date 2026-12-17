module

public import Erdos1160.SixteenTwoTwoMarkedModelTransfer
public import Erdos1160.Definitions
public import Mathlib.GroupTheory.Frattini
public import Mathlib.GroupTheory.Rank

import Erdos1160.AbelianExtensionTransfer
import Erdos1160.BinaryCoordinates
import Erdos1160.ElementaryFrattiniSquareAction
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement

/-!
# Order-1024 groups with mixed cyclic-sixteen Frattini subgroup

A primitive Frattini square selects a marked order-128 kernel. Its three
reference models give a cover once their local conjugacy certificate is supplied.
-/

@[expose] public section

set_option autoImplicit false

open GroupExtension Subgroup

namespace Erdos1160

/-- The rank-four contribution with noncentral Frattini subgroup of this type. -/
def RankFourSixteenTwoTwoNoncentralFrattini (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 4 ∧ Nonempty ((frattini P) ≃* SixteenTwoTwoKernel) ∧
    ¬ frattini P ≤ center P

/-- The marked model contributes an extension with binary quotient of rank three. -/
def SixteenTwoTwoMarkedKernelClass {M : Type} [Group M]
    (ref : SixteenTwoTwoMarkedReference M) (P : FiniteGrp.{0}) : Prop :=
  ∃ T : GroupExtension M P (Multiplicative (Fin 3 → ZMod 2)),
    ref.extension.inl.range.map T.inl = frattini P ∧ ¬ frattini P ≤ center P

private theorem binary_quotient_square {d : ℕ} (z : Multiplicative (Fin d → ZMod 2)) :
    z ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  funext j
  change ((2 : ℕ) • z.toAdd) j = 0
  rw [two_nsmul]
  exact CharTwo.add_self_eq_zero _

private theorem binary_one_eq_basis (z : SixteenTwoTwoBinaryOne) (hz : z ≠ 1) :
    z = Multiplicative.ofAdd (Pi.single (0 : Fin 1) 1) := by
  have hz₀ : z.toAdd 0 ≠ 0 := by
    intro h
    apply hz
    apply Multiplicative.toAdd.injective
    funext j
    rw [Subsingleton.elim j 0]
    exact h
  apply Multiplicative.toAdd.injective
  funext j
  rw [Subsingleton.elim j 0]
  simpa using (Higman.zmod_two_cases (z.toAdd 0)).resolve_left hz₀

private theorem exists_primitive_frattini_square {P Q : Type} [Group P] [Finite P] [Group Q]
    (hP : IsPGroup 2 P) (S : GroupExtension SixteenTwoTwoKernel P Q)
    (hΦ : S.inl.range = frattini P) :
    ∃ (x : P) (a : SixteenTwoTwoKernel), x ^ 2 = S.inl a ∧ a ^ 8 ≠ 1 := by
  by_contra! h
  let K := (powMonoidHom (α := SixteenTwoTwoKernel) 8).ker
  let L := K.map S.inl
  let : L.Normal := ⟨by
    intro y hy z
    obtain ⟨a, ha, rfl⟩ := hy
    rw [← S.inl_conjAct_comm]
    apply mem_map_of_mem S.inl
    change (S.conjAct z a) ^ 8 = 1
    change a ^ 8 = 1 at ha
    rw [← map_pow, ha, map_one]⟩
  have hle : frattini P ≤ L := frattini_le_normal_of_squares_mem hP L (by
    intro y
    have hy : y ^ 2 ∈ frattini P := by
      rw [← exponentTwoLayer_top_eq_frattini hP]
      exact square_mem_exponentTwoLayer (mem_top y)
    obtain ⟨a, ha⟩ := (show y ^ 2 ∈ S.inl.range from hΦ.symm ▸ hy)
    rw [← ha]
    exact mem_map_of_mem S.inl (show a ∈ K from h y a ha.symm))
  have hmem : S.inl sixteenTwoTwoSquare ∈ frattini P := hΦ ▸ ⟨sixteenTwoTwoSquare, rfl⟩
  obtain ⟨a, ha, he⟩ := hle hmem
  have ha' : a = sixteenTwoTwoSquare := S.inl_injective he
  subst a
  exact (by decide +kernel : sixteenTwoTwoSquare ^ 8 ≠ 1) ha

/-- A hypothetical local three-model certificate covers the intrinsic order-1024 class. -/
theorem rank_four_sixteenTwoTwo_marked_kernel_cover {M : Fin 3 → Type} [∀ i, Group (M i)]
    (ref : ∀ i, SixteenTwoTwoMarkedReference (M i))
    (cover : SixteenTwoTwoPrimitiveActionCover
      (fun i => (ref i).extension.conjAct (ref i).lift))
    (P : FiniteGrp.{0}) (hP : Nat.card P = 1024)
    (hclass : RankFourSixteenTwoTwoNoncentralFrattini P) :
    ∃ i, SixteenTwoTwoMarkedKernelClass (ref i) P := by
  obtain ⟨hr, ⟨eK⟩, hn⟩ := hclass
  have hp₂ : IsPGroup 2 P := IsPGroup.of_card (n := 10) hP
  obtain ⟨eQ⟩ := frattini_binary_coordinates hp₂
  rw [hr] at eQ
  let S := changeKernel eK.symm (extensionOfQuotient (frattini P) eQ)
  have hΦ : S.inl.range = frattini P := by
    change ((frattini P).subtype.comp eK.symm.toMonoidHom).range = frattini P
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr eK.symm.surjective,
      Subgroup.map_top, Subgroup.range_subtype]
  obtain ⟨x, a, hx, ha⟩ := exists_primitive_frattini_square hp₂ S hΦ
  have hqx : S.rightHom x ≠ 1 := by
    intro h
    obtain ⟨b, hb⟩ := (show x ∈ S.inl.range from
      S.range_inl_eq_ker_rightHom.symm ▸ MonoidHom.mem_ker.mpr h)
    have hab : a = b ^ 2 := S.inl_injective (by rw [← hx, map_pow, hb])
    have hK : ∀ z : SixteenTwoTwoKernel, z ^ 16 = 1 := by decide +kernel
    exact ha (by rw [hab, ← pow_mul, hK])
  let W := zpowers (S.rightHom x)
  let H := W.comap S.rightHom
  let : H.Normal := inferInstance
  have hWcard : Nat.card W = 2 :=
    (Nat.card_zpowers (S.rightHom x)).trans (orderOf_eq_prime (binary_quotient_square _) hqx)
  have hWindex : W.index = 8 := by
    have h := W.card_mul_index
    have hc : Nat.card (Multiplicative (Fin 4 → ZMod 2)) = 16 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
      decide
    rw [hWcard, hc] at h
    omega
  have hHindex : H.index = 8 := (W.index_comap_of_surjective S.rightHom_surjective).trans hWindex
  have hHsquares (y : P) : y ^ 2 ∈ H := by
    change S.rightHom (y ^ 2) ∈ W
    rw [map_pow, binary_quotient_square]
    exact W.one_mem
  have hPq₂ (z : P ⧸ H) : z ^ 2 = 1 := by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective H z
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff (y ^ 2)).mpr (hHsquares y)
  obtain ⟨r, ⟨u₀⟩⟩ := Higman.finite_mulEquiv_binary_of_sq_eq_one hPq₂
  have hPqcard : Nat.card (P ⧸ H) = 8 := H.index_eq_card.symm.trans hHindex
  rw [Nat.card_congr u₀.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_fun,
    Nat.card_fin, Nat.card_zmod] at hPqcard
  have hr₃ : r = 3 := (Nat.pow_right_injective (by decide : 1 < (2 : ℕ))) hPqcard
  let u : (P ⧸ H) ≃* Multiplicative (Fin 3 → ZMod 2) := hr₃ ▸ u₀
  let T := extensionOfQuotient H u
  have hW₂ (z : W) : z ^ 2 = 1 := by
    apply Subtype.ext
    exact binary_quotient_square z.val
  obtain ⟨s, ⟨v₀⟩⟩ := Higman.finite_mulEquiv_binary_of_sq_eq_one hW₂
  have hWcard' := hWcard
  rw [Nat.card_congr v₀.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_fun,
    Nat.card_fin, Nat.card_zmod] at hWcard'
  have hs : s = 1 := (Nat.pow_right_injective (by decide : 1 < (2 : ℕ))) hWcard'
  subst s
  let v : W ≃* SixteenTwoTwoBinaryOne := v₀
  let A₀ := S.restrict W
  let A : GroupExtension SixteenTwoTwoKernel H SixteenTwoTwoBinaryOne :=
    { inl := A₀.inl
      rightHom := v.toMonoidHom.comp A₀.rightHom
      inl_injective := A₀.inl_injective
      range_inl_eq_ker_rightHom := by
        rw [MonoidHom.ker_comp_of_injective _ _ v.injective, A₀.range_inl_eq_ker_rightHom]
      rightHom_surjective := v.surjective.comp A₀.rightHom_surjective }
  let y : H := ⟨x, mem_zpowers _⟩
  have hy : A.rightHom y ≠ 1 := by
    intro h
    have hw : A₀.rightHom y = 1 := v.injective (h.trans v.map_one.symm)
    exact hqx (congrArg Subtype.val hw)
  have hySquare : y ^ 2 = A.inl a := by
    apply Subtype.ext
    exact hx
  obtain ⟨i, _, e, _, hmark⟩ :=
    exists_sixteenTwoTwo_marked_model ref cover A y a (binary_one_eq_basis _ hy) hySquare ha
  refine ⟨i, changeKernel e.symm T, ?_, hn⟩
  rw [← hmark, map_mark_of_changeKernel]
  change A.inl.range.map H.subtype = frattini P
  rw [← MonoidHom.range_comp]
  exact hΦ

/-- Bounds for the three marked chart classes give the intrinsic group count. -/
theorem rank_four_sixteenTwoTwo_classes_le_of_marked_bounds {M : Fin 3 → Type} [∀ i, Group (M i)]
    (ref : ∀ i, SixteenTwoTwoMarkedReference (M i))
    (cover : SixteenTwoTwoPrimitiveActionCover
      (fun i => (ref i).extension.conjAct (ref i).lift))
    (C : Fin 3 → ℕ)
    (bounds : ∀ i, gWith (SixteenTwoTwoMarkedKernelClass (ref i)) 1024 ≤ C i) :
    gWith RankFourSixteenTwoTwoNoncentralFrattini 1024 ≤ ∑ i, C i :=
  (Higman.gWith_le_sum_of_order_cover (fun i => SixteenTwoTwoMarkedKernelClass (ref i))
    (rank_four_sixteenTwoTwo_marked_kernel_cover ref cover)).trans
      (Finset.sum_le_sum fun i _ => bounds i)

end Erdos1160
