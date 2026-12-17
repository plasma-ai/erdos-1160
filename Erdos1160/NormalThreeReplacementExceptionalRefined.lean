module

public import Erdos1160.NormalThreeReplacementExceptional
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.FrattiniCoordinates
import Erdos1160.NormalPrime
import Mathlib.GroupTheory.Complement

/-!
# The square of an exceptional cyclic generator

When the square belongs to the Frattini subgroup of the index-two kernel, its
choice and the action together cost at most the order of that kernel. Otherwise
the square splits off as a direct factor and the generators of the smaller
factor suffice for the action count.
-/

@[expose] public section

namespace Erdos1160

open Finset

/-- An involution outside the Frattini subgroup of a finite 2-group has an
index-two complement. For a central involution this is a direct factor. -/
theorem exists_index_two_complement_of_involution_not_mem_frattini
    {L : Type*} [Group L] [Finite L] (hL : IsPGroup 2 L) {z : L}
    (hz : orderOf z = 2) (hΦ : z ∉ frattini L) :
    ∃ K : Subgroup L, K.index = 2 ∧ z ∉ K ∧ (Subgroup.zpowers z).IsComplement' K := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Group.IsNilpotent L := hL.isNilpotent
  have hK : ∃ K : Subgroup L, ∃ _ : IsCoatom K, z ∉ K := by
    simpa only [frattini, Order.radical, Subgroup.mem_iInf, Set.mem_ofPred_eq, not_forall]
      using hΦ
  obtain ⟨K, hmax, hzK⟩ := hK
  have hi := hL.isCoatom_iff_index_eq_prime.mp hmax
  refine ⟨K, hi, hzK, Subgroup.isComplement'_of_card_mul_and_disjoint ?_ ?_⟩
  · rw [Nat.card_zpowers, hz, mul_comm, ← hi, K.card_mul_index]
  · rw [Subgroup.disjoint_def]
    intro u hu huK
    obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hu)
    have hil : i < 2 := hz ▸ Finset.mem_range.mp hi'
    interval_cases i
    · simp
    · exact False.elim (hzK (by simpa using huK))

/-- The number of possible squares inside the Frattini subgroup multiplied
by one binary choice per generator is exactly the size of the kernel. -/
theorem card_frattini_mul_two_pow_rank {L : Type*} [Group L] [Finite L] (hL : IsPGroup 2 L) :
    Nat.card (frattini L) * 2 ^ Group.rank L = Nat.card L := by
  rw [← card_frattini_quotient_two_pow_rank hL, ← (frattini L).index_eq_card,
    (frattini L).card_mul_index]

/-- The complements encoded by an index-two kernel whose lift square belongs
to the Frattini subgroup of that kernel. -/
def HasIndexTwoLiftWithFrattiniSquare (a : ℕ) (P : FiniteGrp.{0}) : Prop :=
  ∃ L : FiniteGrp.{0}, Nat.card L = 2 ^ a ∧
    HasCyclicFourLiftWithSquare (E := P) (fun z : L => z ∈ frattini L)

/-- For this part of the split, there are at most `2^a` lift classes for each
class of kernels of order `2^a`. -/
theorem gWith_index_two_lift_with_frattini_square_le (a : ℕ) :
    gWith (HasIndexTwoLiftWithFrattiniSquare a) (2 ^ (a + 1)) ≤ g (2 ^ a) * 2 ^ a := by
  apply gWith_by_kernel_le
    (fun L E => HasCyclicFourLiftWithSquare (E := E) (fun z : L => z ∈ frattini L))
  · intro L L' E e
    apply hasCyclicFourLiftWithSquare_changeKernel e
    intro z hz
    exact frattini_le_comap_frattini_of_surjective (φ := e.symm.toMonoidHom) e.symm.surjective hz
  · intro L hL
    have he := gWith_cyclic_four_lift_with_square_fixed_kernel_le L (fun z => z ∈ frattini L)
    rw [card_frattini_mul_two_pow_rank (IsPGroup.of_card hL), hL, mul_comm 2, ← pow_succ] at he
    exact he

/-- The normal Sylow-three classes in the Frattini-square branch have a
factor of at most `2^(2*a+1)` over the smaller dyadic count. -/
theorem normal_three_frattini_square_complements_le (a : ℕ) :
    gWith (HasNormalThreeWithComplement (HasIndexTwoLiftWithFrattiniSquare a))
      (3 * 2 ^ (a + 1)) ≤ 2 ^ (2 * a + 1) * g (2 ^ a) := by
  calc
    _ ≤ 2 ^ (a + 1) * gWith (HasIndexTwoLiftWithFrattiniSquare a) (2 ^ (a + 1)) :=
      normal_three_complements_le_of_rank_bound (a + 1) (a + 1) _
        (fun P hP _ => rank_le_of_card_two_pow P hP)
    _ ≤ 2 ^ (a + 1) * (g (2 ^ a) * 2 ^ a) := Nat.mul_le_mul_left _
      (gWith_index_two_lift_with_frattini_square_le a)
    _ = _ := by
      rw [mul_comm (g (2 ^ a)), ← mul_assoc, ← pow_add]
      congr 2
      omega

/-- The prescribed square in the direct factor of order two. -/
def cyclicFourSplitSquare (K : Type) [Group K] : CyclicPrime 2 × K :=
  (Multiplicative.ofAdd (1 : ZMod 2), 1)

private theorem exists_splitSquare_mulEquiv {L : Type} [Group L] [Finite L]
    (hL : IsPGroup 2 L) {z : L} (hz : orderOf z = 2)
    (hzC : z ∈ Subgroup.center L) (hzΦ : z ∉ frattini L) :
    ∃ K : Subgroup L, K.index = 2 ∧ ∃ e : CyclicPrime 2 × K ≃* L, e (cyclicFourSplitSquare K) = z := by
  obtain ⟨K, hi, _, hcompl⟩ := exists_index_two_complement_of_involution_not_mem_frattini hL hz hzΦ
  let C := Subgroup.zpowers z
  have hc : Nat.card C = 2 := (Nat.card_zpowers z).trans hz
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let f : CyclicPrime 2 ≃* C := mulEquivOfPrimeCardEq (by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]) hc
  have hC : C ≤ Subgroup.center L := Subgroup.zpowers_le.mpr hzC
  let e : C × K ≃* L :=
    { toEquiv := hcompl.equiv.symm
      map_mul' := fun p q => by
        let a : L := p.1.val
        let b : L := p.2.val
        let c : L := q.1.val
        let d : L := q.2.val
        change a * c * (b * d) = a * b * (c * d)
        have hcomm : b * c = c * b := Subgroup.mem_center_iff.mp (hC q.1.property) b
        calc
          _ = a * (c * b) * d := by simp only [mul_assoc]
          _ = _ := by rw [← hcomm]; simp only [mul_assoc] }
  let zc : C := ⟨z, Subgroup.mem_zpowers z⟩
  have hzc : zc ≠ 1 := fun h => by
    have h' : z = 1 := congrArg Subtype.val h
    simp [h'] at hz
  let q : CyclicPrime 2 := Multiplicative.ofAdd (1 : ZMod 2)
  have hq : f q ≠ 1 := fun h => (by decide : q ≠ 1) (f.injective (h.trans f.map_one.symm))
  obtain ⟨u, _, hu⟩ := (Nat.card_eq_two_iff' (1 : C)).mp hc
  have hfq : f q = zc := (hu _ hq).trans (hu _ hzc).symm
  refine ⟨K, hi, (MulEquiv.prodCongr f (MulEquiv.refl K)).trans e, ?_⟩
  change (f q).val * 1 = z
  rw [hfq, mul_one]

open Classical in
private theorem closure_inr_sup_zpowers_splitSquare {K : Type} [Group K] (T : Finset K)
    (hT : Subgroup.closure (T : Set K) = ⊤) :
    Subgroup.closure ((T.image (MonoidHom.inr (CyclicPrime 2) K)) : Set (CyclicPrime 2 × K)) ⊔
      Subgroup.zpowers (cyclicFourSplitSquare K) = ⊤ := by
  classical
  rw [Finset.coe_image, ← MonoidHom.map_closure, hT, Subgroup.map_top]
  apply top_unique
  rintro ⟨p, k⟩ _
  have hk : (1, k) ∈ (MonoidHom.inr (CyclicPrime 2) K).range := ⟨k, rfl⟩
  have hp : (p, (1 : K)) ∈ Subgroup.zpowers (cyclicFourSplitSquare K) := by
    have h : ∀ p : CyclicPrime 2, p = 1 ∨ p = Multiplicative.ofAdd (1 : ZMod 2) := by decide
    rcases h p with he | he
    · subst p
      exact Subgroup.one_mem _
    · subst p
      exact Subgroup.mem_zpowers _
  have hmul := ((MonoidHom.inr (CyclicPrime 2) K).range ⊔
    Subgroup.zpowers (cyclicFourSplitSquare K)).mul_mem
      (Subgroup.mem_sup_right hp) (Subgroup.mem_sup_left hk)
  simpa only [Prod.mk_mul_mk, mul_one, one_mul] using hmul

/-- The complements encoded by a smaller kernel and a prescribed square in
the direct factor of order two. -/
def HasIndexTwoLiftWithSplitSquare (a : ℕ) (P : FiniteGrp.{0}) : Prop :=
  ∃ K : FiniteGrp.{0}, Nat.card K = 2 ^ a ∧
    HasCyclicFourLiftWithSquare (E := P) (fun z : CyclicPrime 2 × K => z = cyclicFourSplitSquare K)

/-- The split square is fixed and its factor needs no additional action
record, so the generators of the smaller group suffice for counting. -/
theorem gWith_index_two_lift_with_split_square_le (a : ℕ) :
    gWith (HasIndexTwoLiftWithSplitSquare a) (2 ^ (a + 2)) ≤ g (2 ^ a) * 2 ^ a := by
  classical
  apply gWith_by_kernel_le (fun K E => HasCyclicFourLiftWithSquare (E := E)
    (fun z : CyclicPrime 2 × K => z = cyclicFourSplitSquare K))
  · intro K K' E e
    apply hasCyclicFourLiftWithSquare_changeKernel (MulEquiv.prodCongr (MulEquiv.refl _) e)
    rintro _ rfl
    change (Multiplicative.ofAdd (1 : ZMod 2), e.symm 1) = (Multiplicative.ofAdd (1 : ZMod 2), 1)
    exact Prod.ext rfl e.symm.map_one
  · intro K hK
    obtain ⟨T, hcard, hgen⟩ := Group.rank_spec K
    have h := gWith_cyclic_four_lift_with_square_fixed_kernel_of_generators_le
      (CyclicPrime 2 × K) (fun z => z = cyclicFourSplitSquare K) (T.image (MonoidHom.inr _ K)) (by
        rintro _ rfl
        exact closure_inr_sup_zpowers_splitSquare T hgen)
    have h₂ : Nat.card (CyclicPrime 2) = 2 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hsq : Nat.card {z : CyclicPrime 2 × K // z = cyclicFourSplitSquare K} = 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_eq]
    have he : 2 * (2 * 2 ^ a) = 2 ^ (a + 2) := by rw [pow_add]; ring
    rw [Nat.card_prod, h₂, hK, hsq, one_mul, he] at h
    exact h.trans (Nat.pow_le_pow_right Nat.two_pos
      ((card_image_le.trans_eq hcard).trans (rank_le_of_card_two_pow K hK)))

private theorem rank_le_of_splitSquare_lift {K E : Type} [Group K] [Finite K] [Group E] [Finite E]
    (h : HasCyclicFourLiftWithSquare (E := E) (fun z : CyclicPrime 2 × K => z = cyclicFourSplitSquare K)) :
    Group.rank E ≤ Group.rank K + 1 := by
  classical
  obtain ⟨S, x, _, rfl, hx, hsq, _⟩ := h
  obtain ⟨T, hcard, hgen⟩ := Group.rank_spec K
  let i : K →* CyclicPrime 2 × K := MonoidHom.inr _ _
  let A := (T.image i).image S.inl
  let V := insert x A
  let U := Subgroup.closure (V : Set E)
  have hxU : x ∈ U := Subgroup.subset_closure (by simp [V])
  have hker : S.rightHom.ker ≤ U := by
    rw [← S.range_inl_eq_ker_rightHom, ← Subgroup.map_top,
      ← closure_inr_sup_zpowers_splitSquare T hgen, Subgroup.map_sup]
    apply sup_le
    · rw [MonoidHom.map_closure]
      rw [Subgroup.closure_le]
      rintro _ ⟨y, hy, rfl⟩
      exact Subgroup.subset_closure (by
        apply Finset.mem_insert_of_mem
        exact Finset.mem_image.mpr ⟨y, hy, rfl⟩)
    · rw [MonoidHom.map_zpowers, hsq]
      exact Subgroup.zpowers_le.mpr (U.pow_mem hxU 2)
  have ht : U = ⊤ := by
    apply top_unique
    intro y _
    by_cases hy : S.rightHom y = 1
    · exact hker (MonoidHom.mem_ker.mpr hy)
    · have hq : ∀ p : CyclicPrime 2, p ≠ 1 → p = Multiplicative.ofAdd (1 : ZMod 2) := by decide
      have hxy : S.rightHom y = S.rightHom x := (hq _ hy).trans (hq _ hx).symm
      have hyx : y * x⁻¹ ∈ S.rightHom.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hxy, mul_inv_cancel]
      simpa only [mul_assoc, inv_mul_cancel, mul_one] using U.mul_mem (hker hyx) hxU
  exact (Group.rank_le ht).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right ((card_image_le.trans card_image_le).trans_eq hcard) 1))

/-- The split-square branch has at most `2^(2*a+1)` times the group count at
the smaller dyadic order. -/
theorem normal_three_split_square_complements_le (a : ℕ) :
    gWith (HasNormalThreeWithComplement (HasIndexTwoLiftWithSplitSquare a))
      (3 * 2 ^ (a + 2)) ≤ 2 ^ (2 * a + 1) * g (2 ^ a) := by
  calc
    _ ≤ 2 ^ (a + 1) * gWith (HasIndexTwoLiftWithSplitSquare a) (2 ^ (a + 2)) :=
      normal_three_complements_le_of_rank_bound (a + 2) (a + 1) _ (by
        rintro P _ ⟨K, hK, h⟩
        exact (rank_le_of_splitSquare_lift h).trans
          (Nat.add_le_add_right (rank_le_of_card_two_pow K hK) 1))
    _ ≤ 2 ^ (a + 1) * (g (2 ^ a) * 2 ^ a) := Nat.mul_le_mul_left _
      (gWith_index_two_lift_with_split_square_le a)
    _ = _ := by
      rw [mul_comm (g (2 ^ a)), ← mul_assoc, ← pow_add]
      congr 2
      omega

/-- Splitting according to the position of the central square gives two
smaller dyadic counts for the exceptional normal Sylow-three classes. -/
theorem normal_three_exceptional_complements_refined_le (a : ℕ) :
    gWith (HasNormalThreeWithComplement HasNormalCyclicFourOutsideFrattini) (3 * 2 ^ (a + 2)) ≤
      2 ^ (2 * (a + 1) + 1) * g (2 ^ (a + 1)) + 2 ^ (2 * a + 1) * g (2 ^ a) := by
  let X := classesWith (HasNormalThreeWithComplement (HasIndexTwoLiftWithFrattiniSquare (a + 1)))
    (3 * 2 ^ (a + 2))
  let Y := classesWith (HasNormalThreeWithComplement (HasIndexTwoLiftWithSplitSquare a))
    (3 * 2 ^ (a + 2))
  have hcover : classesWith (HasNormalThreeWithComplement HasNormalCyclicFourOutsideFrattini)
      (3 * 2 ^ (a + 2)) ⊆ X ∪ Y := by
    rintro _ ⟨G, ⟨hG, N, P, hN, hNcard, hcomp, x, hx, hxnorm, hxΦ⟩, rfl⟩
    have hP := hcomp.card_mul_card
    rw [hNcard, hG] at hP
    have hPa : Nat.card P = 2 ^ (a + 2) := by omega
    obtain ⟨L, hi, hxL, _, hzC⟩ :=
      exists_index_two_of_normal_zpowers_order_four_not_mem_frattini
        (IsPGroup.of_card hPa) hx hxnorm hxΦ
    have hL := L.card_mul_index
    rw [hi, hPa, show a + 2 = (a + 1) + 1 by omega, pow_succ] at hL
    have hLa : Nat.card L = 2 ^ (a + 1) := by omega
    let z : L := ⟨x ^ 2, L.sq_mem_of_index_two hi x⟩
    by_cases hΦ : z ∈ frattini L
    · have hLift := hasCyclicFourLiftWithSquare_of_index_two L hi hxL hx hxnorm
        (fun w => w ∈ frattini L) hΦ
      exact Or.inl ⟨G, ⟨hG, N, P, hN, hNcard, hcomp, FiniteGrp.of L, hLa, hLift⟩, rfl⟩
    · have hzOrder : orderOf z = 2 := by
        rw [← orderOf_injective L.subtype L.subtype_injective z]
        change orderOf (x ^ 2) = 2
        rw [orderOf_pow, hx]
        decide
      have hzCenter : z ∈ Subgroup.center L := Subgroup.mem_center_iff.mpr fun u =>
        Subtype.ext (Subgroup.mem_center_iff.mp hzC u.val)
      obtain ⟨K, hKi, e, he⟩ := exists_splitSquare_mulEquiv (IsPGroup.of_card hLa) hzOrder hzCenter hΦ
      have hK := K.card_mul_index
      rw [hKi, hLa, pow_succ] at hK
      have hKa : Nat.card K = 2 ^ a := by omega
      have hLift := hasCyclicFourLiftWithSquare_of_index_two L hi hxL hx hxnorm (fun w => w = z) rfl
      have hLift' := hasCyclicFourLiftWithSquare_changeKernel e (R' := fun w =>
        w = cyclicFourSplitSquare K) (fun w hw => e.injective (by rw [e.apply_symm_apply, hw, he])) hLift
      exact Or.inr ⟨G, ⟨hG, N, P, hN, hNcard, hcomp, FiniteGrp.of K, hKa, hLift'⟩, rfl⟩
  exact (Set.ncard_le_ncard hcover ((classesWith_finite _ _).union (classesWith_finite _ _))).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add (normal_three_frattini_square_complements_le (a + 1))
      (normal_three_split_square_complements_le a)))

end Erdos1160

/-- info: 'Erdos1160.exists_index_two_complement_of_involution_not_mem_frattini' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_index_two_complement_of_involution_not_mem_frattini

/-- info: 'Erdos1160.card_frattini_mul_two_pow_rank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_frattini_mul_two_pow_rank

/-- info: 'Erdos1160.normal_three_frattini_square_complements_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_three_frattini_square_complements_le

/-- info: 'Erdos1160.normal_three_exceptional_complements_refined_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_three_exceptional_complements_refined_le
