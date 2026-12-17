module

public import Erdos1160.GroupExtensionKernelCount
public import Erdos1160.NormalThreeRankCount
public import Mathlib.GroupTheory.Frattini
public import Mathlib.GroupTheory.IndexNormal
import Erdos1160.DihedralBinaryKernelCount
import all Erdos1160.GroupExtensionCount
import Erdos1160.NormalPrime
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Index-two data for normal cyclic four subgroups

A normal cyclic subgroup of order four with a generator outside the Frattini
subgroup gives an index-two description of the group. The square of the
generator is central, and conjugation can only change the generator by inversion.
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The binary complements on which a cyclic order-four replacement can lose
the distinction between two marked complements. -/
def HasNormalCyclicFourOutsideFrattini (P : FiniteGrp.{0}) : Prop :=
  ∃ x : P, orderOf x = 4 ∧ (Subgroup.zpowers x).Normal ∧ x ∉ frattini P

/-- Conjugation sends a generator of a normal cyclic subgroup of order four
to its first or third power. -/
theorem conj_eq_self_or_cube_of_normal_zpowers_order_four {P : Type*} [Group P] [Finite P]
    {x : P} (hx : orderOf x = 4) (hn : (Subgroup.zpowers x).Normal) (y : P) :
    y * x * y⁻¹ = x ∨ y * x * y⁻¹ = x ^ 3 := by
  classical
  have hmem := hn.conj_mem x (Subgroup.mem_zpowers x) y
  obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hmem)
  have hilt : i < 4 := hx ▸ Finset.mem_range.mp hi
  have horder : orderOf (x ^ i) = 4 := by
    rw [heq, ← hx]
    exact (SemiconjBy.orderOf_eq y (show SemiconjBy y x (y * x * y⁻¹) by
      unfold SemiconjBy
      simp [mul_assoc])).symm
  interval_cases i
  · simp at horder
  · exact Or.inl (by simpa using heq.symm)
  · rw [orderOf_pow, hx] at horder
    norm_num at horder
  · exact Or.inr heq.symm

/-- A generator outside the Frattini subgroup gives a proper index-two
subgroup containing its central square. -/
theorem exists_index_two_of_normal_zpowers_order_four_not_mem_frattini
    {P : Type*} [Group P] [Finite P] (hP : IsPGroup 2 P) {x : P}
    (hx : orderOf x = 4) (hn : (Subgroup.zpowers x).Normal) (hΦ : x ∉ frattini P) :
    ∃ M : Subgroup P, M.index = 2 ∧ x ∉ M ∧ x ^ 2 ∈ M ∧ x ^ 2 ∈ Subgroup.center P := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Group.IsNilpotent P := hP.isNilpotent
  have hM : ∃ M : Subgroup P, ∃ _ : IsCoatom M, x ∉ M := by
    simpa only [frattini, Order.radical, Subgroup.mem_iInf, Set.mem_ofPred_eq, not_forall]
      using hΦ
  obtain ⟨M, hmax, hxM⟩ := hM
  have hidx := hP.isCoatom_iff_index_eq_prime.mp hmax
  refine ⟨M, hidx, hxM, M.sq_mem_of_index_two hidx x, ?_⟩
  apply Subgroup.mem_center_iff.mpr
  intro y
  have hfour : x ^ 4 = 1 := hx ▸ pow_orderOf_eq_one x
  have hconj : y * (x ^ 2) * y⁻¹ = x ^ 2 := by
    change (MulAut.conj y) (x ^ 2) = x ^ 2
    rw [map_pow]
    change (y * x * y⁻¹) ^ 2 = x ^ 2
    rcases conj_eq_self_or_cube_of_normal_zpowers_order_four hx hn y with h | h
    · rw [h]
    · rw [h, ← pow_mul, show 3 * 2 = 4 + 2 by decide, pow_add, hfour, one_mul]
  exact (mul_inv_eq_iff_eq_mul).mp hconj

/-- A normal cyclic order-four generator acts on a conjugated element either
trivially or by multiplication by its square. -/
private theorem conj_by_order_four_eq_self_or_square_mul {P : Type*} [Group P] [Finite P]
    {x : P} (hx : orderOf x = 4) (hn : (Subgroup.zpowers x).Normal) (y : P) :
    x * y * x⁻¹ = y ∨ x * y * x⁻¹ = x ^ 2 * y := by
  rcases conj_eq_self_or_cube_of_normal_zpowers_order_four hx hn y with h | h
  · have he := (mul_inv_eq_iff_eq_mul).mp h
    exact Or.inl (mul_inv_eq_iff_eq_mul.mpr he.symm)
  · have hfour : x ^ 4 = 1 := hx ▸ pow_orderOf_eq_one x
    have he := (mul_inv_eq_iff_eq_mul).mp h
    refine Or.inr (calc
      x * y * x⁻¹ = x ^ 2 * (x ^ 3 * y) * x⁻¹ := by
        rw [← mul_assoc, ← pow_add, show 2 + 3 = 4 + 1 by decide, pow_succ, hfour, one_mul]
      _ = x ^ 2 * y := by rw [← he]; simp [mul_assoc])

/-- The nontrivial coset has a lift whose square satisfies `R` and whose
conjugation acts on each element by either identity or that square. -/
def HasCyclicFourLiftWithSquare {L E : Type*} [Group L] [Group E] (R : L → Prop) : Prop :=
  ∃ (S : GroupExtension L E (CyclicPrime 2)) (x : E) (z : L),
    R z ∧ S.rightHom x ≠ 1 ∧ S.inl z = x ^ 2 ∧
      ∀ y : L, S.conjAct x y = y ∨ S.conjAct x y = z * y

/-- An index-two subgroup missing the generator supplies the extension data. -/
theorem hasCyclicFourLiftWithSquare_of_index_two {P : Type} [Group P] [Finite P]
    (M : Subgroup P) (hidx : M.index = 2) {x : P} (hxM : x ∉ M)
    (hx : orderOf x = 4) (hnorm : (Subgroup.zpowers x).Normal)
    (R : M → Prop) (hR : R ⟨x ^ 2, M.sq_mem_of_index_two hidx x⟩) :
    HasCyclicFourLiftWithSquare (E := P) R := by
  let : M.Normal := M.normal_of_index_eq_two hidx
  have hQ : Nat.card (P ⧸ M) = 2 := M.index_eq_card.symm.trans hidx
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e : (P ⧸ M) ≃* CyclicPrime 2 := mulEquivOfPrimeCardEq hQ (by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
  let S := extensionOfQuotient M e
  refine ⟨S, x, ⟨x ^ 2, M.sq_mem_of_index_two hidx x⟩, hR, ?_, rfl, ?_⟩
  · intro h
    apply hxM
    change e (QuotientGroup.mk' M x) = 1 at h
    have hk : x ∈ (QuotientGroup.mk' M).ker :=
      MonoidHom.mem_ker.mpr (e.injective (h.trans e.map_one.symm))
    rwa [QuotientGroup.ker_mk'] at hk
  · intro y
    have he := conj_by_order_four_eq_self_or_square_mul hx hnorm (y.val : P)
    have hconj := S.inl_conjAct_comm (e := x) (n := y)
    exact he.imp (fun h => Subtype.ext (hconj.trans h)) (fun h => Subtype.ext (hconj.trans h))

/-- Transporting the kernel transports the predicate on the lift square. -/
theorem hasCyclicFourLiftWithSquare_changeKernel {L L' E : Type}
    [Group L] [Group L'] [Group E] (e : L' ≃* L) {R : L → Prop} {R' : L' → Prop}
    (hR : ∀ z, R z → R' (e.symm z)) :
    HasCyclicFourLiftWithSquare (E := E) R → HasCyclicFourLiftWithSquare (E := E) R' := by
  rintro ⟨S, x, z, hzR, hx, hz, hact⟩
  refine ⟨changeKernel e S, x, e.symm z, hR z hzR, hx, ?_, ?_⟩
  · change S.inl (e (e.symm z)) = x ^ 2
    rwa [e.apply_symm_apply]
  · intro y
    have hconj : e ((changeKernel e S).conjAct x y) = S.conjAct x (e y) := by
      apply S.inl_injective
      change (changeKernel e S).inl ((changeKernel e S).conjAct x y) = _
      rw [GroupExtension.inl_conjAct_comm, GroupExtension.inl_conjAct_comm]
      rfl
    exact (hact (e y)).imp (fun h => e.injective (hconj.trans h)) (fun h => e.injective (by
      rw [hconj, h, map_mul, e.apply_symm_apply]))

/-- For a fixed kernel the square and one binary choice per generator other
than the square determine the group. -/
theorem gWith_cyclic_four_lift_with_square_fixed_kernel_of_generators_le (L : Type)
    [Group L] [Finite L] (R : L → Prop) (T : Finset L)
    (hT : ∀ z, R z → Subgroup.closure (T : Set L) ⊔ Subgroup.zpowers z = ⊤) :
    gWith (fun E => HasCyclicFourLiftWithSquare (E := E) R) (2 * Nat.card L) ≤
      Nat.card {z : L // R z} * 2 ^ T.card := by
  classical
  let q : CyclicPrime 2 := Multiplicative.ofAdd (1 : ZMod 2)
  have hq : ∀ u : CyclicPrime 2, u ≠ 1 → u = q := by decide +kernel
  have hqne : q ≠ 1 := by decide
  have hqq : q * q = 1 := by decide
  let X := classesWith (fun E => HasCyclicFourLiftWithSquare (E := E) R) (2 * Nat.card L)
  let Z := {z : L // R z}
  have hrep (c : X) : ∃ (E : FiniteGrp.{0}) (S : GroupExtension L E (CyclicPrime 2)) (x : E) (z : Z),
      S.rightHom x = q ∧ S.inl z = x ^ 2 ∧
      (∀ y : L, S.conjAct x y = y ∨ S.conjAct x y = z.val * y) ∧ cls E = c.val := by
    obtain ⟨E, ⟨_, S, x, z, hR, hx, hz, hact⟩, hcls⟩ := c.property
    exact ⟨E, S, x, ⟨z, hR⟩, hq _ hx, hz, hact, hcls⟩
  choose E S x z hx hz hact hcls using hrep
  let s (c : X) : (S c).Section :=
    { toFun := fun p => if p = 1 then 1 else x c
      rightInverse_rightHom := by
        intro p
        change (S c).rightHom (if p = 1 then 1 else x c) = p
        by_cases hp : p = 1
        · simp [hp]
        · rw [ite_eq_right hp, hx c, hq p hp] }
  have hs (c : X) : s c 1 = 1 := by simp [s]
  have hsq (c : X) : s c q = x c := by simp [s, hqne]
  have hfactor (c : X) : (s c).factorSet q q = (z c).val := by
    apply (S c).inl_injective
    rw [GroupExtension.Section.inl_factorSet, hqq, hs, hsq, inv_one, mul_one, ← pow_two, hz]
  have hfix (c : X) : (S c).conjAct (x c) (z c).val = (z c).val := by
    apply (S c).inl_injective
    rw [GroupExtension.inl_conjAct_comm, hz, ← pow_succ', pow_succ, mul_assoc, mul_inv_cancel, mul_one]
  let code (c : X) : Z × (T → Bool) :=
    (z c, fun y => decide ((S c).conjAct (x c) y = y))
  have hinj : Function.Injective code := by
    intro c d hcd
    have hz' : (z c).val = (z d).val := congrArg (fun p => p.1.val) hcd
    have haction : (S c).conjAct (x c) = (S d).conjAct (x d) := by
      apply MulEquiv.toMonoidHom_injective
      have hgen : Subgroup.closure ((T : Set L) ∪ {(z c).val}) = ⊤ := by
        rw [Subgroup.closure_union, ← Subgroup.zpowers_eq_closure]
        exact hT _ (z c).property
      apply MonoidHom.eq_of_eqOn_dense hgen
      intro y hy
      rcases hy with hy | hy
      · have hb : decide ((S c).conjAct (x c) y = y) = decide ((S d).conjAct (x d) y = y) :=
          congrFun (congrArg Prod.snd hcd) (⟨y, hy⟩ : T)
        change (S c).conjAct (x c) y = (S d).conjAct (x d) y
        by_cases hc : (S c).conjAct (x c) y = y
        · exact hc.trans (of_decide_eq_true (hb ▸ decide_eq_true hc)).symm
        · have hd : (S d).conjAct (x d) y ≠ y :=
            fun hd => hc (of_decide_eq_true (hb.symm ▸ decide_eq_true hd))
          rw [(hact c y).resolve_left hc, (hact d y).resolve_left hd, hz']
      · change y = (z c).val at hy
        change (S c).conjAct (x c) y = (S d).conjAct (x d) y
        rw [hy, hfix, hz', hfix]
    have he := GroupExtension.Section.mulEquiv_of_same_data (s c) (s d) (hs c) (hs d)
      (fun p hp => by rw [hq p hp, hsq, hsq, haction])
      (fun p p' hp hp' => by rw [hq p hp, hq p' hp', hfactor, hfactor, hz'])
    exact Subtype.ext ((hcls c).symm.trans (((cls_eq_iff _ _).2 he).trans (hcls d)))
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card (Z × (T → Bool)) := Nat.card_le_card_of_injective code hinj
    _ = _ := by
      rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := ↥T), Fintype.card_coe]
      rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]

/-- A minimum generating set gives the fixed-kernel estimate. -/
theorem gWith_cyclic_four_lift_with_square_fixed_kernel_le (L : Type) [Group L] [Finite L]
    (R : L → Prop) :
    gWith (fun E => HasCyclicFourLiftWithSquare (E := E) R) (2 * Nat.card L) ≤
      Nat.card {z : L // R z} * 2 ^ Group.rank L := by
  obtain ⟨T, hcard, hgen⟩ := Group.rank_spec L
  rw [← hcard]
  exact gWith_cyclic_four_lift_with_square_fixed_kernel_of_generators_le L R T
    (fun z _ => by rw [hgen, top_sup_eq])

private abbrev HasCyclicFourLift (L E : Type*) [Group L] [Group E] : Prop :=
  HasCyclicFourLiftWithSquare (E := E) (fun _ : L => True)

/-- Binary groups with a normal cyclic order-four generator outside their
Frattini subgroup have a count with only linear logarithmic overhead over the
count at half the group order. -/
theorem gWith_normal_cyclic_four_outside_frattini_le (a : ℕ) :
    gWith HasNormalCyclicFourOutsideFrattini (2 ^ (a + 1)) ≤ g (2 ^ a) * (2 ^ a) ^ 2 := by
  let Q (L E : FiniteGrp.{0}) := HasCyclicFourLift L E
  have hcover : classesWith HasNormalCyclicFourOutsideFrattini (2 ^ (a + 1)) ⊆ classesWith
      (fun E => ∃ L : FiniteGrp.{0}, Nat.card L = 2 ^ a ∧ Q L E) (2 ^ (a + 1)) := by
    rintro _ ⟨P, ⟨hP, x, hx, hnorm, hΦ⟩, rfl⟩
    obtain ⟨M, hidx, hxM, _, _⟩ :=
      exists_index_two_of_normal_zpowers_order_four_not_mem_frattini (IsPGroup.of_card hP) hx hnorm hΦ
    have hM := M.card_mul_index
    rw [hidx, hP, pow_succ] at hM
    have hMc : Nat.card M = 2 ^ a := by omega
    exact ⟨P, ⟨hP, FiniteGrp.of M, hMc,
      hasCyclicFourLiftWithSquare_of_index_two M hidx hxM hx hnorm (fun _ => True) trivial⟩, rfl⟩
  refine (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans ?_
  apply gWith_by_kernel_le Q
  · intro L L' E e
    exact hasCyclicFourLiftWithSquare_changeKernel e (fun _ _ => trivial)
  · intro L hL
    have hcount := gWith_cyclic_four_lift_with_square_fixed_kernel_le L (fun _ => True)
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv (α := L) (fun _ => trivial))] at hcount
    rw [hL, Nat.mul_comm 2, ← pow_succ] at hcount
    exact hcount.trans (by
      rw [pow_two]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.two_pos (rank_le_of_card_two_pow L hL)))

/-- A uniform complement rank bound gives one binary choice per generator
for the possible actions on a normal Sylow-three subgroup. -/
theorem normal_three_complements_le_of_rank_bound (a rmax : ℕ) (R : FiniteGrp.{0} → Prop)
    (hrank : ∀ P : FiniteGrp.{0}, Nat.card P = 2 ^ a → R P → Group.rank P ≤ rmax) :
    gWith (HasNormalThreeWithComplement R) (3 * 2 ^ a) ≤ 2 ^ rmax * gWith R (2 ^ a) := by
  classical
  let Y (r : Fin (a + 1)) := classesWith (fun P => Group.rank P = r.val ∧ R P) (2 ^ a)
  have hd : Pairwise (fun r s => Disjoint (Y r) (Y s)) := by
    intro r s hrs
    rw [Set.disjoint_left]
    rintro _ ⟨P, ⟨_, hP, _⟩, rfl⟩ ⟨Q, ⟨_, hQ, _⟩, heq⟩
    obtain ⟨e⟩ := (cls_eq_iff Q P).mp heq
    exact hrs (Fin.ext (hP.symm.trans ((Group.rank_congr e).symm.trans hQ)))
  have hsum : ∑ r : Fin (a + 1), (Y r).ncard ≤ gWith R (2 ^ a) := by
    have hcard := Set.ncard_iUnion_of_finite (fun r => classesWith_finite _ _) hd
    rw [finsum_eq_sum_of_fintype] at hcard
    rw [← hcard]
    apply Set.ncard_le_ncard _ (classesWith_finite _ _)
    rintro c hc
    obtain ⟨r, P, ⟨hP, _, hR⟩, rfl⟩ := Set.mem_iUnion.mp hc
    exact ⟨P, ⟨hP, hR⟩, rfl⟩
  calc
    _ ≤ ∑ r : Fin (a + 1), 2 ^ r.val * (Y r).ncard :=
      normal_three_two_power_classes_le_sum_rank_of_complements a R
    _ ≤ ∑ r : Fin (a + 1), 2 ^ rmax * (Y r).ncard := by
      apply sum_le_sum
      intro r _
      by_cases h : (Y r).ncard = 0
      · simp [h]
      have hne : (Y r).Nonempty := Set.nonempty_of_ncard_ne_zero h
      obtain ⟨_, P, ⟨hP, hr, hR⟩, _⟩ := hne
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.two_pos (hr ▸ hrank P hP hR))
    _ = 2 ^ rmax * ∑ r : Fin (a + 1), (Y r).ncard := (mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ hsum

/-- The normal Sylow-three classes with a normal cyclic order-four generator
outside the Frattini subgroup of a complement have a bound using smaller
binary groups. -/
theorem normal_three_exceptional_complements_le (a : ℕ) :
    gWith (HasNormalThreeWithComplement HasNormalCyclicFourOutsideFrattini)
      (3 * 2 ^ (a + 1)) ≤ 2 ^ (3 * a + 1) * g (2 ^ a) := by
  calc
    _ ≤ 2 ^ (a + 1) * gWith HasNormalCyclicFourOutsideFrattini (2 ^ (a + 1)) :=
      normal_three_complements_le_of_rank_bound (a + 1) (a + 1) _
        (fun P hP _ => rank_le_of_card_two_pow P hP)
    _ ≤ 2 ^ (a + 1) * (g (2 ^ a) * (2 ^ a) ^ 2) := Nat.mul_le_mul_left _
      (gWith_normal_cyclic_four_outside_frattini_le a)
    _ = _ := by
      rw [← pow_mul, mul_comm (g (2 ^ a)), ← mul_assoc, ← pow_add]
      congr 2
      omega

end Erdos1160

/-- info: 'Erdos1160.exists_index_two_of_normal_zpowers_order_four_not_mem_frattini' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_index_two_of_normal_zpowers_order_four_not_mem_frattini

/-- info: 'Erdos1160.gWith_normal_cyclic_four_outside_frattini_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_normal_cyclic_four_outside_frattini_le

/-- info: 'Erdos1160.normal_three_exceptional_complements_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_three_exceptional_complements_le
