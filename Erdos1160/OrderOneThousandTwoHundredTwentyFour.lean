module

public import Erdos1160.NormalPrime

import Erdos1160.OrderOneThousandTwoHundredTwentyFourStabilizer
import Erdos1160.OrderSeventyTwoFifty
import Erdos1160.OrderSixHundredTwelve
import Erdos1160.OrderSixtyNormalFive
import Erdos1160.PrimeSquareAutOrder
import Erdos1160.SplitActionCount
import Erdos1160.TwiceCentralPrimePowerSharp

import all Erdos1160.DihedralBinaryKernelCount
import all Erdos1160.OrderThreeHundredSixtyNormalPrime
import Mathlib.GroupTheory.Perm.Finite

/-!
# Groups of order one thousand two hundred twenty-four

The Sylow seventeen subgroup is normal, its conjugation action has
kernel of order two or four, or the action is faithful. In the faithful
case the fixed marked stabilizer and a permutation exchanging two
marked points determine the group.
-/

@[expose] public section

open Equiv Subgroup MulAction

namespace Erdos1160

private def HasFaithfulOrder1224SylowAction (G : FiniteGrp.{0}) : Prop :=
  Nat.card (Sylow 17 G) = 18 ∧ Function.Injective (MulAction.toPermHom G (Sylow 17 G))

private def HasNormalOrderFour1224 (G : FiniteGrp.{0}) : Prop :=
  ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 4

private theorem order1224_sylow_cases (G : FiniteGrp.{0}) (hG : Nat.card G = 1224) :
    HasNormalPrime 17 G ∨ HasNormalPrime 2 G ∨ HasNormalOrderFour1224 G ∨ HasFaithfulOrder1224SylowAction G := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let P : Sylow 17 G := default
  have hP (Q : Sylow 17 G) : Nat.card Q = 17 ∧ Q.index = 72 :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 72) hG (by decide)
  have hd : Nat.card (Sylow 17 G) ∣ 72 := (hP P).2 ▸ P.card_dvd_index
  have htest : ∀ n : Fin 73, (n : ℕ) ∣ 72 → (n : ℕ) ≡ 1 [MOD 17] →
      (n : ℕ) = 1 ∨ (n : ℕ) = 18 := by decide +kernel
  have hc : Nat.card (Sylow 17 G) = 1 ∨ Nat.card (Sylow 17 G) = 18 :=
    htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd (card_sylow_modEq_one 17 G)
  rcases hc with hc | hc
  · let : Subsingleton (Sylow 17 G) := Finite.card_le_one_iff_subsingleton.mp hc.le
    exact Or.inl ⟨P, P.normal_of_subsingleton, (hP P).1⟩
  let f := MulAction.toPermHom G (Sylow 17 G)
  let N := Subgroup.normalizer (P : Set G)
  have hle : f.ker ≤ N := by
    intro g hg
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun u : Equiv.Perm (Sylow 17 G) => u P) (MonoidHom.mem_ker.mp hg)
  have hN : Nat.card N = 68 := by
    have h := N.card_mul_index
    change Nat.card N * (Subgroup.normalizer (P : Set G)).index = _ at h
    rw [← P.card_eq_index_normalizer, hc, hG] at h
    omega
  have hk17 : ¬ 17 ∣ Nat.card f.ker :=
    not_dvd_card_sylow_action_ker_of_card_eq_prime (fun Q => (hP Q).1) (by rw [hc]; decide)
  have hk68 : Nat.card f.ker ∣ 68 := hN ▸ Subgroup.card_dvd_of_le hle
  have htest : ∀ n : Fin 69, (n : ℕ) ∣ 68 → ¬ 17 ∣ (n : ℕ) → (n : ℕ) = 1 ∨ (n : ℕ) = 2 ∨ (n : ℕ) = 4 := by
    decide +kernel
  rcases htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hk68)⟩ hk68 hk17 with hk | hk | hk
  · exact Or.inr (Or.inr (Or.inr ⟨hc, (MonoidHom.ker_eq_bot_iff f).mp (f.ker.eq_bot_of_card_eq hk)⟩))
  · exact Or.inr (Or.inl ⟨f.ker, inferInstance, hk⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨f.ker, inferInstance, hk⟩))

/-- The faithful action has the fixed marked point stabilizer. -/
private theorem exists_order1224_marked_image (G : FiniteGrp.{0}) (hG : Nat.card G = 1224)
    (hfaithful : HasFaithfulOrder1224SylowAction G) :
    ∃ I : Subgroup (Perm (Fin 18)), Nonempty (G ≃* I) ∧
      order1224PrimeSubgroup ≤ order1224MarkedStabilizer ∧
      order1224MarkedStabilizer ≤ normalizer (order1224PrimeSubgroup : Set (Perm (Fin 18))) ∧
      Nat.card order1224MarkedStabilizer = 68 ∧
      order1224MarkedStabilizer = I ⊓ stabilizer (Perm (Fin 18)) order1224MarkedPoint ∧
      ∀ i : Fin 18, ∃ y ∈ I, y order1224MarkedPoint = i := by
  classical
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let P : Sylow 17 G := default
  have hP : Nat.card P = 17 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 72) hG (by decide)).1
  obtain ⟨hcount, hu⟩ := hfaithful
  let u := MulAction.toPermHom G (Sylow 17 G)
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) 17 (by rw [hP])
  have hz' : orderOf (z : G) = 17 := (Subgroup.orderOf_coe z).trans hz
  have hzP : zpowers (z : G) = (P : Subgroup G) := by
    apply eq_of_le_of_card_ge (zpowers_le.mpr z.property)
    rw [Nat.card_zpowers, hz', hP]
  let e : Sylow 17 G ≃ Fin 18 := (Finite.equivFin (Sylow 17 G)).trans (finCongr hcount)
  let v := e.permCongrHom.toMonoidHom.comp u
  have hv : Function.Injective v := e.permCongrHom.injective.comp hu
  have hvord : orderOf (v z) = 17 := (orderOf_injective v hv (z : G)).trans hz'
  have hvcycle : (v z).IsCycle := Perm.isCycle_of_prime_order'
    (by rw [hvord]; decide) (by rw [hvord, Fintype.card_fin]; decide)
  have htype : (v z).cycleType = order1224Cycle.cycleType := by
    rw [hvcycle.cycleType, ← hvcycle.orderOf, hvord, cycleType_order1224Cycle]
  obtain ⟨c, hc⟩ := isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr htype)
  let e' := e.trans c
  let f := e'.permCongrHom.toMonoidHom.comp u
  have hf : Function.Injective f := e'.permCongrHom.injective.comp hu
  have hfz : f z = order1224Cycle := hc
  have haction (x : G) (Q : Sylow 17 G) : f x (e' Q) = e' (x • Q) := by
    change (e'.permCongr (u x)) (e' Q) = _
    simp [u]
  have hfix : e' P = order1224MarkedPoint := by
    apply (order1224Cycle_fixed_iff _).mp
    rw [← hfz, haction, Sylow.smul_eq_iff_mem_normalizer.mpr (le_normalizer z.property)]
  have hfP : (P : Subgroup G).map f = order1224PrimeSubgroup := by
    rw [← hzP, MonoidHom.map_zpowers, hfz]
    rfl
  let H := normalizer (P : Set G)
  let S := H.map f
  have hC : order1224PrimeSubgroup ≤ S := hfP ▸ map_mono le_normalizer
  have hSN : S ≤ normalizer (order1224PrimeSubgroup : Set (Perm (Fin 18))) :=
    hfP ▸ le_normalizer_map f
  have hH : Nat.card H = 68 := by
    have hh := H.card_mul_index
    change Nat.card H * (normalizer (P : Set G)).index = _ at hh
    rw [← P.card_eq_index_normalizer, hcount, hG] at hh
    omega
  have hScard : Nat.card S = 68 := (Subgroup.card_map_of_injective hf).trans hH
  have hmark : order1224MarkedStabilizer = S := order1224_marked_stabilizer_eq hC hSN hScard
  have hS : S = f.range ⊓ stabilizer (Perm (Fin 18)) order1224MarkedPoint := by
    ext y
    change (∃ x ∈ H, f x = y) ↔
      (∃ x, f x = y) ∧ y order1224MarkedPoint = order1224MarkedPoint
    have hiff (x : G) : x ∈ H ↔ f x order1224MarkedPoint = order1224MarkedPoint := by
      change x ∈ normalizer (P : Set G) ↔ _
      rw [← hfix, ← Sylow.smul_eq_iff_mem_normalizer, haction]
      exact e'.injective.eq_iff.symm
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, (hiff x).mp hx⟩
    · rintro ⟨⟨x, rfl⟩, hx⟩
      exact ⟨x, (hiff x).mpr hx, rfl⟩
  refine ⟨f.range, ⟨MonoidHom.ofInjective hf⟩, hmark.symm ▸ hC, hmark.symm ▸ hSN,
    hmark.symm ▸ hScard, hmark.trans hS, ?_⟩
  intro i
  obtain ⟨x, hx⟩ := MulAction.exists_smul_eq G P (e'.symm i)
  refine ⟨f x, ⟨x, rfl⟩, ?_⟩
  rw [← hfix, haction, hx, e'.apply_symm_apply]

/-- The marked point stabilizer and a permutation moving the marked point
to zero generate the full image. -/
private theorem order1224_image_eq_sup_stabilizer {I : Subgroup (Perm (Fin 18))}
    {y : Perm (Fin 18)} (hS : order1224MarkedStabilizer =
      I ⊓ stabilizer (Perm (Fin 18)) order1224MarkedPoint)
    (hP : order1224PrimeSubgroup ≤ order1224MarkedStabilizer)
    (hy : y ∈ I) (hy0 : y order1224MarkedPoint = 0) :
    I = order1224MarkedStabilizer ⊔ zpowers y := by
  let S := order1224MarkedStabilizer
  change S = _ at hS
  have hSI : S ≤ I := hS.symm ▸ inf_le_left
  have hleft : S ≤ S ⊔ zpowers y := le_sup_left
  have hright : zpowers y ≤ S ⊔ zpowers y := le_sup_right
  apply le_antisymm ?_ (sup_le hSI (zpowers_le.mpr hy))
  intro g hg
  by_cases hfix : g order1224MarkedPoint = order1224MarkedPoint
  · exact hleft (hS.symm ▸ show g ∈ I ⊓ stabilizer (Perm (Fin 18)) order1224MarkedPoint
      from ⟨hg, hfix⟩)
  obtain ⟨k, hk⟩ := isCycle_order1224Cycle.exists_pow_eq
    (mt (order1224Cycle_fixed_iff 0).mp (by decide))
    (mt (order1224Cycle_fixed_iff (g order1224MarkedPoint)).mp hfix)
  let w := order1224Cycle ^ k * y
  have hw0 : w order1224MarkedPoint = g order1224MarkedPoint := by
    change (order1224Cycle ^ k) (y order1224MarkedPoint) = _
    rw [hy0, hk]
  have hwS : w ∈ S ⊔ zpowers y :=
    (S ⊔ zpowers y).mul_mem
      (hleft (S.pow_mem (hP (mem_zpowers order1224Cycle)) k))
      (hright (mem_zpowers y))
  have hwI := (sup_le hSI (zpowers_le.mpr hy)) hwS
  have hwg : w⁻¹ * g ∈ S := by
    rw [hS]
    refine ⟨I.mul_mem (I.inv_mem hwI) hg, ?_⟩
    change (w⁻¹ * g) order1224MarkedPoint = order1224MarkedPoint
    rw [Perm.mul_apply, ← hw0]
    exact w.symm_apply_apply _
  have h := (S ⊔ zpowers y).mul_mem hwS (hleft hwg)
  rwa [mul_inv_cancel_left] at h

/-- In the faithful marked image, a choice of mover can swap the two points. -/
private theorem exists_order1224_swap_mover {I : Subgroup (Perm (Fin 18))}
    (hS : order1224MarkedStabilizer = I ⊓ stabilizer (Perm (Fin 18)) order1224MarkedPoint)
    (hP : order1224PrimeSubgroup ≤ order1224MarkedStabilizer)
    (htrans : ∀ i : Fin 18, ∃ y ∈ I, y order1224MarkedPoint = i) :
    ∃ y ∈ I, y order1224MarkedPoint = 0 ∧ y 0 = order1224MarkedPoint := by
  obtain ⟨t, ht, ht0⟩ := htrans 0
  have hpre : t⁻¹ order1224MarkedPoint ≠ order1224MarkedPoint := by
    intro h
    have htfix := congrArg t h
    rw [show t (t⁻¹ order1224MarkedPoint) = order1224MarkedPoint from t.apply_symm_apply _,
      ht0] at htfix
    exact (by decide : order1224MarkedPoint ≠ 0) htfix
  obtain ⟨k, hk⟩ := isCycle_order1224Cycle.exists_pow_eq
    (mt (order1224Cycle_fixed_iff 0).mp (by decide))
    (mt (order1224Cycle_fixed_iff (t⁻¹ order1224MarkedPoint)).mp hpre)
  let w := order1224Cycle ^ k
  have hw : w ∈ order1224MarkedStabilizer :=
    order1224MarkedStabilizer.pow_mem (hP (mem_zpowers order1224Cycle)) k
  have hwI : w ∈ I := (hS ▸ hw).1
  have hwfix : w order1224MarkedPoint = order1224MarkedPoint := (hS ▸ hw).2
  refine ⟨t * w, I.mul_mem ht hwI, ?_, ?_⟩
  · rw [Perm.mul_apply, hwfix, ht0]
  · change t (w 0) = order1224MarkedPoint
    rw [show w 0 = t⁻¹ order1224MarkedPoint from hk]
    exact t.apply_symm_apply _

private theorem card_actions_on_four_at_three_hundred_six_le (N Q : FiniteGrp.{0})
    (hN : Nat.card N = 4) (hQ : Nat.card Q = 306) :
    Nat.card (Q →* MulAut N) ≤ 1296 := by
  let : Finite (MulAut N) := Finite.of_injective
    (fun f : MulAut N => (f : N → N)) DFunLike.coe_injective
  have hAut : Nat.card (MulAut N) ≤ 6 :=
    Nat.le_of_dvd (by decide) (card_mulAut_prime_square_dvd Nat.prime_two hN)
  have hrank : Group.rank Q ≤ 4 := by
    obtain ⟨s, hs, hcard⟩ := extend_generators (∅ : Finset Q)
    have hlen : (306 : ℕ).primeFactorsList.length = 4 := by decide +kernel
    exact (Group.rank_le hs).trans (by simpa [hQ, hlen] using hcard)
  calc
    _ ≤ Nat.card (MulAut N) ^ Group.rank Q := card_monoidHom_le_card_pow_rank
    _ ≤ 6 ^ Group.rank Q := Nat.pow_le_pow_left hAut _
    _ ≤ 1296 := Nat.pow_le_pow_right (by decide : 0 < 6) hrank

private theorem order1224_fixed_four_extensions_le (Q : FiniteGrp.{0})
    (hQ : Nat.card Q = 306) : gWith (ExtensionOfKernelOrder 4 Q) 1224 ≤ 10368 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 Q := default
  have ⟨hP, hidx⟩ : Nat.card P = 2 ^ 1 ∧ P.index = 153 :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 153) hQ (by decide)
  have h := gWith_by_kernel_le (fun N E => Nonempty (GroupExtension N E Q)) 4 1224 5184
  refine (h (fun N N' E e hS => ⟨changeKernel e hS.some⟩) ?_).trans_eq ?_
  · intro N hN
    let : IsMulCommutative N := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) hN
    let : CommGroup N := { (inferInstance : Group N) with mul_comm := IsMulCommutative.is_comm.comm }
    have hbound := gWith_abelian_extension_le_of_action_cover N Q (p := 2) (n := 1)
      (P : Subgroup Q) hP (by rw [hN, hidx]; decide) Set.univ (fun _ _ => ⟨1, Set.mem_univ _⟩)
    rw [Nat.card_coe_set_eq, Set.ncard_univ, hN, hQ] at hbound
    change gWith (fun E => Nonempty (GroupExtension N E Q)) 1224 ≤
      Nat.card (Q →* MulAut N) * 4 at hbound
    exact hbound.trans (Nat.mul_le_mul_right 4 (card_actions_on_four_at_three_hundred_six_le N Q hN hQ))
  · rw [show g 4 = 2 from g_prime_sq Nat.prime_two]

/-- A normal subgroup of order four contributes at most 663,552 classes
at order 1224. -/
private theorem gWith_order1224_normal_four_le : gWith HasNormalOrderFour1224 1224 ≤ 663552 := by
  let A := HasNormalOrderFour1224
  let B (G : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = 306 ∧ True ∧ ExtensionOfKernelOrder 4 Q G
  have hcover : classesWith A 1224 ⊆ classesWith B 1224 := by
    rintro _ ⟨G, ⟨hG, N, hNnormal, hN⟩, rfl⟩
    let : N.Normal := hNnormal
    have hQ : Nat.card (G ⧸ N) = 306 := by
      rw [← N.index_eq_card, N.index_eq_card_div, hG, hN]
    exact ⟨G, ⟨hG, FiniteGrp.of (G ⧸ N), hQ, trivial,
      hN ▸ extensionOfKernelOrder_of_quotient N (MulEquiv.refl _)⟩, rfl⟩
  have hB := gWith_extensionOfKernelOrder_by_restricted_quotient_le (fun _ => True)
    4 306 10368 (fun Q hQ _ => order1224_fixed_four_extensions_le Q hQ)
  have hg : gWith (fun _ => True) 306 = g 306 := by simp [gWith, g]
  rw [hg] at hB
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans
    (hB.trans (Nat.mul_le_mul_right 10368 g_three_hundred_six_le_64))

private def order1224MoverPermutations : Set (Perm (Fin 18)) :=
  {t | t order1224MarkedPoint = 0 ∧ t 0 = order1224MarkedPoint}

private theorem card_order1224MoverPermutations_le : Nat.card order1224MoverPermutations ≤ 20922789888000 := by
  classical
  let X := {i : Fin 18 // i ≠ order1224MarkedPoint ∧ i ≠ 0}
  have hstable (t : order1224MoverPermutations) (i : Fin 18) (hi : i ≠ order1224MarkedPoint ∧ i ≠ 0) :
      t.val i ≠ order1224MarkedPoint ∧ t.val i ≠ 0 :=
    ⟨fun h => hi.2 (t.val.injective (h.trans t.property.2.symm)),
      fun h => hi.1 (t.val.injective (h.trans t.property.1.symm))⟩
  let f (t : order1224MoverPermutations) : Perm X :=
    t.val.subtypePermOfFintype (hstable t)
  have hf : Function.Injective f := by
    intro s t h
    apply Subtype.ext
    apply Equiv.ext
    intro i
    by_cases hi : i = order1224MarkedPoint
    · subst i
      exact s.property.1.trans t.property.1.symm
    by_cases hi' : i = 0
    · subst i
      exact s.property.2.trans t.property.2.symm
    exact congrArg Subtype.val (Equiv.congr_fun h (⟨i, hi, hi'⟩ : X))
  have hX : Nat.card X = 16 := by
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  calc
    _ ≤ Nat.card (Perm X) := Nat.card_le_card_of_injective f hf
    _ = 20922789888000 := by rw [Nat.card_perm, hX]; decide

private theorem gWith_faithful_order1224_sylow_action_le :
    gWith HasFaithfulOrder1224SylowAction 1224 ≤ 20922789888000 := by
  classical
  let model (t : order1224MoverPermutations) :=
    cls (FiniteGrp.of ↥(order1224MarkedStabilizer ⊔ zpowers (t : Perm (Fin 18))))
  have hcover : classesWith HasFaithfulOrder1224SylowAction 1224 ⊆ Set.range model := by
    rintro _ ⟨G, ⟨hG, hf⟩, rfl⟩
    obtain ⟨I, ⟨e⟩, hP, _, _, hS, htrans⟩ := exists_order1224_marked_image G hG hf
    obtain ⟨y, hy, ha, h0⟩ := exists_order1224_swap_mover hS hP htrans
    let i : order1224MoverPermutations := ⟨y, ha, h0⟩
    refine ⟨i, (cls_eq_iff _ _).mpr ⟨?_⟩⟩
    exact (e.trans (MulEquiv.subgroupCongr (order1224_image_eq_sup_stabilizer hS hP hy ha))).symm
  calc
    _ ≤ (Set.range model).ncard := Set.ncard_le_ncard hcover (Set.finite_range model)
    _ ≤ Nat.card order1224MoverPermutations :=
      Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ ≤ _ := card_order1224MoverPermutations_le

private theorem order1224_normal_two_count_le : gWith (HasNormalPrime 2) 1224 ≤ 82577984 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := normal_prime_le_of_fixed_quotient_bound 2 612 8 (fun Q hQ => by
    have hAction : Nat.card (Q →* MulAut (CyclicPrime 2)) ≤ 1 := by
      have h := card_monoidHom_le_pow_rank (P := Q) (Q := MulAut (CyclicPrime 2))
      rw [cyclicPrime_aut_card, show (2 : ℕ) - 1 = 1 by decide, one_pow] at h
      exact h
    have hBound := prime_kernel_extensions_le_of_sylow_restriction 2 153 2 1 Q hQ (by decide) hAction
    have hbound : 1 * 2 ^ ((2 : ℕ) + 1).choose 2 = 8 := by decide
    simpa only [hQ, hbound] using hBound)
  exact h.trans (Nat.mul_le_mul_left 8 g_six_hundred_twelve_le)

private theorem order1224_normal_seventeen_count_le : gWith (HasNormalPrime 17) 1224 ≤ 400 := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := normal_prime_classes_le_of_actions_le 17 72 8 (by decide) (fun Q hQ => by
    let P : Sylow 3 Q := default
    have hP : Nat.card P = 9 ∧ P.index = 8 :=
      sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 8) hQ (by decide)
    exact (card_actions_on_prime_le_index_of_coprime 17 (P : Subgroup Q)
      (by rw [hP.1]; decide)).trans_eq hP.2)
  exact h.trans (Nat.mul_le_mul_left 8 g_seventy_two_le_fifty)

/-- There are at most 20922873129936 group classes at order 1224. -/
theorem g_one_thousand_two_hundred_twenty_four_le : g 1224 ≤ 20922873129936 := by
  let A := classesWith (HasNormalPrime 17) 1224
  let B := classesWith (HasNormalPrime 2) 1224
  let C := classesWith HasNormalOrderFour1224 1224
  let D := classesWith HasFaithfulOrder1224SylowAction 1224
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 1224} ⊆ A ∪ (B ∪ (C ∪ D)) := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order1224_sylow_cases G hG with h | h | h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨G, ⟨hG, h⟩, rfl⟩))
  have hfin : (A ∪ (B ∪ (C ∪ D))).Finite := (classesWith_finite _ _).union
    ((classesWith_finite _ _).union ((classesWith_finite _ _).union (classesWith_finite _ _)))
  calc
    _ ≤ (A ∪ (B ∪ (C ∪ D))).ncard := Set.ncard_le_ncard hcover hfin
    _ ≤ A.ncard + (B ∪ (C ∪ D)).ncard := Set.ncard_union_le _ _
    _ ≤ A.ncard + (B.ncard + (C ∪ D).ncard) := Nat.add_le_add_left (Set.ncard_union_le _ _) _
    _ ≤ A.ncard + (B.ncard + (C.ncard + D.ncard)) :=
      Nat.add_le_add_left (Nat.add_le_add_left (Set.ncard_union_le _ _) _) _
    _ ≤ _ := Nat.add_le_add order1224_normal_seventeen_count_le
      (Nat.add_le_add order1224_normal_two_count_le
        (Nat.add_le_add gWith_order1224_normal_four_le gWith_faithful_order1224_sylow_action_le))

end Erdos1160

/-- info: 'Erdos1160.g_one_thousand_two_hundred_twenty_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_one_thousand_two_hundred_twenty_four_le
