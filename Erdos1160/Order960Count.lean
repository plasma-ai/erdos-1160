module

public import Erdos1160.OddPartThreeSplitCount
public import Erdos1160.Order960Nonsolvable

import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.OrderOneHundredNinetyTwo
import Erdos1160.OrderSixty
import Erdos1160.OrderSixtyFourCount
import Erdos1160.OrderThirtySharp
import Erdos1160.OrderNinetySixNormalThree
import Erdos1160.Order960OddAction
import Erdos1160.SolvableOddCoreGenerators
import Erdos1160.SplitActionCount
import Erdos1160.SemidirectHallNormalizer
import all Erdos1160.OddFifteenActionCover
import all Erdos1160.OrderFiveOrbitCentralizer
import all Erdos1160.Order960Nonsolvable
import all Erdos1160.RestrictedQuotientExtensionCount
import all Erdos1160.SolvableOrderFourHundredEighty
import all Erdos1160.SolvableOrderOneTwenty

/-!
# The group count at order 960

The normal Sylow families and quotients of the 2-core of order
30 or 60 cover the solvable groups. In the order-60 quotient case
the core is elementary abelian if Sylow five is nonnormal.
-/

@[expose] public section

open CategoryTheory Finset GroupExtension SemidirectProduct

namespace Erdos1160

local instance order960CountPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance order960CountPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private abbrev Order960Complement := FiniteGrp.of (Multiplicative (ZMod 15))

private theorem card_order960Complement : Nat.card Order960Complement = 15 := by
  change Nat.card (Multiplicative (ZMod 15)) = 15
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- At most 1,119,879,168 isomorphism classes of groups of order 960 have a normal
Sylow 2-subgroup. -/
theorem normal_sylow_two_order960_classes_le :
    gWith HasNormalSylowTwo 960 ≤ 1119879168 := by
  let P (E : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 64 ∧
    HasSplitPresentation N Order960Complement E
  have hcover : classesWith HasNormalSylowTwo 960 ⊆ classesWith P 960 := by
    rintro _ ⟨G, ⟨hG, S, hS⟩, rfl⟩
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let : (S : Subgroup G).Normal := hS
    have hcard : Nat.card S = 64 ∧ S.index = 15 :=
      sylow_card_index_of_card_eq_prime_pow_mul S (a := 6) (k := 15) hG (by decide)
    have hcop : Nat.Coprime (Nat.card S) S.index := by rw [hcard.1, hcard.2]; decide
    obtain ⟨K, hK⟩ := Subgroup.exists_right_complement'_of_coprime hcop
    have hKcard : Nat.card K = 15 := hK.symm.index_eq_card.symm.trans hcard.2
    let : IsCyclic K := isCyclic_of_card_fifteen hKcard
    let B := Multiplicative (ZMod 15)
    let : IsCyclic B := inferInstanceAs (IsCyclic (Multiplicative (ZMod 15)))
    let e : K ≃* B := mulEquivOfCyclicCardEq (hKcard.trans card_order960Complement.symm)
    obtain ⟨φ, hφ⟩ : ∃ φ : B →* MulAut S, Nonempty (G ≃* S ⋊[φ] B) :=
      ⟨_, ⟨(SemidirectProduct.mulEquivSubgroup hK).symm.trans
        (SemidirectProduct.congr' (MulEquiv.refl S) e)⟩⟩
    exact ⟨G, ⟨hG, FiniteGrp.of S, hcard.1, φ, hφ⟩, rfl⟩
  have hbound : ∀ N : FiniteGrp.{0}, Nat.card N = 64 →
      gWith (HasSplitPresentation N Order960Complement) 960 ≤ 2 ^ 20 := by
    intro N hN
    obtain ⟨A, hA, hrep⟩ := exists_odd_fifteen_action_range_predicate
      (n := 6) hN card_order960Complement
    let : Finite (MulAut N) := Finite.of_injective
      (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
    let : Finite (Order960Complement →* MulAut N) := Finite.of_injective
      (fun f : Order960Complement →* MulAut N => (f : Order960Complement → MulAut N))
      DFunLike.coe_injective
    apply gWith_split_le_of_representatives N Order960Complement 960 (2 ^ 20)
    refine ⟨{f : Order960Complement →* MulAut N // A f.range}, inferInstance, Subtype.val, hA, ?_⟩
    intro φ
    obtain ⟨e, he⟩ := hrep φ
    exact ⟨⟨_, he⟩, ⟨SemidirectProduct.congr' e (MulEquiv.refl Order960Complement)⟩⟩
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans
    ((gWith_split_le_of_fixed_complement_bound Order960Complement 64 960 (2 ^ 20) hbound).trans
      (Nat.mul_le_mul_right (2 ^ 20) g_sixty_four_le_1068))

private theorem order960_normal_five_le : gWith (HasNormalPrime 5) 960 ≤ 4020480 :=
  (normal_prime_classes_le 5 192 (by decide)).trans
    (Nat.mul_le_mul_left 192 g_one_hundred_ninety_two_le)

private def Order960CoreQuotient (Q : FiniteGrp.{0}) : Prop :=
  Group.IsSolvable Q ∧ ∀ K : Subgroup Q, K.Normal → IsPGroup 2 K → K = ⊥

private def HasOrder960CoreQuotient (b : ℕ) (E : FiniteGrp.{0}) : Prop :=
  ∃ Q : FiniteGrp.{0}, Nat.card Q = 2 ^ b * 15 ∧ Order960CoreQuotient Q ∧
    ¬ HasNormalPrime 5 E ∧ ExtensionOfKernelOrder (2 ^ (6 - b)) Q E

private theorem exists_order960_core_quotient_split (Q : FiniteGrp.{0})
    {b : ℕ} (hQ : Nat.card Q = 2 ^ b * 15) (hcore : Order960CoreQuotient Q) :
    ∃ (H T : Subgroup Q) (φ : T →* MulAut H), Nonempty (H ⋊[φ] T ≃* Q) ∧
      Nat.card H = 15 ∧ Nat.card T = 2 ^ b ∧
      ∃ z : Fin (min b 2) → T, Subgroup.closure (Set.range z) = ⊤ := by
  let : Group.IsSolvable Q := hcore.1
  obtain ⟨H, hHnormal, hH, _, _⟩ :=
    exists_normal_abelian_odd_hall_of_card_two_pow_mul_nine_or_fifteen (Or.inr rfl) hQ hcore.2
  let : H.Normal := hHnormal
  let T : Sylow 2 Q := default
  have hT := (sylow_card_index_of_card_eq_prime_pow_mul T hQ (by decide : ¬ 2 ∣ 15)).1
  have hcop : (2 ^ b).Coprime 15 := (by decide : Nat.Coprime 2 15).pow_left b
  have hcomp : (T : Subgroup Q).IsComplement' H :=
    Subgroup.isComplement'_of_coprime (by rw [hT, hH, hQ]) (by rw [hT, hH]; exact hcop)
  let φ : T →* MulAut H := H.normalizerMonoidHom.comp
    (Subgroup.inclusion (H.normalizer_eq_top ▸ le_top))
  exact ⟨H, T, φ, ⟨SemidirectProduct.mulEquivSubgroup hcomp.symm⟩, hH, hT,
    exists_generators_sylow_two_of_solvable_odd_nine_or_fifteen T (Or.inr rfl) hQ hcore.2⟩

private theorem order960_core_sixteen_elementary {N H T : Type}
    [Group N] [Finite N] [Group H] [Finite H] [Group T] [Finite T]
    (hN : Nat.card N = 16) (hH : Nat.card H = 15) (hT : Nat.card T = 4)
    {φ : T →* MulAut H} {E : FiniteGrp.{0}} (S : GroupExtension N E (H ⋊[φ] T))
    (hE : ¬ HasNormalPrime 5 E) : Nonempty (N ≃* Order960Elementary) := by
  let : IsCyclic H := isCyclic_of_card_fifteen hH
  have hNpg := IsPGroup.of_card (p := 2) (n := 4) hN
  have hTpg := IsPGroup.of_card (p := 2) (n := 2) hT
  obtain ⟨D, _, _, _⟩ :=
    S.exists_semidirectSection_with_complementLift_in_two_subgroup_of_nine_or_fifteen
      (n := 4) (Or.inr rfl) hN hH hTpg
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := H) 5 (by rw [hH]; decide)
  let a := S.conjAct (D.normalLift y)
  have ha : orderOf a = 5 := by
    apply orderOf_eq_prime
    · change S.conjAct (D.normalLift y) ^ 5 = 1
      rw [← map_pow, ← map_pow, show y ^ 5 = 1 from hy ▸ pow_orderOf_eq_one y, map_one, map_one]
    · exact odd_lift_order_five_action_ne_one (n := 4) hN φ S D.normalLift
        D.normalLift_rightHom y hy hE
  have hr : Group.rank N = 4 := le_antisymm (rank_le_of_card_two_pow N (a := 4) hN)
    (four_le_rank_of_order_five hNpg a ha)
  obtain ⟨e⟩ := frattini_binary_coordinates hNpg
  have hsize : Nat.card N = Nat.card (N ⧸ frattini N) := by
    rw [card_frattini_quotient_two_pow_rank hNpg, hr, hN]
    rfl
  let p := QuotientGroup.mk' (frattini N)
  have hp : Function.Bijective p := (Nat.bijective_iff_surjective_and_card p).mpr
    ⟨QuotientGroup.mk'_surjective _, hsize⟩
  rw [hr] at e
  exact ⟨(MulEquiv.ofBijective p hp).trans e⟩

private theorem order960_core_thirty_fixed_quotient_le (Q : FiniteGrp.{0})
    (hQ : Nat.card Q = 30) (hcore : Order960CoreQuotient Q) :
    gWith (fun E => ¬ HasNormalPrime 5 E ∧ ExtensionOfKernelOrder 32 Q E) 960 ≤ 140083200 := by
  obtain ⟨H, T, φ, ⟨e⟩, hH, hT, z, hz⟩ := exists_order960_core_quotient_split (b := 1) Q hQ hcore
  have hsize : Nat.card (H ⋊[φ] T) = 30 := (Nat.card_congr e.toEquiv).trans hQ
  let P (N E : FiniteGrp.{0}) := ¬ HasNormalPrime 5 E ∧ Nonempty (GroupExtension N E (H ⋊[φ] T))
  have hcount := gWith_by_kernel_le P 32 960 1474560
    (by rintro N N' E u ⟨hn, ⟨S⟩⟩; exact ⟨hn, ⟨changeKernel u S⟩⟩)
    (by
      intro N hN
      have h := gWith_order960_small_core_fixed_kernel_le (n := 5) hN (by decide) hH hT φ z hz
      rw [hN, hsize, Nat.card_fin] at h
      exact h)
  refine (Higman.gWith_le_of_order_cover ?_).trans
    (hcount.trans (Nat.mul_le_mul_right _ g_thirty_two_le_ninety_five))
  rintro E _ ⟨hn, N, hN, ⟨S⟩⟩
  exact ⟨N, hN, hn, ⟨changeQuotient e.symm S⟩⟩

private theorem order960_core_sixty_fixed_quotient_le (Q : FiniteGrp.{0})
    (hQ : Nat.card Q = 60) (hcore : Order960CoreQuotient Q) :
    gWith (fun E => ¬ HasNormalPrime 5 E ∧ ExtensionOfKernelOrder 16 Q E) 960 ≤ 47185920 := by
  obtain ⟨H, T, φ, ⟨e⟩, hH, hT, z, hz⟩ := exists_order960_core_quotient_split (b := 2) Q hQ hcore
  have hsize : Nat.card (H ⋊[φ] T) = 60 := (Nat.card_congr e.toEquiv).trans hQ
  have hN : Nat.card Order960Elementary = 16 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
    decide
  have h := gWith_order960_small_core_fixed_kernel_le (n := 4) hN (by decide) hH hT φ z hz
  rw [hN, hsize, Nat.card_fin] at h
  refine (Higman.gWith_le_of_order_cover ?_).trans h
  rintro E _ ⟨hn, N, hN', ⟨S⟩⟩
  let U := changeQuotient e.symm S
  obtain ⟨u⟩ := order960_core_sixteen_elementary hN' hH hT U hn
  exact ⟨hn, ⟨changeKernel u.symm U⟩⟩

private theorem order960_core_quotient_count (b B : ℕ)
    (hB : ∀ Q : FiniteGrp.{0}, Nat.card Q = 2 ^ b * 15 → Order960CoreQuotient Q →
      gWith (fun E => ¬ HasNormalPrime 5 E ∧ ExtensionOfKernelOrder (2 ^ (6 - b)) Q E) 960 ≤ B) :
    gWith (HasOrder960CoreQuotient b) 960 ≤ g (2 ^ b * 15) * B := by
  let P (Q E : FiniteGrp.{0}) := Order960CoreQuotient Q ∧
    ¬ HasNormalPrime 5 E ∧ ExtensionOfKernelOrder (2 ^ (6 - b)) Q E
  apply gWith_by_kernel_le P
  · rintro Q Q' E u ⟨⟨hs, hf⟩, hn, N, hN, ⟨S⟩⟩
    let : Group.IsSolvable Q := hs
    have hs' : Group.IsSolvable Q' := Group.isSolvable_of_surjective
      (f := u.symm.toMonoidHom) u.symm.surjective
    have hf' (K : Subgroup Q') (hK : K.Normal) (hp : IsPGroup 2 K) : K = ⊥ := by
      have hN' : (K.map u.toMonoidHom).Normal := hK.map u.toMonoidHom u.surjective
      have he := hf (K.map u.toMonoidHom) hN' (hp.map u.toMonoidHom)
      exact (K.map_eq_bot_iff_of_injective (f := u.toMonoidHom) u.injective).mp he
    exact ⟨⟨hs', hf'⟩, hn, N, hN, ⟨changeQuotient u.symm S⟩⟩
  · intro Q hQ
    by_cases hcore : Order960CoreQuotient Q
    · simpa only [P, hcore, true_and] using hB Q hQ hcore
    · simp [gWith, P, hcore]

private theorem order960_solvable_cover (E : FiniteGrp.{0}) (hE : Nat.card E = 960)
    (hs : Group.IsSolvable E) :
    HasNormalPrime 5 E ∨ HasNormalSylowTwo E ∨
      HasOrder960CoreQuotient 1 E ∨ HasOrder960CoreQuotient 2 E := by
  let : Group.IsSolvable E := hs
  by_cases h5 : HasNormalPrime 5 E
  · exact Or.inl h5
  let P : Sylow 2 E := default
  let K := P.normalCore
  let Q := FiniteGrp.of (E ⧸ K)
  obtain ⟨b, hb, hQ, hb3⟩ := exists_card_solvable_sylowCore_quotient_odd_nine_or_fifteen
    P (a := 6) (Or.inr rfl) hE
  have hK : Nat.card K = 2 ^ (6 - b) := by
    have hprod := K.card_mul_index
    rw [K.index_eq_card, hQ, hE, ← mul_assoc] at hprod
    change Nat.card K * 2 ^ b * 15 = 2 ^ 6 * 15 at hprod
    have hpow := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 15) hprod
    have hcmp : 2 ^ (6 - b) * 2 ^ b = 2 ^ 6 := by
      rw [← pow_add, Nat.sub_add_cancel hb]
    exact Nat.eq_of_mul_eq_mul_right (by positivity) (hpow.trans hcmp.symm)
  have hsQ : Group.IsSolvable Q := (isSolvable_iff_sylow_core_quotient P).mp hs
  have hcore : Order960CoreQuotient Q := ⟨hsQ, fun L hn hp =>
    @normal_pgroup_eq_bot_sylowCore_quotient _ _ 2 _ P L hn hp⟩
  have hExt : ExtensionOfKernelOrder (2 ^ (6 - b)) Q E :=
    hK ▸ extensionOfKernelOrder_of_quotient K (MulEquiv.refl _)
  change b ≤ 3 at hb3
  interval_cases b
  · let S : Sylow 2 E := Sylow.ofCard K (by rw [hK, hE]; decide +kernel)
    exact Or.inr (Or.inl ⟨S, inferInstanceAs K.Normal⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨Q, hQ, hcore, h5, hExt⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨Q, hQ, hcore, h5, hExt⟩))
  · let : Group.IsSolvable (E ⧸ K) := hsQ
    obtain ⟨T, hTnormal, hT⟩ := exists_normal_five_of_solvable_card_one_twenty hQ
    exact (h5 (normal_prime_of_quotient_prime K Nat.prime_five hK (by decide)
      (unique_five_count_of_small_binary (Or.inr (Or.inr rfl))) T hTnormal hT)).elim

/-- The solvable groups of order 960 have at most 3,052,624,128 classes. -/
theorem gWith_order960_solvable_le :
    gWith (fun E => Group.IsSolvable E) 960 ≤ 3052624128 := by
  let Q (i : Fin 4) (E : FiniteGrp.{0}) :=
    (![HasNormalPrime 5 E, HasNormalSylowTwo E,
      HasOrder960CoreQuotient 1 E, HasOrder960CoreQuotient 2 E] : Fin 4 → Prop) i
  have h := Higman.gWith_le_sum_of_order_cover Q (P := fun E => Group.IsSolvable E)
    (n := 960) (by
      intro E hE hs
      rcases order960_solvable_cover E hE hs with h | h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩)
  have h30 := (order960_core_quotient_count 1 140083200 order960_core_thirty_fixed_quotient_le).trans
    (Nat.mul_le_mul_right _ g_thirty_le_four)
  have h60 := (order960_core_quotient_count 2 47185920 order960_core_sixty_fixed_quotient_le).trans
    (Nat.mul_le_mul_right _ g_sixty_le_twenty_nine)
  rw [Fin.sum_univ_succ, Fin.sum_univ_three] at h
  change gWith (fun E => Group.IsSolvable E) 960 ≤
    gWith (HasNormalPrime 5) 960 + (gWith HasNormalSylowTwo 960 +
      gWith (HasOrder960CoreQuotient 1) 960 + gWith (HasOrder960CoreQuotient 2) 960) at h
  exact h.trans (Nat.add_le_add order960_normal_five_le
    (Nat.add_le_add (Nat.add_le_add normal_sylow_two_order960_classes_le h30) h60))

/-- There are at most 7,638,534,400 groups of order 960 up to isomorphism. -/
theorem order960_le : g 960 ≤ 7638534400 := by
  rw [g_eq_solvable_add_nonsolvable]
  exact Nat.add_le_add gWith_order960_solvable_le gWith_order960_nonsolvable_le

end Erdos1160

/-- info: 'Erdos1160.order960_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order960_le
