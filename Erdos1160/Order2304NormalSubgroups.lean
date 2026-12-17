module

public import Erdos1160.NormalPrime
public import Erdos1160.OddPartThreeSplitCount

import Erdos1160.FrattiniSylowThree
import Erdos1160.Order256RankBudget
import Erdos1160.Order768ReducedNormalTwo
import Erdos1160.OrderNinetySixNormalThree
import Erdos1160.OrderOneHundredFortySeven
import Erdos1160.OrderThreeExtensionCount
import Erdos1160.OrderThreeExtensionTransfer
import Erdos1160.OrderThreeSection
import Erdos1160.SplitActionCount
import Erdos1160.TernaryPlaneAutEquiv
import Erdos1160.TernarySylowTwoTripleOrbits
import all Erdos1160.OrderNinetySixNormalTwo
import all Erdos1160.OrderTwoHundredEightyEightNormalNine

/-!
# Groups of order 2304 with a normal Sylow subgroup or normal subgroup of order three
-/

@[expose] public section

open scoped MatrixGroups

namespace Erdos1160

private theorem exists_odd_nine_split_of_normal_two (a : ℕ) (G : FiniteGrp.{0})
    (hG : Nat.card G = 2 ^ a * 9) (hn : HasNormalSylowTwo G) :
    ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ a ∧
      ∃ Q : FiniteGrp.{0}, Nat.card Q = 9 ∧ HasSplitPresentation N Q G := by
  obtain ⟨P, hPnormal⟩ := hn
  let : (P : Subgroup G).Normal := hPnormal
  obtain ⟨hP, hindex⟩ :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := a) (k := 9) hG (by decide)
  have hcop : Nat.Coprime (Nat.card P) P.index := by rw [hP, hindex]; exact (by decide : Nat.Coprime 2 9).pow_left a
  obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  exact ⟨FiniteGrp.of P, hP, FiniteGrp.of Q, hQ.symm.index_eq_card.symm.trans hindex,
    _, ⟨(SemidirectProduct.mulEquivSubgroup hQ).symm⟩⟩

/-- An order-nine complement has at most two generators. Its normalized images lie in a fixed Sylow three subgroup. -/
theorem normal_sylow_two_odd_nine_le (a : ℕ) (ha : a ≤ 9) :
    gWith HasNormalSylowTwo (2 ^ a * 9) ≤ g (2 ^ a) * (2 * 243 ^ 2) := by
  let R (E : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = (2 ^ a) ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = 9 ∧ True ∧ HasSplitPresentation N Q E
  have hcover : classesWith HasNormalSylowTwo (2 ^ a * 9) ⊆ classesWith R (2 ^ a * 9) := by
    rintro _ ⟨G, ⟨hG, h⟩, rfl⟩
    obtain ⟨N, hN, Q, hQ, hsplit⟩ := exists_odd_nine_split_of_normal_two a G hG h
    exact ⟨G, ⟨hG, N, hN, Q, hQ, trivial, hsplit⟩, rfl⟩
  have hB (N Q : FiniteGrp.{0}) (hN : Nat.card N = (2 ^ a)) (hQ : Nat.card Q = 9) :
      gWith (HasSplitPresentation N Q) (2 ^ a * 9) ≤ 243 ^ 2 := by
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let : Finite (MulAut N) := Finite.of_injective
      (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
    let S : Sylow 3 (MulAut N) := default
    have hR : Group.rank N ≤ 9 := (rank_le_of_card_two_pow N (a := a) hN).trans ha
    have hpart (r : Fin 10) : 3 ^ (r.val / 2 + (r.val / 2).factorial.factorization 3) ≤ 243 := by
      revert r
      decide +kernel
    have hS : Nat.card S ≤ 243 :=
      (Nat.le_of_dvd (by positivity) (card_sylow_three_mulAut_dvd_three_pow_frattini
        (IsPGroup.of_card (n := a) hN) S)).trans (hpart ⟨Group.rank N, Nat.lt_succ_of_le hR⟩)
    exact gWith_split_le_of_sylow_aut N Q (2 ^ a * 9) 243 2 (IsPGroup.of_card (n := 2) hQ)
      (rank_le_two_of_card_prime_sq Nat.prime_three hQ) S hS (by decide)
  have hR := gWith_split_le_of_kernel_and_complement_bounds
    (2 ^ a) 9 (2 ^ a * 9) (243 ^ 2) (fun _ => True) (fun _ _ _ _ => trivial) (fun N Q hN hQ _ => hB N Q hN hQ)
  calc
    _ ≤ gWith R (2 ^ a * 9) := Set.ncard_le_ncard hcover (classesWith_finite _ _)
    _ ≤ g (2 ^ a) * (g 9 * 243 ^ 2) := hR
    _ ≤ g (2 ^ a) * (2 * 243 ^ 2) := by rw [g_nine]

/-- At most 232,216,238,763,306 classes of order 2304 have normal Sylow two. -/
theorem order2304_normal_two_le :
    gWith HasNormalSylowTwo 2304 ≤ 232216238763306 :=
  (normal_sylow_two_odd_nine_le 8 (by decide)).trans
    (Nat.mul_le_mul_right _ order256_count_le_1966301197)

private theorem order_three_extensions_over_coprime_le (k : ℕ) (hk : k.Coprime 3) (Q : FiniteGrp.{0})
    (hQ : Nat.card Q = 3 * k) : gWith (ExtensionOfKernelOrder 3 Q) (3 * (3 * k)) ≤ (k * 3) := by
  classical
  let C := CyclicPrime 3
  have hC : Nat.card C = 3 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Finite (MulAut C) := Finite.of_injective
    (fun e : MulAut C => (e : C → C)) DFunLike.coe_injective
  let : Finite (Q →* MulAut C) := Finite.of_injective
    (fun φ : Q →* MulAut C => (φ : Q → MulAut C)) DFunLike.coe_injective
  let P : Sylow 3 Q := default
  obtain ⟨hP, hi⟩ : Nat.card P = 3 ∧ P.index = k :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := k) hQ (Nat.prime_three.coprime_iff_not_dvd.mp hk.symm)
  have hact : Nat.card (Q →* MulAut C) ≤ k :=
    (card_actions_on_prime_le_index_of_coprime 3 (P : Subgroup Q)
      (by rw [hP]; decide)).trans_eq hi
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) 3 (by rw [hP])
  have horder : orderOf (z : Q) = 3 := (Subgroup.orderOf_coe z).trans hz
  have hzP : Subgroup.zpowers (z : Q) = (P : Subgroup Q) := by
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr z.property)
    rw [Nat.card_zpowers, horder, hP]
  have hindex : (Subgroup.zpowers (z : Q)).index.Coprime 3 := by
    rwa [hzP, hi]
  have hkill (φ : Q →* MulAut C) : Subgroup.zpowers (z : Q) ≤ φ.ker := by
    apply Subgroup.zpowers_le.mpr
    have hAut : Nat.card (MulAut C) = 2 := by
      rw [IsCyclic.card_mulAut, hC]
      decide
    have hd3 : orderOf (φ z) ∣ 3 := (orderOf_map_dvd φ _).trans horder.dvd
    have hd2 : orderOf (φ z) ∣ 2 := hAut ▸ orderOf_dvd_natCard (φ z)
    exact MonoidHom.mem_ker.mpr (orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes (by decide) hd3 hd2))
  let X := classesWith (ExtensionOfKernelOrder 3 Q) (3 * (3 * k))
  have hrep (x : X) : ∃ E : FiniteGrp.{0}, cls E = x.val ∧
      Nonempty (GroupExtension C E Q) := by
    obtain ⟨E, ⟨_, N, hN, ⟨S⟩⟩, he⟩ := x.property
    exact ⟨E, he, ⟨changeKernel (mulEquivOfPrimeCardEq hC hN) S⟩⟩
  choose E hE S using hrep
  let encode (x : X) := ((S x).some.quotientActionOfCommKernel,
    (S x).some.orderThreeCube z)
  have hinj : Function.Injective encode := by
    intro x y h
    let A := (S x).some
    let B := (S y).some
    have ha : A.quotientActionOfCommKernel = B.quotientActionOfCommKernel :=
      congrArg Prod.fst h
    have hc : A.orderThreeCube z = B.orderThreeCube z := congrArg Prod.snd h
    have he := GroupExtension.Section.mulEquiv_of_same_action_and_data_on_subgroup
      (A.orderThreeSection z) (B.orderThreeSection z)
      (A.orderThreeSection_one horder) (B.orderThreeSection_one horder)
      A.quotientActionOfCommKernel A.conjAct_eq_quotientActionOfCommKernel_comp
      (by rw [ha]; exact B.conjAct_eq_quotientActionOfCommKernel_comp)
      (Subgroup.zpowers (z : Q)) (hkill _) hindex
      (GroupExtension.orderThreeSection_factorSet_eq_of_cube_eq A B horder hc)
    exact Subtype.ext ((hE x).symm.trans (((cls_eq_iff _ _).2 he).trans (hE y)))
  change Nat.card X ≤ (k * 3)
  calc
    _ ≤ Nat.card ((Q →* MulAut C) × C) := Nat.card_le_card_of_injective encode hinj
    _ = Nat.card (Q →* MulAut C) * 3 := by rw [Nat.card_prod, hC]
    _ ≤ (k * 3) := Nat.mul_le_mul_right 3 hact

/-- A cyclic normal kernel of order three is counted by its quotient action and one lifted cube. -/
theorem normal_three_odd_nine_le (k : ℕ) (hk : k.Coprime 3) :
    gWith HasNormalThree (3 * (3 * k)) ≤ g (3 * k) * (k * 3) := by
  let R (E : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = (3 * k) ∧
    True ∧ ExtensionOfKernelOrder 3 Q E
  have hcover : classesWith HasNormalThree (3 * (3 * k)) ⊆ classesWith R (3 * (3 * k)) := by
    rintro _ ⟨G, ⟨hG, N, hNnormal, hN⟩, rfl⟩
    let : N.Normal := hNnormal
    have hQ : Nat.card (G ⧸ N) = (3 * k) := by
      rw [← N.index_eq_card, N.index_eq_card_div, hG, hN]
      omega
    refine ⟨G, ⟨hG, FiniteGrp.of (G ⧸ N), hQ, trivial, ?_⟩, rfl⟩
    exact hN ▸ extensionOfKernelOrder_of_quotient N (MulEquiv.refl _)
  have h := gWith_extensionOfKernelOrder_by_restricted_quotient_le (fun _ => True)
    3 (3 * k) (k * 3) (fun Q hQ _ => order_three_extensions_over_coprime_le k hk Q hQ)
  have hg : gWith (fun _ => True) (3 * k) = g (3 * k) := by simp [gWith, g]
  rw [hg] at h
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans h

/-- At most 20,666,294,353,152 groups of order 2304 have a normal subgroup of order three. -/
theorem order2304_normal_three_le :
    gWith HasNormalThree 2304 ≤ 20666294353152 :=
  (normal_three_odd_nine_le 256 (by decide)).trans (Nat.mul_le_mul_right 768 g_order768_le_reduced)

private theorem cyclic_nine_binary_splits_le (a : ℕ) (Q : FiniteGrp.{0}) (hQ : Nat.card Q = (2 ^ a)) :
    gWith (HasSplitPresentation CyclicNine Q) (2 ^ a * 9) ≤ (2 ^ a) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut CyclicNine) := Finite.of_injective
    (fun e : MulAut CyclicNine => (e : CyclicNine → CyclicNine)) DFunLike.coe_injective
  let S : Sylow 2 (MulAut CyclicNine) := default
  have hA : Nat.card (MulAut CyclicNine) = 6 := by
    change Nat.card (MulAut (Multiplicative (ZMod 9))) = 6
    rw [IsCyclic.card_mulAut, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    decide +kernel
  have hS : Nat.card S ≤ 2 := by
    rw [S.card_eq_multiplicity, hA]
    decide +kernel
  exact gWith_split_le_of_sylow_aut CyclicNine Q (2 ^ a * 9) 2 a (IsPGroup.of_card (n := a) hQ)
    (rank_le_of_card_two_pow Q hQ) S hS (by decide)

/-- Split the normal order-nine subgroup into its cyclic and elementary abelian models. -/
theorem normal_nine_binary_complement_le (a : ℕ) :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) (2 ^ a * 9) ≤
      g (2 ^ a) * (2 ^ a) + g (2 ^ a) * 16 ^ a := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨S, hS, _, _⟩ := exists_sylow_two_ternary_two_triple_orbits
  let e : GL (Fin 2) (ZMod 3) ≃* MulAut TernaryPlane := ternaryPlaneAutEquiv
  let T : Sylow 2 (MulAut TernaryPlane) := S.mapSurjective (f := e.toMonoidHom) e.surjective
  let eT : S ≃* T := S.toSubgroup.equivMapOfInjective e.toMonoidHom e.injective
  have hT : Nat.card T = 16 := (Nat.card_congr eT.toEquiv).symm.trans hS
  let C (G : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = (2 ^ a) ∧
    HasSplitPresentation CyclicNine Q G
  let L (G : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = (2 ^ a) ∧
    HasSplitPresentation TernaryPlane Q G
  have hC : gWith C (2 ^ a * 9) ≤ g (2 ^ a) * (2 ^ a) := by
    exact gWith_by_kernel_le _ (2 ^ a) (2 ^ a * 9) (2 ^ a) (split_transport_complement CyclicNine)
      (cyclic_nine_binary_splits_le a)
  have hL : gWith L (2 ^ a * 9) ≤ g (2 ^ a) * 16 ^ a := by
    exact gWith_by_kernel_le _ (2 ^ a) (2 ^ a * 9) (16 ^ a) (split_transport_complement TernaryPlane)
      (fun Q hQ => gWith_split_le_of_sylow_aut TernaryPlane Q (2 ^ a * 9) 16 a
        (IsPGroup.of_card (n := a) hQ) (rank_le_of_card_two_pow Q hQ) T hT.le
        (by decide))
  let P (G : FiniteGrp.{0}) := ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9
  have hcover : classesWith P (2 ^ a * 9) ⊆ classesWith C (2 ^ a * 9) ∪ classesWith L (2 ^ a * 9) := by
    rintro _ ⟨G, ⟨hG, N, hNormal, hN⟩, rfl⟩
    let : N.Normal := hNormal
    have hindex : N.index = (2 ^ a) := by
      have h := N.card_mul_index
      rw [hN, hG, mul_comm (2 ^ a)] at h
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 9) h
    have hcop : (Nat.card N).Coprime N.index := by rw [hN, hindex]; exact (by decide : Nat.Coprime 9 2).pow_right a
    obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime hcop
    have hQcard : Nat.card Q = (2 ^ a) := hQ.symm.index_eq_card.symm.trans hindex
    let u := (SemidirectProduct.mulEquivSubgroup hQ).symm
    rcases order_prime_square_models Nat.prime_three (FiniteGrp.of N) hN with h | h
    · obtain ⟨v⟩ := h
      let w : N ≃* CyclicNine := v
      let t := u.trans (SemidirectProduct.congr' w (MulEquiv.refl Q))
      exact Or.inl ⟨G, ⟨hG, FiniteGrp.of Q, hQcard, _, ⟨t⟩⟩, rfl⟩
    · obtain ⟨v⟩ := h
      let w : N ≃* TernaryPlane := v
      let t := u.trans (SemidirectProduct.congr' w (MulEquiv.refl Q))
      exact Or.inr ⟨G, ⟨hG, FiniteGrp.of Q, hQcard, _, ⟨t⟩⟩, rfl⟩
  calc
    _ ≤ (classesWith C (2 ^ a * 9) ∪ classesWith L (2 ^ a * 9)).ncard :=
      Set.ncard_le_ncard hcover ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ gWith C (2 ^ a * 9) + gWith L (2 ^ a * 9) := Set.ncard_union_le _ _
    _ ≤ g (2 ^ a) * (2 ^ a) + g (2 ^ a) * 16 ^ a := by omega

/-- At most 8,445,199,838,573,759,744 groups of order 2304 have a normal subgroup of order nine. -/
theorem order2304_normal_nine_le :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) 2304 ≤
      8445199838573759744 := by
  calc
    _ ≤ g 256 * 256 + g 256 * 16 ^ 8 := by
      simpa only [show (2 : ℕ) ^ 8 = 256 by decide, show 256 * 9 = 2304 by decide] using
        normal_nine_binary_complement_le 8
    _ ≤ 1966301197 * 256 + 1966301197 * 16 ^ 8 := Nat.add_le_add
      (Nat.mul_le_mul_right 256 order256_count_le_1966301197)
      (Nat.mul_le_mul_right (16 ^ 8) order256_count_le_1966301197)
    _ = _ := by decide +kernel

end Erdos1160

/--
info: 'Erdos1160.order2304_normal_two_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order2304_normal_two_le

/--
info: 'Erdos1160.order2304_normal_three_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order2304_normal_three_le

/--
info: 'Erdos1160.order2304_normal_nine_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order2304_normal_nine_le
