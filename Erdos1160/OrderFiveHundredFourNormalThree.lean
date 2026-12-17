module

public import Erdos1160.OrderOneHundredSixtyEight
public import Erdos1160.OrderThreeExtensionCount
import Erdos1160.OrderThreeExtensionTransfer
import Erdos1160.OrderThreeSection
import Erdos1160.SylowCore

/-!
# Groups of order 504 with a normal subgroup of order three

A Sylow subgroup of order three in the quotient has index 56. An action on
the cyclic kernel and the cube of a lift of a Sylow generator determine the
extension class. Restriction to a Sylow two subgroup bounds the number of
actions by eight.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private theorem card_mulAut_cyclic_three : Nat.card (MulAut (CyclicPrime 3)) = 2 := by
  rw [IsCyclic.card_mulAut, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  decide

private theorem card_actions_on_three_at_one_hundred_sixty_eight_le (Q : FiniteGrp.{0})
    (hQ : Nat.card Q = 168) : Nat.card (Q →* MulAut (CyclicPrime 3)) ≤ 8 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : IsCyclic (MulAut (CyclicPrime 3)) := isCyclic_of_prime_card card_mulAut_cyclic_three
  let : CommGroup (MulAut (CyclicPrime 3)) :=
    { (inferInstance : Group (MulAut (CyclicPrime 3))) with
      mul_comm := IsCyclic.isMulCommutative.is_comm.comm }
  let P : Sylow 2 Q := default
  have hP : Nat.card P = 8 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 21) hQ (by decide)).1
  let res (φ : Q →* MulAut (CyclicPrime 3)) := φ.comp (P : Subgroup Q).subtype
  have hres : Function.Injective res := by
    intro f g hfg
    let δ := f / g
    have hPle : (P : Subgroup Q) ≤ δ.ker := by
      intro x hx
      change f x / g x = 1
      exact div_eq_one.mpr (DFunLike.congr_fun hfg (⟨x, hx⟩ : P))
    have hd := Subgroup.card_dvd_of_le hPle
    rw [hP] at hd
    have hcard := Subgroup.card_ker_mul_card_range δ
    have hrange := δ.range.card_subgroup_dvd_card
    rw [card_mulAut_cyclic_three] at hrange
    rcases (Nat.dvd_prime Nat.prime_two).mp hrange with hr | hr
    · have hb := δ.range.eq_bot_of_card_eq hr
      apply MonoidHom.ext
      intro x
      have hx : δ x ∈ δ.range := ⟨x, rfl⟩
      rw [hb, Subgroup.mem_bot] at hx
      change f x / g x = 1 at hx
      exact div_eq_one.mp hx
    · rw [hr, hQ] at hcard
      omega
  let : Finite (MulAut (CyclicPrime 3)) := Finite.of_injective
    (fun e : MulAut (CyclicPrime 3) => (e : CyclicPrime 3 → CyclicPrime 3)) DFunLike.coe_injective
  let : Finite (P →* MulAut (CyclicPrime 3)) := Finite.of_injective
    (fun f : P →* MulAut (CyclicPrime 3) => (f : P → MulAut (CyclicPrime 3))) DFunLike.coe_injective
  exact (Nat.card_le_card_of_injective res hres).trans ((card_actions_on_prime_le 3 P).trans_eq hP)

private theorem exists_order_three_restriction_at_one_hundred_sixty_eight (Q : FiniteGrp.{0})
    (hQ : Nat.card Q = 168) :
    ∃ z : Q, orderOf z = 3 ∧ (Subgroup.zpowers z).index = 56 ∧
      ∀ φ : Q →* MulAut (CyclicPrime 3), Subgroup.zpowers z ≤ φ.ker := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 Q := default
  obtain ⟨hP, hi⟩ : Nat.card P = 3 ∧ P.index = 56 :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 56) hQ (by decide)
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) 3 (by rw [hP])
  have horder : orderOf (z : Q) = 3 := (Subgroup.orderOf_coe z).trans hz
  have hzp : Subgroup.zpowers (z : Q) = (P : Subgroup Q) := by
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr z.property)
    rw [Nat.card_zpowers, horder, hP]
  refine ⟨z, horder, by rw [hzp, hi], fun φ => Subgroup.zpowers_le.mpr ?_⟩
  let : Finite (MulAut (CyclicPrime 3)) := Finite.of_injective
    (fun e : MulAut (CyclicPrime 3) => (e : CyclicPrime 3 → CyclicPrime 3)) DFunLike.coe_injective
  have hd3 : orderOf (φ z) ∣ 3 := (orderOf_map_dvd φ _).trans horder.dvd
  have hd2 : orderOf (φ z) ∣ 2 := card_mulAut_cyclic_three ▸ orderOf_dvd_natCard (φ z)
  exact MonoidHom.mem_ker.mpr (orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes (by decide) hd3 hd2))

private theorem order_three_extensions_of_one_hundred_sixty_eight_le (Q : FiniteGrp.{0})
    (hQ : Nat.card Q = 168) : gWith (ExtensionOfKernelOrder 3 Q) 504 ≤ 24 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨z, hz, hi, hrestr⟩ := exists_order_three_restriction_at_one_hundred_sixty_eight Q hQ
  have hact := card_actions_on_three_at_one_hundred_sixty_eight_le Q hQ
  let : Finite (MulAut (CyclicPrime 3)) := Finite.of_injective
    (fun e : MulAut (CyclicPrime 3) => (e : CyclicPrime 3 → CyclicPrime 3)) DFunLike.coe_injective
  let : Finite (Q →* MulAut (CyclicPrime 3)) := Finite.of_injective
    (fun φ : Q →* MulAut (CyclicPrime 3) => (φ : Q → MulAut (CyclicPrime 3))) DFunLike.coe_injective
  have hthree : Nat.card (CyclicPrime 3) = 3 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let X := classesWith (ExtensionOfKernelOrder 3 Q) 504
  have hrep (x : X) : ∃ E : FiniteGrp.{0}, cls E = x.val ∧
      Nonempty (GroupExtension (CyclicPrime 3) E Q) := by
    obtain ⟨E, ⟨_, N, hN, ⟨S⟩⟩, he⟩ := x.property
    exact ⟨E, he, ⟨changeKernel (mulEquivOfPrimeCardEq hthree hN) S⟩⟩
  choose E hE S using hrep
  let encode (x : X) := ((S x).some.quotientActionOfCommKernel, (S x).some.orderThreeCube z)
  have hinj : Function.Injective encode := by
    intro x y h
    let U := (S x).some
    let V := (S y).some
    have ha : U.quotientActionOfCommKernel = V.quotientActionOfCommKernel := congrArg Prod.fst h
    have hc : U.orderThreeCube z = V.orderThreeCube z := congrArg Prod.snd h
    have he := GroupExtension.Section.mulEquiv_of_same_action_and_data_on_subgroup
      (U.orderThreeSection z) (V.orderThreeSection z)
      (U.orderThreeSection_one hz) (V.orderThreeSection_one hz)
      U.quotientActionOfCommKernel U.conjAct_eq_quotientActionOfCommKernel_comp
      (by rw [ha]; exact V.conjAct_eq_quotientActionOfCommKernel_comp)
      (Subgroup.zpowers z) (hrestr _) (by rw [hi]; decide)
      (GroupExtension.orderThreeSection_factorSet_eq_of_cube_eq U V hz hc)
    exact Subtype.ext ((hE x).symm.trans (((cls_eq_iff _ _).2 he).trans (hE y)))
  change Nat.card X ≤ 24
  calc
    _ ≤ Nat.card ((Q →* MulAut (CyclicPrime 3)) × CyclicPrime 3) :=
      Nat.card_le_card_of_injective encode hinj
    _ = Nat.card (Q →* MulAut (CyclicPrime 3)) * 3 := by rw [Nat.card_prod, hthree]
    _ ≤ 24 := Nat.mul_le_mul_right 3 hact

/-- At most 132,288 groups of order 504 have a normal subgroup of order three, up to isomorphism. -/
theorem normal_three_five_hundred_four_classes_le : gWith HasNormalThree 504 ≤ 132288 := by
  let P (E : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = 168 ∧ True ∧ ExtensionOfKernelOrder 3 Q E
  have hcover : classesWith HasNormalThree 504 ⊆ classesWith P 504 := by
    rintro _ ⟨G, ⟨hG, N, hNnormal, hN⟩, rfl⟩
    let : N.Normal := hNnormal
    have hQ : Nat.card (G ⧸ N) = 168 := by
      rw [← N.index_eq_card, N.index_eq_card_div, hG, hN]
    refine ⟨G, ⟨hG, FiniteGrp.of (G ⧸ N), hQ, trivial, ?_⟩, rfl⟩
    exact hN ▸ extensionOfKernelOrder_of_quotient N (MulEquiv.refl _)
  have h := gWith_extensionOfKernelOrder_by_restricted_quotient_le (fun _ => True)
    3 168 24 (fun Q hQ _ => order_three_extensions_of_one_hundred_sixty_eight_le Q hQ)
  have hg : gWith (fun _ => True) 168 = g 168 := by simp [gWith, g]
  rw [hg] at h
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans
    (h.trans (Nat.mul_le_mul_right 24 g_one_hundred_sixty_eight_le))

end Erdos1160

/-- info: 'Erdos1160.normal_three_five_hundred_four_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_three_five_hundred_four_classes_le
