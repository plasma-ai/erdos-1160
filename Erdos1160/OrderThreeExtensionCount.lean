module

public import Erdos1160.OrderSixtyNormalFive
public import Erdos1160.RestrictedQuotientExtensionCount
import Erdos1160.PointwiseSix
import Erdos1160.SylowCore

/-!
# Counting order-three extensions of groups of order 48

The action on the kernel kills the Sylow subgroup of order three, leaving
at most sixteen actions. A kernel-valued code for the restricted extension
then gives at most forty-eight classes over each quotient.
-/

@[expose] public section

namespace GroupExtension

variable {N E Q : Type*} [CommGroup N] [Group E] [Group Q]

theorem ker_rightHom_le_ker_conjAct (S : GroupExtension N E Q) :
    S.rightHom.ker ≤ S.conjAct.ker := by
  intro x hx
  rw [← S.range_inl_eq_ker_rightHom] at hx
  obtain ⟨n, rfl⟩ := hx
  apply MonoidHom.mem_ker.mpr
  ext y
  apply S.inl_injective
  rw [S.inl_conjAct_comm, MulAut.one_apply, ← map_inv, ← map_mul, ← map_mul,
    mul_comm n y, mul_assoc, mul_inv_cancel, mul_one]

/-- The conjugation action on an abelian kernel descends to the quotient. -/
noncomputable def quotientActionOfCommKernel (S : GroupExtension N E Q) : Q →* MulAut N :=
  S.rightHom.liftOfSurjective S.rightHom_surjective ⟨S.conjAct, ker_rightHom_le_ker_conjAct S⟩

theorem conjAct_eq_quotientActionOfCommKernel_comp (S : GroupExtension N E Q) :
    S.conjAct = S.quotientActionOfCommKernel.comp S.rightHom := by
  symm
  simp only [quotientActionOfCommKernel, MonoidHom.liftOfSurjective,
    MonoidHom.liftOfRightInverse_comp]

end GroupExtension

open CategoryTheory

namespace Erdos1160

private theorem card_cyclic_three : Nat.card (CyclicPrime 3) = 3 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- The order-three subgroup of a group of order 48 gives a common subgroup
of index sixteen on which all actions on a cyclic kernel of order three vanish. -/
theorem exists_order_three_action_restriction_of_card_forty_eight (Q : FiniteGrp.{0})
    (hQ : Nat.card Q = 48) :
    ∃ z : Q, orderOf z = 3 ∧ (Subgroup.zpowers z).index = 16 ∧
      ∀ φ : Q →* MulAut (CyclicPrime 3), Subgroup.zpowers z ≤ φ.ker := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 Q := default
  obtain ⟨hP, hi⟩ : Nat.card P = 3 ∧ P.index = 16 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 16) hQ (by decide))
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) 3 (by rw [hP])
  have horder : orderOf (z : Q) = 3 := (Subgroup.orderOf_coe z).trans hz
  have hzp : Subgroup.zpowers (z : Q) = (P : Subgroup Q) := by
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr z.property)
    rw [Nat.card_zpowers, horder, hP]
  refine ⟨z, horder, by rw [hzp, hi], fun φ => Subgroup.zpowers_le.mpr ?_⟩
  let : Finite (MulAut (CyclicPrime 3)) := Finite.of_injective
    (fun e : MulAut (CyclicPrime 3) => (e : CyclicPrime 3 → CyclicPrime 3)) DFunLike.coe_injective
  have hAut : Nat.card (MulAut (CyclicPrime 3)) = 2 := by
    rw [IsCyclic.card_mulAut, card_cyclic_three]
    decide
  have hd3 : orderOf (φ z) ∣ 3 := (orderOf_map_dvd φ _).trans horder.dvd
  have hd2 : orderOf (φ z) ∣ 2 := hAut ▸ orderOf_dvd_natCard (φ z)
  exact MonoidHom.mem_ker.mpr (orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes (by decide) hd3 hd2))

/-- Equal action and equal kernel-valued code suffice to count the order-three
extensions of a fixed quotient of order 48. -/
theorem gWith_order_three_extensions_le_of_codes (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 48)
    (code : ∀ E : FiniteGrp.{0}, GroupExtension (CyclicPrime 3) E Q → CyclicPrime 3)
    (hcompare : ∀ (E E' : FiniteGrp.{0}) (S : GroupExtension (CyclicPrime 3) E Q)
      (T : GroupExtension (CyclicPrime 3) E' Q),
      S.quotientActionOfCommKernel = T.quotientActionOfCommKernel →
      code E S = code E' T → Nonempty (E ≃* E')) :
    gWith (ExtensionOfKernelOrder 3 Q) 144 ≤ 48 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 Q := default
  obtain ⟨hP, hi⟩ : Nat.card P = 3 ∧ P.index = 16 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 16) hQ (by decide))
  have hact : Nat.card (Q →* MulAut (CyclicPrime 3)) ≤ 16 :=
    (card_actions_on_prime_le_index_of_coprime 3 (P : Subgroup Q) (by rw [hP]; decide)).trans_eq hi
  let : Finite (MulAut (CyclicPrime 3)) := Finite.of_injective
    (fun e : MulAut (CyclicPrime 3) => (e : CyclicPrime 3 → CyclicPrime 3)) DFunLike.coe_injective
  let : Finite (Q →* MulAut (CyclicPrime 3)) := Finite.of_injective
    (fun φ : Q →* MulAut (CyclicPrime 3) => (φ : Q → MulAut (CyclicPrime 3))) DFunLike.coe_injective
  let X := classesWith (ExtensionOfKernelOrder 3 Q) 144
  have hrep (x : X) : ∃ E : FiniteGrp.{0}, cls E = x.val ∧
      Nonempty (GroupExtension (CyclicPrime 3) E Q) := by
    obtain ⟨E, ⟨_, N, hN, ⟨S⟩⟩, he⟩ := x.property
    let e : (CyclicPrime 3) ≃* N := mulEquivOfPrimeCardEq card_cyclic_three hN
    exact ⟨E, he, ⟨changeKernel e S⟩⟩
  choose E hE S using hrep
  let encode (x : X) := ((S x).some.quotientActionOfCommKernel, code (E x) (S x).some)
  have hinj : Function.Injective encode := by
    intro x y h
    have he := hcompare (E x) (E y) (S x).some (S y).some (congrArg Prod.fst h) (congrArg Prod.snd h)
    exact Subtype.ext ((hE x).symm.trans (((cls_eq_iff _ _).2 he).trans (hE y)))
  change Nat.card X ≤ 48
  calc
    _ ≤ Nat.card ((Q →* MulAut (CyclicPrime 3)) × CyclicPrime 3) :=
      Nat.card_le_card_of_injective encode hinj
    _ = Nat.card (Q →* MulAut (CyclicPrime 3)) * 3 := by rw [Nat.card_prod, card_cyclic_three]
    _ ≤ 48 := Nat.mul_le_mul_right 3 hact

/-- A fixed quotient bound of forty-eight gives a bound of 3024 at order 144. -/
theorem normal_three_one_hundred_forty_four_le_of_fixed_quotient
    (hbound : ∀ Q : FiniteGrp.{0}, Nat.card Q = 48 → gWith (ExtensionOfKernelOrder 3 Q) 144 ≤ 48) :
    gWith HasNormalThree 144 ≤ 3024 := by
  let P (E : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = 48 ∧ True ∧ ExtensionOfKernelOrder 3 Q E
  have hcover : classesWith HasNormalThree 144 ⊆ classesWith P 144 := by
    rintro _ ⟨G, ⟨hG, N, hNnormal, hN⟩, rfl⟩
    let : N.Normal := hNnormal
    have hQ : Nat.card (G ⧸ N) = 48 := by
      rw [← N.index_eq_card, N.index_eq_card_div, hG, hN]
    refine ⟨G, ⟨hG, FiniteGrp.of (G ⧸ N), hQ, trivial, ?_⟩, rfl⟩
    exact hN ▸ extensionOfKernelOrder_of_quotient N (MulEquiv.refl _)
  have h := gWith_extensionOfKernelOrder_by_restricted_quotient_le (fun _ => True)
    3 48 48 (fun Q hQ _ => hbound Q hQ)
  have hg : gWith (fun _ => True) 48 = g 48 := by simp [gWith, g]
  rw [hg] at h
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans
    (h.trans (Nat.mul_le_mul_right 48 g_forty_eight_le_sixty_three))

end Erdos1160
