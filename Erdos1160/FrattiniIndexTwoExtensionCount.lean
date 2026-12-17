module

public import Erdos1160.CyclicTwoExtensionCount
public import Erdos1160.FrattiniAutomorphism
public import Erdos1160.FrattiniQuotientStructure
import all Erdos1160.FrattiniCoordinates
import all Erdos1160.GroupExtensionCount

/-!
# Index-two extensions with the same Frattini subgroup

Conjugation by a lift acts trivially on the Frattini quotient of the kernel.
Its square belongs to the Frattini subgroup of the kernel. These two data
determine the isomorphism class of the extension group.
-/

@[expose] public section

namespace Erdos1160

/-- A copy of the fixed group has index two and the same Frattini subgroup
as the ambient group. -/
def HasFrattiniIndexTwoKernel (L : Type) [Group L] (E : FiniteGrp.{0}) : Prop :=
  ∃ H : Subgroup E, H.index = 2 ∧ (frattini H).map H.subtype = frattini E ∧ Nonempty (L ≃* H)

private theorem exists_extension {L : Type} [Group L] [Finite L] {E : FiniteGrp.{0}}
    (hL : IsPGroup 2 L) (h : HasFrattiniIndexTwoKernel L E) :
    ∃ S : GroupExtension L E (CyclicPrime 2), (frattini L).map S.inl = frattini E := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨H, hi, hΦ, ⟨u⟩⟩ := h
  let : H.Normal := H.normal_of_index_eq_two hi
  let e : E ⧸ H ≃* CyclicPrime 2 := mulEquivOfPrimeCardEq (H.index_eq_card.symm.trans hi)
    (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
  refine ⟨changeKernel u (extensionOfQuotient H e), ?_⟩
  change (frattini L).map (H.subtype.comp u.toMonoidHom) = frattini E
  rw [← Subgroup.map_map, map_frattini_of_surjective_isPGroup_two hL u.toMonoidHom u.surjective, hΦ]

private theorem mem_frattini_of_inl {L E : Type} [Group L] [Group E]
    (S : GroupExtension L E (CyclicPrime 2)) (h : (frattini L).map S.inl = frattini E)
    {x : L} (hx : S.inl x ∈ frattini E) : x ∈ frattini L := by
  rw [← h] at hx
  obtain ⟨y, hy, he⟩ := hx
  exact S.inl_injective he ▸ hy

private theorem action_mem_ker {L E : Type} [Group L] [Group E] [Finite E]
    (S : GroupExtension L E (CyclicPrime 2)) (h : (frattini L).map S.inl = frattini E)
    (hE : IsPGroup 2 E) (z : E) : S.conjAct z ∈ (frattiniQuotientMulAut L).ker := by
  obtain ⟨e⟩ := frattini_binary_coordinates hE
  let ψ := e.toMonoidHom.comp (QuotientGroup.mk' (frattini E))
  apply MonoidHom.mem_ker.mpr
  apply MulEquiv.ext
  intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (frattini L) q
  change ((S.conjAct z x : L) : L ⧸ frattini L) = x
  apply QuotientGroup.eq_iff_div_mem.mpr
  apply mem_frattini_of_inl S h
  apply (QuotientGroup.eq_one_iff _).mp
  apply e.injective
  rw [map_one]
  change ψ (S.inl ((S.conjAct z) x / x)) = 1
  rw [map_div S.inl, S.inl_conjAct_comm, map_div, map_mul, map_mul, map_inv,
    mul_comm (ψ z) (ψ (S.inl x)), mul_assoc, mul_inv_cancel, mul_one, div_self']

/-- For each fixed binary kernel, the conjugation and square data take at
most the stated number of values. -/
theorem gWith_frattini_index_two_kernel_le (L : Type) [Group L] [Finite L] (hL : IsPGroup 2 L) :
    gWith (HasFrattiniIndexTwoKernel L) (2 * Nat.card L) ≤
      Nat.card (frattini L) ^ (Group.rank L + 1) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut L) :=
    Finite.of_injective (fun a : MulAut L => (a : L → L)) DFunLike.coe_injective
  let X := classesWith (HasFrattiniIndexTwoKernel L) (2 * Nat.card L)
  have hrep (x : X) : ∃ (E : FiniteGrp.{0}) (S : GroupExtension L E (CyclicPrime 2)),
      (frattini L).map S.inl = frattini E ∧ IsPGroup 2 E ∧ cls E = x.val := by
    obtain ⟨E, ⟨hE, h⟩, hx⟩ := x.property
    obtain ⟨S, hS⟩ := exists_extension hL h
    obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp hL
    exact ⟨E, S, hS, IsPGroup.of_card (n := r + 1) (by rw [hE, hr, pow_succ, Nat.mul_comm]), hx⟩
  choose E S hΦ hE hcls using hrep
  let q : CyclicPrime 2 := Multiplicative.ofAdd (1 : ZMod 2)
  have hq : ∀ a : CyclicPrime 2, a ≠ 1 → a = q := by decide +kernel
  have hqq : q * q = 1 := by decide +kernel
  let s (x : X) := (S x).normalizedSection
  have hs (x : X) : (s x).factorSet q q ∈ frattini L := by
    apply mem_frattini_of_inl (S x) (hΦ x)
    rw [GroupExtension.Section.inl_factorSet, hqq, GroupExtension.normalizedSection_one,
      inv_one, mul_one, ← pow_two]
    exact sq_mem_frattini_of_isPGroup_two (hE x) _
  let K := (frattiniQuotientMulAut L).ker
  let code (x : X) : K × frattini L :=
    (⟨(S x).conjAct (s x q), action_mem_ker (S x) (hΦ x) (hE x) _⟩, ⟨(s x).factorSet q q, hs x⟩)
  have hinj : Function.Injective code := by
    intro x y he
    have hi := GroupExtension.Section.mulEquiv_of_same_data (s x) (s y)
      ((S x).normalizedSection_one) ((S y).normalizedSection_one)
      (fun a ha => by
        rw [hq a ha]
        exact congrArg (fun k : K × frattini L => (k.1 : MulAut L)) he)
      (fun a b ha hb => by
        rw [hq a ha, hq b hb]
        exact congrArg (fun k : K × frattini L => (k.2 : L)) he)
    exact Subtype.ext ((hcls x).symm.trans (((cls_eq_iff _ _).mpr hi).trans (hcls y)))
  have hk : Nat.card K ≤ Nat.card (frattini L) ^ Group.rank L :=
    Nat.le_of_dvd (pow_pos Nat.card_pos _) (card_ker_frattiniQuotientMulAut_dvd L)
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card (K × frattini L) := Nat.card_le_card_of_injective code hinj
    _ = Nat.card K * Nat.card (frattini L) := Nat.card_prod _ _
    _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_right _ hk

end Erdos1160

/--
info: 'Erdos1160.gWith_frattini_index_two_kernel_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_frattini_index_two_kernel_le
