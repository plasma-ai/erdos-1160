module

public import Erdos1160.AbelianExtensionSylowCount
public import Mathlib.Data.ZMod.Basic

import Erdos1160.DihedralBinaryKernelCount
import all Erdos1160.FrattiniCoordinates
import Erdos1160.OrderNinetySixComparison
import all Erdos1160.OrderFourHundredThirtyTwoNineActions
import all Erdos1160.RestrictedQuotientExtensionCount

/-!
# Extensions by the elementary subgroup of order nine at order 864

The binary Sylow action is conjugated into a fixed automorphism subgroup.
An odd Sylow generator determines the remaining action, and transfer leaves
one ternary relator digit.
-/

@[expose] public section

open CategoryTheory
open scoped Pointwise

namespace Erdos1160

/-- The group has a normal elementary abelian subgroup of order nine. -/
def HasNormalElementaryNine (E : FiniteGrp.{0}) : Prop :=
  ∃ N : Subgroup E, N.Normal ∧ Nonempty (N ≃* Multiplicative (ZMod 3 × ZMod 3))

private theorem card_plane : Nat.card Plane = 9 := by
  change Nat.card (Multiplicative (ZMod 3 × ZMod 3)) = 9
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]

private theorem card_plane_action_restriction_le {P : Type} [Group P] [Finite P]
    [Fact (Nat.Prime 2)] (hP : Nat.card P = 32) (S : Sylow 2 (MulAut Plane))
    (hS : Nat.card S = 16) (hs : Nat.card {s : S // s ^ 2 = 1} = 6) :
    Nat.card (P →* S) ≤ 65536 := by
  have hr := rank_le_of_card_two_pow P (show Nat.card P = 2 ^ 5 from hP)
  by_cases hp : Group.rank P ≤ 4
  · exact card_monoidHom_le_card_pow_rank.trans (by
      rw [hS]
      exact Nat.pow_le_pow_right (by decide : 0 < 16) hp)
  have hrank : Group.rank P = 5 := by omega
  have hP₂ := IsPGroup.of_card (p := 2) (n := 5) hP
  have hsize : Nat.card P = Nat.card (P ⧸ frattini P) := by
    rw [card_frattini_quotient_two_pow_rank hP₂, hrank, hP]
    rfl
  let q := QuotientGroup.mk' (frattini P)
  have hbij : Function.Bijective q :=
    (Nat.bijective_iff_surjective_and_card q).mpr ⟨QuotientGroup.mk'_surjective _, hsize⟩
  have hsq (x : P) : x ^ 2 = 1 := by
    apply hbij.injective
    rw [map_one]
    exact (QuotientGroup.eq_one_iff (N := frattini P) _).mpr
      (sq_mem_frattini_of_isPGroup_two hP₂ x)
  have hbound : Nat.card {s : S // s ^ 2 = 1} ^ Group.rank P ≤ 65536 := by
    rw [hs, hrank]
    decide
  exact (card_square_one_action_hom_le hsq).trans hbound

set_option maxHeartbeats 600000 in
private theorem gWith_plane_extensions_of_card_ninety_six_le
    (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 96) :
    gWith (fun E => Nonempty (GroupExtension Plane E Q)) 864 ≤ 5308416 := by
  classical
  let : CommGroup Plane := inferInstanceAs (CommGroup (Multiplicative (ZMod 3 × ZMod 3)))
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨S, hS, hs⟩ := exists_plane_sylow_two
  let P : Sylow 2 Q := default
  let R : Sylow 3 Q := default
  have hP : Nat.card P = 32 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 5) (k := 3) hQ (by decide)).1
  have hRpair := sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 32)
    (by simpa using hQ) (by decide)
  have hR : Nat.card R = 3 := hRpair.1
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := R) 3 (by rw [hR])
  have horder : orderOf (z : Q) = 3 := (Subgroup.orderOf_coe z).trans hz
  have hzp : Subgroup.zpowers (z : Q) = (R : Subgroup Q) := by
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr z.property)
    rw [Nat.card_zpowers, horder, hR]
  have hgen : Subgroup.closure ((P : Set Q) ∪ {(z : Q)}) = ⊤ := by
    rw [Subgroup.closure_union, ← Subgroup.zpowers_eq_closure, hzp]
    change Subgroup.closure ((P : Subgroup Q) : Set Q) ⊔ (R : Subgroup Q) = ⊤
    rw [Subgroup.closure_eq]
    apply Subgroup.eq_top_of_card_eq
    apply Nat.dvd_antisymm (Subgroup.card_subgroup_dvd_card _)
    rw [hQ]
    exact Nat.lcm_dvd (hP ▸ Subgroup.card_dvd_of_le le_sup_left)
      (hR ▸ Subgroup.card_dvd_of_le le_sup_right)
  let : Finite (MulAut Plane) :=
    Finite.of_injective (fun f : MulAut Plane => (f : Plane → Plane)) DFunLike.coe_injective
  let : Finite (Q →* MulAut Plane) :=
    Finite.of_injective (fun f : Q →* MulAut Plane => (f : Q → MulAut Plane)) DFunLike.coe_injective
  let : Finite (P →* S) := Finite.of_injective (fun f : P →* S => (f : P → S)) DFunLike.coe_injective
  let A : Set (Q →* MulAut Plane) := {φ | ∀ x : P, φ x ∈ (S : Subgroup (MulAut Plane))}
  have hzpow : (z : Q) ^ 3 = 1 :=
    (congrArg (fun n : ℕ => (z : Q) ^ n) horder.symm).trans (pow_orderOf_eq_one _)
  let encode (φ : A) : (P →* S) × {a : MulAut Plane // a ^ 3 = 1} :=
    (((φ.val.comp (P : Subgroup Q).subtype).codRestrict _ φ.property),
      ⟨φ.val z, by rw [← map_pow, hzpow, map_one]⟩)
  have hi : Function.Injective encode := by
    intro φ ψ h
    apply Subtype.ext
    apply MonoidHom.eq_of_eqOn_dense hgen
    intro x hx
    rcases hx with hx | hx
    · exact congrArg Subtype.val (DFunLike.congr_fun (congrArg Prod.fst h) (⟨x, hx⟩ : P))
    · obtain rfl := Set.mem_singleton_iff.mp hx
      exact congrArg (fun c => (c.2 : MulAut Plane)) h
  have hA : Nat.card A ≤ 589824 := calc
    _ ≤ Nat.card ((P →* S) × {a : MulAut Plane // a ^ 3 = 1}) :=
      Nat.card_le_card_of_injective encode hi
    _ = _ := Nat.card_prod _ _
    _ ≤ _ := Nat.mul_le_mul (card_plane_action_restriction_le hP S hS hs) card_cube_one_plane_le
  have hcover (E : FiniteGrp.{0}) (e : GroupExtension Plane E Q) :
      ∃ a : MulAut Plane, (MulAut.conj a).toMonoidHom.comp e.quotientAction ∈ A := by
    let θ := e.quotientAction.comp (P : Subgroup Q).subtype
    have hθ : IsPGroup 2 θ.range := P.isPGroup'.of_surjective θ.rangeRestrict θ.rangeRestrict_surjective
    obtain ⟨T, hT⟩ := hθ.exists_le_sylow
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq (MulAut Plane) T S
    have hmap := congrArg (fun U : Sylow 2 (MulAut Plane) => (U : Subgroup (MulAut Plane))) ha
    rw [Sylow.coe_subgroup_smul] at hmap
    refine ⟨a, fun x => ?_⟩
    rw [← hmap]
    exact Subgroup.mem_map.mpr ⟨θ x, hT ⟨x, rfl⟩, rfl⟩
  have hcop : (Nat.card Plane).Coprime (R : Subgroup Q).index := by
    rw [card_plane, hRpair.2]
    decide
  have h := gWith_abelian_extension_le_of_action_cover Plane Q (p := 3) (n := 1)
    (R : Subgroup Q) hR hcop A hcover
  rw [card_plane, hQ] at h
  exact h.trans (Nat.mul_le_mul_right 9 hA)

/-- At most 2,861,236,224 groups of order 864 have a normal elementary
abelian subgroup of order nine, up to isomorphism. -/
theorem gWith_order864_normal_elementary_nine_le :
    gWith HasNormalElementaryNine 864 ≤ 2861236224 := by
  have he := gWith_by_kernel_le
    (fun Q E => Nonempty (GroupExtension Plane E Q)) 96 864 5308416
    (by
      rintro Q Q' E e ⟨S⟩
      exact ⟨changeQuotient e.symm S⟩)
    gWith_plane_extensions_of_card_ninety_six_le
  have hcover : classesWith HasNormalElementaryNine 864 ⊆
      classesWith (fun E => ∃ Q : FiniteGrp.{0}, Nat.card Q = 96 ∧
        Nonempty (GroupExtension Plane E Q)) 864 := by
    rintro _ ⟨E, ⟨hE, N, hNnormal, ⟨e⟩⟩, rfl⟩
    let : N.Normal := hNnormal
    have hN : Nat.card N = 9 := (Nat.card_congr e.toEquiv).trans card_plane
    let Q := FiniteGrp.of (E ⧸ N)
    have hQ : Nat.card Q = 96 := by
      change Nat.card (E ⧸ N) = 96
      rw [← N.index_eq_card, N.index_eq_card_div, hE, hN]
    exact ⟨E, ⟨hE, Q, hQ, ⟨changeKernel e.symm (extensionOfQuotient N (MulEquiv.refl _))⟩⟩, rfl⟩
  exact ((Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans he).trans
    (Nat.mul_le_mul_right _ g_ninety_six_le_five_hundred_thirty_nine)

end Erdos1160

/-- info: 'Erdos1160.gWith_order864_normal_elementary_nine_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order864_normal_elementary_nine_le
