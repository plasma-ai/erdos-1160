module

public import Erdos1160.BiequivariantHallExtensionCount
public import Erdos1160.BiequivariantNormalizerSevenSection
public import Erdos1160.BinarySylowActionPairs
public import Erdos1160.OddTwentyOneOrder1344Count

import all Erdos1160.OddTwentyOneOrder1344Count
import Erdos1160.CoprimeSubgroupLift
import Erdos1160.OddTwentyOneActionCover
import Mathlib.Tactic.Ring

/-!
# A compressed count over order-1344 quotients
-/

@[expose] public section

namespace Erdos1160

open Equiv

local instance oddTwentyOneOrder1344FullCountPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance oddTwentyOneOrder1344FullCountPrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

private theorem gWith_order1344_extension_le
    (r : ℕ) (N Q : Type) [Group N] [Finite N] [Group Q] [Finite Q]
    (hN : Nat.card N = 2 ^ r) (hQ : Nat.card Q = 1344) (h64 : Nat.card (Sylow 7 Q) = 64) :
    gWith (fun E => Nonempty (GroupExtension N E Q)) (Nat.card N * Nat.card Q) ≤
      2 ^ (r * r + r.choose 2 + 132 * r + 3) := by
  classical
  let P : Sylow 7 Q := Classical.choice inferInstance
  let T : Sylow 2 Q := Classical.choice inferInstance
  let H := Subgroup.normalizer (P : Set Q)
  have hP : Nat.card P = 7 := by
    have hQ' : Nat.card Q = 7 ^ 1 * 192 := hQ
    exact (sylow_card_index_of_card_eq_prime_pow_mul P hQ' (by decide)).1
  have hH : Nat.card H = 21 := card_normalizer_seven_of_card_1344 hQ h64 P
  have hi : H.index = 64 := P.card_eq_index_normalizer.symm.trans h64
  have hcop : (Nat.card N).Coprime (Nat.card H) := by
    rw [hN, hH]
    exact (by decide : Nat.Coprime 2 21).pow_left r
  obtain ⟨q, hqT, hgen⟩ := exists_two_binary_generators_over_normalizer_of_card_1344 hQ h64 P T
  obtain ⟨Z, _, _, hq⟩ := exists_hall_generators_for_order1344 hQ h64 P q hgen
  let z : Z → H := Subtype.val
  obtain ⟨B, hB, hb⟩ := exists_odd_twenty_one_action_range_predicate hN hH
  let A : ((H →* MulAut N) × (Fin 2 → MulAut N)) → Prop :=
    fun a => B a.1.range ∧ ∃ R : Sylow 2 (MulAut N), ∀ i, a.2 i ∈ R.toSubgroup
  have hchart := gWith_extension_relativeHall_le_of_biequivariantSection N Q Z (Fin 2) H z q hq A
    (by
      rintro E ⟨S⟩
      obtain ⟨α, hα⟩ := S.exists_subgroup_lift_of_coprime H hcop
      obtain ⟨e, he⟩ := hb (S.conjAct.comp α)
      let C := changeKernel e⁻¹ S
      have hC : C.conjAct.comp α = (MulAut.conj e).toMonoidHom.comp (S.conjAct.comp α) := by
        apply MonoidHom.ext
        intro h
        change (changeKernel e⁻¹ S).conjAct (α h) = _
        rw [conjAct_changeKernel_eq, inv_inv]
        rfl
      let l : Fin 2 → E := Function.surjInv C.rightHom_surjective ∘ q
      have hl (i : Fin 2) : C.rightHom (l i) = q i :=
        Function.surjInv_eq C.rightHom_surjective (q i)
      let eN : N ≃* C.rightHom.ker := (MonoidHom.ofInjective C.inl_injective).trans
        (MulEquiv.subgroupCongr C.range_inl_eq_ker_rightHom)
      have h2 : IsPGroup 2 N := IsPGroup.of_card hN
      let K := T.toSubgroup.comap C.rightHom
      have hK : IsPGroup 2 K := T.isPGroup'.comap_of_ker_isPGroup C.rightHom (h2.of_equiv eN)
      let : Finite (MulAut N) :=
        Finite.of_injective (fun f : MulAut N => (f : N → N)) DFunLike.coe_injective
      obtain ⟨R, hR⟩ := (hK.map C.conjAct).exists_le_sylow
      obtain ⟨s, hs, hleft, hright⟩ :=
        exists_biequivariantSection_normalizer_seven C hN P hP hH α hα
      refine ⟨C, α, l, s, hα, hl, hs, hleft, hright, ⟨?_, R, ?_⟩⟩
      · change B (C.conjAct.comp α).range
        rw [hC]
        exact he
      · intro i
        apply hR
        apply Subgroup.mem_map_of_mem
        change C.rightHom (l i) ∈ T.toSubgroup
        rw [hl]
        exact hqT i)
  have ha := card_odd_action_and_binary_sylow_pairs_le hN
    (fun b : H →* MulAut N => B b.range) hB
  rw [hi, Nat.card_fin, hN] at hchart
  rw [hN]
  calc
    _ ≤ _ := hchart
    _ ≤ 2 ^ (r * r + r.choose 2 + 4 * r + 3) * (2 ^ r) ^ (64 * 2) :=
      Nat.mul_le_mul_right _ ha
    _ = _ := by
      have he : r * r + r.choose 2 + 4 * r + 3 + r * (64 * 2) =
          r * r + r.choose 2 + 132 * r + 3 := by omega
      rw [← pow_mul, ← pow_add, he]

private theorem gWith_odd_twenty_one_order1344_fixed_quotient_full_le
    (r : ℕ) (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 1344)
    (hQtype : OddTwentyOneOrder1344Quotient 2 Q) :
    gWith (ExtensionOfKernelOrder (2 ^ r) Q) (2 ^ r * 1344) ≤
      g (2 ^ r) * 2 ^ (r * r + r.choose 2 + 132 * r + 3) := by
  rw [← hQ]
  apply gWith_by_kernel_le (fun N E => Nonempty (_root_.GroupExtension N E Q))
  · rintro N N' E e ⟨S⟩
    exact ⟨changeKernel e S⟩
  · intro N hN
    have h := gWith_order1344_extension_le r N Q hN hQ hQtype.1
    rwa [hN] at h

/-- The order-1344 quotient uses only the two binary transition columns.
This bounds all binary extensions in the family. -/
theorem gWith_odd_twenty_one_order1344_family_full_le (r : ℕ) :
    gWith (OddTwentyOneOrder1344Family r 2) (2 ^ r * 1344) ≤
      g (2 ^ r) * 2 ^ (r * r + r.choose 2 + 132 * r + 267) := by
  have hcover := gWith_extensionOfKernelOrder_by_restricted_quotient_le
    (OddTwentyOneOrder1344Quotient 2) (2 ^ r) 1344 _
    (gWith_odd_twenty_one_order1344_fixed_quotient_full_le r)
  have hsub : gWith (OddTwentyOneOrder1344Quotient 2) 1344 ≤
      gWith (fun Q => (∃ f : Q →* Perm (Fin 21), Function.Injective f) ∧ Group.rank Q ≤ 4) 1344 := by
    apply Set.ncard_le_ncard _ (classesWith_finite _ _)
    apply Set.image_mono
    rintro Q ⟨hQ, h64, hcore, P, q, hgen⟩
    refine ⟨hQ, exists_injective_perm_twenty_one_of_trivial_binary_core
      (u := 6) hQ hcore, ?_⟩
    obtain ⟨Z, hZ, _, hq⟩ := exists_hall_generators_for_order1344 hQ h64 P q hgen
    have h := rank_le_of_closure_range_eq_top _ hq
    rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Z), Fintype.card_coe, Nat.card_fin] at h
    exact h.trans (Nat.add_le_add_right hZ _)
  have hquot : gWith (OddTwentyOneOrder1344Quotient 2) 1344 ≤ 2 ^ 264 := calc
    _ ≤ _ := hsub
    _ ≤ (21 : ℕ).factorial ^ 4 := gWith_of_embeds_perm_rank_le 21 1344 4
    _ ≤ (2 ^ 66) ^ 4 := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [← pow_mul]
  calc
    _ ≤ gWith (OddTwentyOneOrder1344Quotient 2) 1344 *
        (g (2 ^ r) * 2 ^ (r * r + r.choose 2 + 132 * r + 3)) := hcover
    _ ≤ 2 ^ 264 * (g (2 ^ r) * 2 ^ (r * r + r.choose 2 + 132 * r + 3)) :=
      Nat.mul_le_mul_right _ hquot
    _ = g (2 ^ r) * (2 ^ 264 * 2 ^ (r * r + r.choose 2 + 132 * r + 3)) :=
      mul_left_comm _ _ _
    _ = _ := by
      have he : 264 + (r * r + r.choose 2 + 132 * r + 3) =
          r * r + r.choose 2 + 132 * r + 267 := by omega
      rw [← pow_add, he]

end Erdos1160

/-- info: 'Erdos1160.gWith_odd_twenty_one_order1344_family_full_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_odd_twenty_one_order1344_family_full_le
