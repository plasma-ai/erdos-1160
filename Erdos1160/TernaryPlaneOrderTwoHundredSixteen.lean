module

public import Erdos1160.OrderTwoHundredSixteenStructure
public import Erdos1160.PrimeSquareNonsplitTorus
public import Erdos1160.TernaryCoreNoNormalThree
public import Erdos1160.TernaryPlaneCore

/-!
# The mixed solvable binary-core-free group of order 216
-/

@[expose] public section

namespace Erdos1160

variable {Q : Type*} [Group Q]

local instance ternaryPlaneSplitPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance ternaryPlaneSplitPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private theorem card_semidirect_right_kernel {D H : Type*} [Group D] [Group H]
    {φ : H →* MulAut D} (e : Q ≃* D ⋊[φ] H) :
    Nat.card ((SemidirectProduct.rightHom (φ := φ)).comp e.toMonoidHom).ker = Nat.card D := by
  let f := SemidirectProduct.rightHom (φ := φ)
  have hker : (f.comp e.toMonoidHom).ker = f.ker.map e.symm.toMonoidHom :=
    MonoidHom.ker_comp_mulEquiv f e
  change Nat.card (f.comp e.toMonoidHom).ker = Nat.card D
  rw [hker, Subgroup.card_map_of_injective e.symm.injective]
  change Nat.card (SemidirectProduct.rightHom (φ := φ)).ker = Nat.card D
  rw [← SemidirectProduct.range_inl_eq_ker_rightHom]
  exact (Nat.card_congr (MonoidHom.ofInjective SemidirectProduct.inl_injective).toEquiv).symm

variable [Finite Q] [Group.IsSolvable Q]

/-- In the solvable binary-core-free case of order `216` with nonnormal
Sylow three, the order-nine split factor has an order-twenty-four complement.
Its normal subgroup of order eight has rank at most two. -/
theorem split_order_two_hundred_sixteen_of_solvable_odd_twenty_seven_core_of_nonnormal_sylow_three
    (S : Sylow 3 Q) (hQ : Nat.card Q = 216)
    (hcore : ∀ N : Subgroup Q, N.Normal → IsPGroup 2 N → N = ⊥)
    (hS : ¬ S.toSubgroup.Normal) :
    ∃ D H : Subgroup Q, Nat.card D = 9 ∧ Nat.card H = 24 ∧
      ∃ K : Subgroup H, K.Normal ∧ Nat.card K = 8 ∧ Group.rank K ≤ 2 ∧
        ∃ φ : H →* MulAut D, Nonempty (Q ≃* D ⋊[φ] H) := by
  have hQ27 : Nat.card Q = 2 ^ 3 * 27 := hQ
  have hSCard : Nat.card S = 27 :=
    (sylow_card_index_of_card_eq_prime_pow_mul S
      (show Nat.card Q = 3 ^ 3 * 2 ^ 3 from hQ) (by decide)).1
  have hNo27 : ¬ ∃ N : Subgroup Q, N.Normal ∧ Nat.card N = 27 := by
    rintro ⟨N, hN, hcard⟩
    let : N.Normal := hN
    have hP : IsPGroup 3 N := IsPGroup.of_card (n := 3) hcard
    have heq : N = S.toSubgroup := Subgroup.eq_of_le_of_card_ge
      (hP.le_sylow_of_normal S) (hSCard.trans hcard.symm).le
    exact hS (heq ▸ hN)
  obtain ⟨hR, _, hcentral, hquot, _, _, f, hf⟩ :=
    ternary_plane_core_of_solvable_odd_twenty_seven_of_nonnormal_sylow_three S hQ27 hcore hS
  have h24 : 24 ≤ Nat.card (Q ⧸ S.normalCore) := by rw [hquot]; decide
  have hNo3 := not_card_three_of_normal_of_selfCentralizing_ternary_sylow_core S hR hcentral h24
  rcases order_two_hundred_sixteen_nonnormal_three_cases hQ hNo27 with
    ⟨N, hN, h8⟩ | ⟨D, H, hD, _, φ, ⟨e⟩⟩ | ⟨D, H, hD, hH, ⟨K, hK, h8⟩, φ, ⟨e⟩⟩ |
    ⟨H, _, φ, ⟨e⟩⟩
  · have hb := hcore N hN (IsPGroup.of_card (n := 3) h8)
    rw [hb, Subgroup.card_bot] at h8
    omega
  · let π := (SemidirectProduct.rightHom (φ := φ)).comp e.toMonoidHom
    exact (hNo3 π.ker inferInstance ((card_semidirect_right_kernel e).trans hD)).elim
  · let π := (SemidirectProduct.rightHom (φ := φ)).comp e.toMonoidHom
    have hπcard : Nat.card π.ker = 9 := (card_semidirect_right_kernel e).trans hD
    have hπ3 : IsPGroup 3 π.ker := IsPGroup.of_card (n := 2) hπcard
    have hπle : π.ker ≤ S.normalCore :=
      Subgroup.normal_le_normalCore.mpr (hπ3.le_sylow_of_normal S)
    have hπ : π.ker = S.normalCore :=
      Subgroup.eq_of_le_of_card_ge hπle (hR.trans hπcard.symm).le
    let i := e.symm.toMonoidHom.comp (SemidirectProduct.inr (φ := φ))
    let q := QuotientGroup.mk' S.normalCore
    let j := f.comp (q.comp i)
    have hj : Function.Injective j := by
      rw [injective_iff_map_eq_one]
      intro x hx
      have hq : q (i x) = 1 := hf (hx.trans (map_one f).symm)
      have hxr : i x ∈ S.normalCore := (QuotientGroup.eq_one_iff _).mp hq
      have hxπ : π (i x) = 1 := MonoidHom.mem_ker.mp (hπ.symm ▸ hxr)
      simpa [π, i] using hxπ
    let W := K.map j
    let eK : K ≃* W := K.equivMapOfInjective j hj
    have hKtwo : IsPGroup 2 K := IsPGroup.of_card (n := 3) h8
    have hrank : Group.rank K ≤ 2 := (Group.rank_congr eK).trans_le
      (rank_two_pgroup_gl_two_le_two_of_three_mod_four (by decide) W (hKtwo.map j))
    exact ⟨D, H, hD, hH, K, hK, h8, hrank, φ, ⟨e⟩⟩
  · let π := (SemidirectProduct.rightHom (φ := φ)).comp e.toMonoidHom
    have h4 : Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
    have hπcard : Nat.card π.ker = 4 := (card_semidirect_right_kernel e).trans h4
    have hb := hcore π.ker inferInstance (IsPGroup.of_card (n := 2) hπcard)
    rw [hb, Subgroup.card_bot] at hπcard
    omega

end Erdos1160

/-- info: 'Erdos1160.split_order_two_hundred_sixteen_of_solvable_odd_twenty_seven_core_of_nonnormal_sylow_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.split_order_two_hundred_sixteen_of_solvable_odd_twenty_seven_core_of_nonnormal_sylow_three
