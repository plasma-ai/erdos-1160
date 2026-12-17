module

public import Erdos1160.Classes

import Erdos1160.BinaryFourInvolutions
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.FivePointGenerators
import Erdos1160.FiveSylowFrattini
import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.OddFifteenActionCover
import all Erdos1160.OrderFourHundredEightyNonsolvableCenter
import all Erdos1160.OrderFourHundredEightyNonsolvableCount

/-!
# Nonsolvable groups of order 960

The Sylow two core has order eight or sixteen. If its center has
rank below four, the induced five-point quotient action on that center
has 2-power order and fixes an involution. The remaining branch has
an elementary abelian order-sixteen kernel and quotient A5.
-/

@[expose] public section

open Equiv CategoryTheory GroupExtension Subgroup

namespace Erdos1160

local instance order960NonsolvablePrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private abbrev Order960Elementary := Multiplicative (Fin 4 → ZMod 2)

private def HasNonsolvableQuotientOfOrder480 (E : FiniteGrp.{0}) : Prop :=
  ∃ Q : FiniteGrp.{0}, Nat.card Q = 480 ∧ ¬ Group.IsSolvable Q ∧ ExtensionOfKernelOrder 2 Q E

private theorem order960_nonsolvable_center_or_elementary (G : FiniteGrp.{0})
    (hG : Nat.card G = 960) (hn : ¬ Group.IsSolvable G) :
    HasNonsolvableQuotientOfOrder480 G ∨
      Nonempty (GroupExtension Order960Elementary G (alternatingGroup (Fin 5))) := by
  let P : Sylow 2 G := default
  let K := P.normalCore
  have hQ := nonsolvable_sylow_core_mulEquiv_alternating_or_symmetric_five P (a := 6) hG hn
  have hAcard : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    decide
  have hScard : Nat.card (Perm (Fin 5)) = 120 := by
    rw [Nat.card_perm, Nat.card_fin]
    decide
  have hQcard : Nat.card (G ⧸ K) = 60 ∨ Nat.card (G ⧸ K) = 120 := by
    rcases hQ with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact Or.inl ((Nat.card_congr e.toEquiv).trans hAcard)
    · exact Or.inr ((Nat.card_congr e.toEquiv).trans hScard)
  have hmul := K.card_mul_index
  rw [K.index_eq_card, hG] at hmul
  have hKcard : Nat.card K = 16 ∨ Nat.card K = 8 := by
    rcases hQcard with h | h <;> rw [h] at hmul <;> omega
  have hKpg := P.isPGroup'.to_le P.normalCore_le
  let Z := (center K).map K.subtype
  let eZ := (center K).equivMapOfInjective K.subtype K.subtype_injective
  have hZpg := (hKpg.to_subgroup (center K)).of_equiv eZ
  have hKdiv : Nat.card K ∣ 16 := by
    rcases hKcard with h | h
    · rw [h]
    · rw [h]; decide
  have hZdiv : Nat.card Z ∣ 16 := by
    rw [← Nat.card_congr eZ.toEquiv]
    exact (center K).card_subgroup_dvd_card.trans hKdiv
  have hZrankDvd := (frattini Z).card_quotient_dvd_card.trans hZdiv
  rw [card_frattini_quotient_two_pow_rank hZpg] at hZrankDvd
  have hZrank : Group.rank Z ≤ 4 :=
    (Nat.pow_dvd_pow_iff_le_right Nat.prime_two.one_lt).mp hZrankDvd
  by_cases he : Group.rank Z = 4
  · have hZcard : Nat.card Z = 16 := by
      apply le_antisymm (Nat.le_of_dvd (by decide) hZdiv)
      have h := (frattini Z).card_quotient_dvd_card
      rw [card_frattini_quotient_two_pow_rank hZpg, he] at h
      exact Nat.le_of_dvd Nat.card_pos h
    have hZK : Z ≤ K := by
      rintro _ ⟨x, _, rfl⟩
      exact x.property
    have hK16 : Nat.card K = 16 := by
      have hle := Subgroup.card_le_of_le hZK
      rcases hKcard with h | h
      · exact h
      · omega
    have heq : Z = K := Subgroup.eq_of_le_of_card_ge hZK (hK16 ▸ hZcard.ge)
    obtain ⟨v⟩ := frattini_binary_coordinates hZpg
    have hsize : Nat.card Z = Nat.card (Z ⧸ frattini Z) := by
      rw [card_frattini_quotient_two_pow_rank hZpg, he, hZcard]
      rfl
    let q := QuotientGroup.mk' (frattini Z)
    let u := MulEquiv.ofBijective q ((Nat.bijective_iff_surjective_and_card q).mpr
      ⟨QuotientGroup.mk'_surjective _, hsize⟩)
    rw [he] at v
    let eK : K ≃* Order960Elementary := (MulEquiv.subgroupCongr heq.symm).trans (u.trans v)
    rcases hQ with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact Or.inr ⟨changeKernel eK.symm (extensionOfQuotient K e)⟩
    · have hs := (Nat.card_congr e.toEquiv).trans hScard
      rw [hs, hK16] at hmul
      norm_num at hmul
  · have hAut : ¬ 5 ∣ Nat.card (MulAut Z) := by
      intro h
      have hd := odd_prime_pow_dvd_glCard_of_dvd_mulAut hZpg Nat.prime_five (by decide)
        (t := 1) (by simpa only [pow_one] using h)
      have hr : Group.rank Z ≤ 3 := by omega
      generalize Group.rank Z = d at hr hd
      interval_cases d <;> exact (by decide +kernel : ¬ _ ∣ _) hd
    let f := MulAut.conjNormal (H := Z)
    have hker : K ≤ f.ker := by
      intro k hk
      apply MonoidHom.mem_ker.mpr
      ext x
      obtain ⟨z, hz, hz'⟩ := x.property
      have hc : k * (z : G) = (z : G) * k :=
        congrArg (fun y : K => (y : G)) ((mem_center_iff.mp hz) (⟨k, hk⟩ : K))
      change (z : G) = (x : G) at hz'
      change k * (x : G) * k⁻¹ = (x : G)
      rw [← hz', mul_inv_eq_iff_eq_mul]
      exact hc
    let a := QuotientGroup.lift K f hker
    have hrange : f.range = a.range := by
      ext x
      constructor
      · rintro ⟨g, rfl⟩
        exact ⟨QuotientGroup.mk' K g, rfl⟩
      · rintro ⟨q, rfl⟩
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K q
        exact ⟨g, rfl⟩
    let : Finite (MulAut Z) :=
      Finite.of_injective (fun e : MulAut Z => (e : Z → Z)) DFunLike.coe_injective
    have hact : IsPGroup 2 f.range := by
      rw [hrange]
      rcases hQ with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
      · have ha (q : G ⧸ K) : a q = 1 := by
          simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using
            alternating_five_hom_eq_one (a.comp e.symm.toMonoidHom) hAut (e q)
        have hr : a.range = ⊥ := by
          rw [eq_bot_iff]
          rintro _ ⟨q, rfl⟩
          exact Subgroup.mem_bot.mpr (ha q)
        exact IsPGroup.of_card (n := 0) (hr.symm ▸ Subgroup.card_bot)
      · let b := a.comp e.symm.toMonoidHom
        have hr : b.range = a.range := by
          rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr e.symm.surjective, Subgroup.map_top]
        exact hr ▸ symmetric_five_range_isPGroup b hAut
    have hZeven : 2 ∣ Nat.card Z := by
      rw [← Nat.card_congr eZ.toEquiv]
      obtain ⟨k, hk, hcard⟩ : ∃ k > 0, Nat.card (center K) = 2 ^ k := by
        rcases hKcard with h | h
        · exact IsPGroup.card_center_eq_prime_pow (n := 4) h (by decide)
        · exact IsPGroup.card_center_eq_prime_pow (n := 3) h (by decide)
      exact hcard ▸ dvd_pow_self _ (ne_of_gt hk)
    obtain ⟨L, hL, hLcard⟩ := exists_central_two_of_conjugation_range Z hZeven hact
    let : L.Normal := Subgroup.normal_of_le_center hL
    have hquot : Nat.card (G ⧸ L) = 480 := by
      have h := L.card_mul_index
      rw [L.index_eq_card, hLcard, hG] at h
      omega
    have hns : ¬ Group.IsSolvable (G ⧸ L) := by
      intro hs
      let : IsCyclic L := isCyclic_of_prime_card hLcard
      exact hn ((Group.isSolvable_iff_subgroup_quotient L).mpr ⟨inferInstance, hs⟩)
    have hE : ExtensionOfKernelOrder 2 (G ⧸ L) G := by
      rw [← hLcard]
      exact extensionOfKernelOrder_of_quotient L (MulEquiv.refl _)
    exact Or.inl ⟨FiniteGrp.of (G ⧸ L), hquot, hns, hE⟩

private theorem gWith_order960_fixed_two_le (Q : FiniteGrp.{0})
    (hQ : Nat.card Q = 480) : gWith (ExtensionOfKernelOrder 2 Q) 960 ≤ 32768 := by
  let N := Multiplicative (ZMod 2)
  have hN : Nat.card N = 2 := Nat.card_zmod 2
  have hAut : Nat.card (MulAut N) = 1 := by
    rw [IsCyclic.card_mulAut, hN]
    decide
  have : Subsingleton (MulAut N) := (Nat.card_eq_one_iff_unique.mp hAut).1
  let P : Sylow 2 Q := default
  have hP : Nat.card P = 2 ^ 5 := (sylow_card_index_of_card_eq_prime_pow_mul P hQ
    (by decide : ¬ 2 ∣ 15)).1
  have hcop : (Nat.card N).Coprime P.index := by
    rw [hN]
    exact Nat.prime_two.coprime_iff_not_dvd.mpr P.not_dvd_index
  let A : Set (Q →* MulAut N) := {1}
  have hcover (E : FiniteGrp.{0}) (S : GroupExtension N E Q) :
      ∃ e : MulAut N, (MulAut.conj e).toMonoidHom.comp S.quotientAction ∈ A := by
    refine ⟨1, Set.mem_singleton_iff.mpr ?_⟩
    apply MonoidHom.ext
    intro q
    exact Subsingleton.elim _ _
  have h := gWith_abelian_extension_le_of_action_cover N Q P.toSubgroup hP hcop A hcover
  have hA : Nat.card A = 1 := by simp [A]
  rw [hQ, hN, hA] at h
  change gWith (fun E => Nonempty (GroupExtension N E Q)) 960 ≤ 32768 at h
  apply (Higman.gWith_le_of_order_cover ?_).trans h
  rintro E _ ⟨K, hK, ⟨S⟩⟩
  exact ⟨changeKernel (mulEquivOfPrimeCardEq hN hK) S⟩

private theorem gWith_order960_central_two_le :
    gWith HasNonsolvableQuotientOfOrder480 960 ≤ 4563402752 := by
  have h := gWith_extensionOfKernelOrder_by_restricted_quotient_le
    (fun Q => ¬ Group.IsSolvable Q) 2 480 32768
    (fun Q hQ _ => gWith_order960_fixed_two_le Q hQ)
  exact h.trans (Nat.mul_le_mul_right _ gWith_order_four_hundred_eighty_nonsolvable_le)

private theorem gWith_order960_elementary_five_le :
    gWith (fun E => Nonempty (GroupExtension Order960Elementary E (alternatingGroup (Fin 5)))) 960 ≤
      22507520 := by
  let N := Order960Elementary
  let Q := alternatingGroup (Fin 5)
  let M := MulAut N
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Finite M := Finite.of_injective (fun a : M => (a : N → N)) DFunLike.coe_injective
  let R : Sylow 5 M := default
  let P : Sylow 2 Q := default
  have hN : Nat.card N = 16 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
    decide
  have hQ : Nat.card Q = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    decide
  have hR : Nat.card R ≤ 5 := by
    have hN' : Nat.card N = 2 ^ 4 := hN
    have hd := rank_le_of_card_two_pow N hN'
    have hb := card_sylow_mulAut_dvd_gl_prime_part (by decide : 5 ≠ 2)
      (IsPGroup.of_card hN') R
    have hval : (Higman.glCard (Group.rank N)).factorization 5 ≤ 1 := by
      generalize Group.rank N = d at hd ⊢
      interval_cases d <;> decide +kernel
    exact (Nat.le_of_dvd (by positivity) hb).trans
      (Nat.pow_le_pow_right (by decide : 0 < 5) hval)
  have hP : Nat.card P = 2 ^ 2 := (sylow_card_index_of_card_eq_prime_pow_mul P
    hQ (by decide : ¬ 2 ∣ 15)).1
  have hidx : (Nat.card N).Coprime P.index := by
    rw [hN, show 16 = 2 ^ 4 by decide]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr P.not_dvd_index).pow_left _
  obtain ⟨q, hq, hq0, hq1⟩ :=
    exists_generators_alternating_five_with_order_two_and_fifth_power
  have hqSq : q 0 ^ 2 = 1 :=
    (congrArg (fun n : ℕ => q 0 ^ n) hq0.symm).trans (pow_orderOf_eq_one (q 0))
  let A : Set (Q →* M) := {f | f (q 1) ∈ R}
  let code (f : A) : {a : M // a ^ 2 = 1} × R :=
    (⟨f.val (q 0), by rw [← map_pow, hqSq, map_one]⟩,
      ⟨f.val (q 1), f.property⟩)
  have hcode : Function.Injective code := by
    intro f g h
    apply Subtype.ext
    apply MonoidHom.eq_of_eqOn_dense hq
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact congrArg (fun z => z.1.val) h
    · exact congrArg (fun z => z.2.val) h
  have hA : Nat.card A ≤ 1099 * 5 := by
    refine (Nat.card_le_card_of_injective code hcode).trans ?_
    rw [Nat.card_prod]
    exact Nat.mul_le_mul card_square_one_mulAut_elementary_sixteen_le hR
  have hcover (E : FiniteGrp.{0}) (S : GroupExtension N E Q) :
      ∃ e : M, (MulAut.conj e).toMonoidHom.comp S.quotientAction ∈ A := by
    have hqpow : (S.quotientAction (q 1)) ^ 5 = 1 := by rw [← map_pow, hq1, map_one]
    exact exists_conj_mem_sylow_of_pow_eq_one R hqpow
  have h := gWith_abelian_extension_le_of_action_cover N Q P.toSubgroup hP hidx A hcover
  rw [hN, hQ] at h
  exact h.trans (Nat.mul_le_mul_right _ hA)

/-- There are at most 4,585,910,272 nonsolvable classes of order 960. -/
theorem gWith_order960_nonsolvable_le :
    gWith (fun E => ¬ Group.IsSolvable E) 960 ≤ 4585910272 := by
  let Q (b : Bool) (E : FiniteGrp.{0}) :=
    if b then HasNonsolvableQuotientOfOrder480 E else
      Nonempty (GroupExtension Order960Elementary E (alternatingGroup (Fin 5)))
  have h := Higman.gWith_le_sum_of_order_cover Q (P := fun E => ¬ Group.IsSolvable E)
    (n := 960) (by
      intro E hE hn
      rcases order960_nonsolvable_center_or_elementary E hE hn with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩)
  rw [Fintype.univ_bool, Finset.sum_insert (by decide), Finset.sum_singleton] at h
  exact h.trans (Nat.add_le_add gWith_order960_central_two_le gWith_order960_elementary_five_le)

end Erdos1160

/-- info: 'Erdos1160.gWith_order960_nonsolvable_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order960_nonsolvable_le
